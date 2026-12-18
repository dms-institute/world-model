#!/usr/bin/env python3
"""Compile the FEL records of a WMFS folder to Lean 4, and check Lean proofs with Lean's kernel (written by Claude).

People read and write FEL; Lean is only the checker underneath. Everything compiles to definitions, so the Lean
environment can never become contradictory:

* kinds become structures extending FEL.Object, named things and primitive words become opaque constants,
  and words with "means" become definitions;
* assumptions, observations and claims become named propositions (`@[fel_def] def ... : Prop`);
* a claim checked by fel-lean-0.1 becomes a theorem that takes the assumptions, observations and earlier claims
  it rests on as hypotheses, never as axioms;
* only definitions with subkind axiom become Lean axioms.

Lean sees only what it has to check: the Lean-checked claims, the conflicts and the axioms, plus every record
they use or rest on. Everything else, such as the WordNet kinds, stays in the JSON records and is checked by
fel.py, because tens of thousands of Lean structures take longer to compile than any check is worth.

Needs the Lake project in ../lean (or FEL_LEAN_PROJECT) with Mathlib and the FEL core library.
"""
import hashlib
import json
import os
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

from fel import DIMENSIONS, FLError, ordered_arguments

LEAN_VERIFIER = "fel-lean-0.1"
PROJECT = Path(os.environ.get("FEL_LEAN_PROJECT", Path(__file__).resolve().parent.parent / "lean"))
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# A proof is a tactic script inside one `by` block; these would let it switch off or bypass the kernel check.
FORBIDDEN = re.compile(r"\b(sorry|admit|set_option|native_decide|implemented_by|extern|unsafe|debug|elab|macro|syntax)\b")
LEAN_NAME_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*\Z")
RESERVED = {"at", "by", "do", "fun", "have", "if", "then", "else", "in", "let", "show", "from", "this", "match",
            "with", "Type", "Prop", "Sort", "end", "open", "where", "deriving", "instance", "theorem", "def"}
HEADER = """import FEL
-- Generated from a WMFS folder by tools/fel_lean.py. Do not edit; edit the FEL records instead.

noncomputable section
set_option linter.unusedVariables false
"""


class Unsupported(Exception):
    pass


def short(identifier, length=8):
    return identifier.split(":")[-1][:length]


def lean_ident(word):
    word = re.sub(r"[^A-Za-z0-9_]", "_", word)
    return "w_" + word if word[:1].isdigit() or word in RESERVED else word


def camel(type_name):
    return "".join(part[:1].upper() + part[1:] for part in re.split(r"[^A-Za-z0-9]+", type_name) if part)


def literal(value):
    value = Fraction(value)
    denominator, twos, fives = value.denominator, 0, 0
    while denominator % 2 == 0:
        denominator, twos = denominator // 2, twos + 1
    while denominator % 5 == 0:
        denominator, fives = denominator // 5, fives + 1
    if denominator == 1:
        places = max(twos, fives)
        scaled = abs(value.numerator) * 10 ** places // value.denominator
        text = str(scaled) if places == 0 else f"{scaled // 10 ** places}.{scaled % 10 ** places:0{places}d}"
        return f"({'-' if value < 0 else ''}{text} : ℝ)"
    return f"(({value.numerator} : ℝ) / {value.denominator})"


class World:
    """The Lean source for one WMFS folder, with which record each line came from."""

    def __init__(self, checker, conflicts=(), probe=False, roots=None):
        self.checker = checker
        self.roots = roots
        self.names, self.props, self.kinds, self.axioms = {}, {}, {}, []
        self.lines, self.owner = [], []
        self.skipped = {}
        self.theorems = {}
        self.conflicts = {}
        self.emit(HEADER, None)
        for record in self.ordered():
            try:
                self.declare(record)
            except (Unsupported, FLError, KeyError) as problem:
                self.skipped[record["id"]] = str(problem) or type(problem).__name__
                self.emit(f"-- not compiled: {record['id']}: {self.skipped[record['id']]}", record["id"])
        for first, second in conflicts:
            if first in self.props and second in self.props:
                name = f"conflict_{short(first)}_{short(second)}"
                self.conflicts[name] = (first, second)
                self.emit(f"theorem {name} (fel_a : {self.props[first]}) (fel_b : {self.props[second]}) : False := by\n"
                          f"  fel_auto\n#fel_report {name}", first)
        if probe:
            # Every axiom in context, so automation can combine them; the probe must fail.
            axioms = "".join(f"  have fel_ax_{n} := {name}\n" for n, name in enumerate(self.axioms))
            self.emit(f"theorem fel_probe : False := by\n{axioms}  fel_auto\n#fel_report fel_probe", None)
        self.source = "\n".join(self.lines) + "\n"

    def emit(self, text, owner):
        for line in text.split("\n"):
            self.lines.append(line)
            self.owner.append(owner)

    def ordered(self):
        """FEL records, each after everything it uses or reasons from."""
        everything = list(self.checker.records.values()) + list(self.checker.archived_records.values())
        records = {r["id"]: r for r in everything if r["form"] == "fel"}
        done, result = set(), []

        def visit(identifier, path=()):
            if identifier in done or identifier not in records or identifier in path:
                return
            record = records[identifier]
            for needed in sorted(set(record.get("uses", ())) | set(record.get("from", ()))):
                visit(needed, path + (identifier,))
            done.add(identifier)
            result.append(record)

        start = records if self.roots is None else set(self.roots) & records.keys()
        for record in sorted((records[i] for i in start), key=lambda r: (r["at"], r["id"])):
            visit(record["id"])
        return result

    def environment(self, record):
        if record["kind"] == "definition":
            return self.checker.fel_environment(record["at"], record)
        return self.checker.fel_environment(record["at"])

    def require(self, record):
        missing = [u for u in record.get("uses", ()) if u in self.skipped]
        if missing:
            raise Unsupported(f"uses a record that was not compiled: {missing[0]}")

    def declare(self, record):
        self.require(record)
        identifier, kind = record["id"], record["kind"]
        env = self.environment(record)
        header = f"-- {record['text']}"
        if kind == "definition" and record["subkind"] == "word":
            self.declare_word(record, env, header)
            return
        if identifier not in self.checker.fel_statements:
            raise Unsupported("no checked FEL statement")
        statement = self.prop(env, self.checker.fel_statements[identifier], {})
        if kind == "definition" and record["subkind"] == "axiom":
            name = self.names[identifier] = f"{lean_ident(record['term'])}_{short(identifier)}"
            self.axioms.append(name)
            self.emit(f"{header}\naxiom {name} : {statement}", identifier)
            return
        prefix = {"definition": lean_ident(record.get("term", "")), "observation": "obs", "hypothesis": "claim"}[kind]
        name = self.names[identifier] = self.props[identifier] = f"{prefix}_{short(identifier)}"
        self.emit(f"{header}\n@[fel_def] def {name} : Prop := {statement}", identifier)
        if kind == "hypothesis" and record["checked"] and record["checked"]["verifier"] == LEAN_VERIFIER:
            self.declare_theorem(record, name)

    def declare_theorem(self, record, claim):
        identifier = record["id"]
        proof = self.checker.lean_proofs.get(identifier)
        if proof is None:
            return
        arguments, allowed = {}, set(STANDARD_AXIOMS)
        for premise in record["from"]:
            if premise in self.skipped:
                raise Unsupported(f"rests on a record that was not compiled: {premise}")
            if premise in self.props:
                arguments[f"fel_{short(premise, 12)}"] = premise
            elif premise in self.names:
                allowed.add(self.names[premise])
        binders = "".join(f" ({argument} : {self.props[premise]})" for argument, premise in arguments.items())
        theorem = f"proof_{short(identifier)}"
        # Axioms are global constants; the ones in from are put in context so automation can use them.
        axioms = [f"  have fel_ax_{short(p, 12)} := {self.names[p]}" for p in record["from"] if self.names.get(p) in self.axioms]
        body = "\n".join(axioms + ["  " + line for line in proof.splitlines() if line.strip()])
        self.theorems[identifier] = {"theorem": theorem, "arguments": arguments, "allowed_axioms": allowed}
        self.emit(f"theorem {theorem}{binders} : {claim} := by\n{body}\n#fel_report {theorem}", identifier)

    def goal(self, record):
        """The theorem a proof of this hypothesis must prove, for whoever writes the proof."""
        binders = "".join(f" (fel_{short(p, 12)} : {self.props[p]})" for p in record["from"] if p in self.props)
        return f"theorem proof_{short(record['id'])}{binders} : {self.props[record['id']]}"

    def declare_word(self, record, env, header):
        identifier = record["id"]
        for type_name, type_id in env.type_ids.items():
            if type_id == identifier:
                return self.declare_kind(identifier, type_name, env, header)
        for name, (type_name, name_id) in env.names.items():
            if name_id == identifier:
                lean = self.names[identifier] = f"{lean_ident(name)}_{short(identifier)}"
                self.emit(f"{header}\nopaque {lean} : {self.type(env, type_name)}", identifier)
                return
        head = env.heads_by_id.get(identifier)
        if head is None:
            raise Unsupported("not a kind, a name or a word pattern")
        lean = self.names[identifier] = f"{lean_ident(record['term'])}_{short(identifier)}"
        slots = record["slots"]
        result = self.type(env, head.result) if head.result else "Prop"
        signature = " → ".join([self.type(env, s["type"]) for s in slots] + [result])
        if record.get("lean"):
            self.emit(f"{header}\n@[fel_def] abbrev {lean} : {signature} := {record['lean']}", identifier)
        elif head.result is None and getattr(head, "ast", None) is not None:
            scope = {s["name"]: s["type"] for s in slots}
            binders = "".join(f" ({lean_ident(s['name'])} : {self.type(env, s['type'])})" for s in slots)
            self.emit(f"{header}\n@[fel_def] def {lean}{binders} : Prop := {self.prop(env, head.ast, scope)}", identifier)
        elif head.body is not None:
            raise Unsupported("its meaning did not check")
        else:
            self.emit(f"{header}\nopaque {lean} : {signature}", identifier)

    def declare_kind(self, identifier, type_name, env, header):
        parent = env.types[type_name]
        if env.quantity_root(type_name) is not None:
            lean = self.names[identifier] = f"{camel(type_name)}_{short(identifier)}"
            self.emit(f"{header}\nabbrev {lean} := ℝ", identifier)
            return
        lean = self.names[identifier] = self.kinds[identifier] = f"{camel(type_name)}_{short(identifier)}"
        base = "FEL.Object" if parent == "object" else self.type(env, parent)
        self.emit(f"{header}\nstructure {lean} extends {base}\nderiving Inhabited", identifier)

    def type(self, env, type_name):
        if type_name == "object":
            return "FEL.Object"
        if env.quantity_root(type_name) is not None:
            return "ℝ"
        if type_name not in env.type_ids or env.type_ids[type_name] not in self.names:
            raise Unsupported(f"kind {type_name!r} was not compiled")
        return self.names[env.type_ids[type_name]]

    def kind_of(self, env, term, scope):
        found = env.type_of(term, scope)
        if isinstance(found, tuple) or (isinstance(found, str) and env.quantity_root(found) is not None):
            return "real"
        if found is None:
            raise Unsupported(f"cannot tell the kind of {term!r}")
        return found

    def path(self, env, child, parent):
        """The kinds from child up to parent, not counting child."""
        steps, current = [], child
        while current != parent:
            current = env.types.get(current, "object") if current != "object" else None
            if current is None:
                raise Unsupported(f"{child} is not a kind of {parent}")
            steps.append(current)
        return steps

    def coerce(self, env, text, kind, wanted):
        if kind == "real" or env.quantity_root(wanted) is not None or kind == wanted:
            return text
        for step in self.path(env, kind, wanted):
            text = f"{text}.to{'Object' if step == 'object' else self.type(env, step)}"
        return text

    def common(self, env, a, b):
        ancestors = [a] + self.path(env, a, "object")
        for candidate in [b] + self.path(env, b, "object"):
            if candidate in ancestors:
                return candidate
        return "object"

    def apply(self, env, node, scope):
        head = env.heads_by_id[node[1]]
        if head.id not in self.names:
            raise Unsupported(f"word {head.term!r} was not compiled")
        arguments = [self.coerce(env, self.term(env, argument, scope), self.kind_of(env, argument, scope), slot["type"])
                     for slot, argument in zip(head.record["slots"], ordered_arguments(head, node))]
        return f"({' '.join([self.names[head.id]] + arguments)})" if arguments else self.names[head.id]

    def term(self, env, node, scope):
        tag = node[0]
        if tag == "var":
            return lean_ident(node[1])
        if tag == "name":
            identifier = env.names[node[1]][1]
            if identifier not in self.names:
                raise Unsupported(f"name {node[1]} was not compiled")
            return self.names[identifier]
        if tag == "fn":
            return self.apply(env, node, scope)
        if tag == "qty":
            return literal(node[1])
        if tag == "ref":
            return f'(FEL.record "{node[1]}")'
        if tag in ("add", "sub", "mul", "div"):
            symbol = {"add": "+", "sub": "-", "mul": "*", "div": "/"}[tag]
            return f"({self.term(env, node[1], scope)} {symbol} {self.term(env, node[2], scope)})"
        raise Unsupported(f"no Lean form for {tag!r} here")

    def prop(self, env, node, scope):
        tag = node[0]
        if tag in ("and", "or"):
            return "(" + (" ∧ " if tag == "and" else " ∨ ").join(self.prop(env, part, scope) for part in node[1:]) + ")"
        if tag == "not":
            return f"(¬{self.prop(env, node[1], scope)})"
        if tag == "if":
            return f"({self.prop(env, node[1], scope)} → {self.prop(env, node[2], scope)})"
        if tag in ("every", "some"):
            _, type_name, name, body = node
            inner = self.prop(env, body, {**scope, name: type_name})
            return f"({'∀' if tag == 'every' else '∃'} {lean_ident(name)} : {self.type(env, type_name)}, {inner})"
        if tag == "atom":
            return self.apply(env, node, scope)
        if tag == "is":
            kinds = [self.kind_of(env, side, scope) for side in node[1:]]
            sides = [self.term(env, side, scope) for side in node[1:]]
            if "real" not in kinds:
                shared = self.common(env, *kinds)
                sides = [self.coerce(env, s, k, shared) for s, k in zip(sides, kinds)]
            return f"({sides[0]} = {sides[1]})"
        if tag == "isa":
            # Kinds are Lean types, so membership is settled by the term's type alone.
            own = env.type_of(node[1], scope)
            if isinstance(own, str) and env.subtype(own, node[2]):
                return "True"
            raise Unsupported(f"no Lean form for proving a term is a {node[2]} beyond its type")
        if tag == "cmp":
            symbol = {"le": "≤", "ge": "≥", "lt": "<", "gt": ">"}[node[1]]
            return f"({self.term(env, node[2], scope)} {symbol} {self.term(env, node[3], scope)})"
        if tag == "between":
            value, low, high = (self.term(env, part, scope) for part in node[1:])
            return f"({low} ≤ {value} ∧ {value} ≤ {high})"
        raise Unsupported(f"no Lean form for {tag!r}")

    def record_at(self, line):
        """The record that line (1-based) came from, or None."""
        index = min(max(line - 1, 0), len(self.owner) - 1)
        return self.owner[index]


class Result:
    def __init__(self):
        self.errors = {}        # record id (or None) -> list of messages
        self.reports = {}       # theorem name -> {"hypotheses", "axioms", "constants"}
        self.ran = False
        self.problem = None


def lake():
    return shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")


def core_problem(project=PROJECT):
    """Checking uses installed Lean artifacts; building is an explicit setup operation."""
    sources = [project / "FEL.lean", *sorted((project / "FEL").rglob("*.lean"))]
    for source in sources:
        artifact = project / ".lake" / "build" / "lib" / "lean" / source.relative_to(project).with_suffix(".olean")
        if not source.is_file() or not artifact.is_file():
            return f"FEL is not built; run `lake build FEL` in {project}"
        if source.stat().st_mtime_ns > artifact.stat().st_mtime_ns:
            return f"FEL source changed ({source.name}); run `lake build FEL` in {project}"
    return None


def unready(force=False):
    """Why Lean cannot run yet, or None. Never build Mathlib from source here: that takes hours.

    Lean is on whenever Mathlib is installed (loading it from an SSD takes about a second, and the server
    keeps it loaded). FEL_LEAN=off switches it off, for example when Mathlib sits on a slow drive.
    """
    if os.environ.get("FEL_LEAN") == "off":
        return "Lean is off (FEL_LEAN=off); unset it to check Mathlib proofs"
    if not (PROJECT / "lakefile.toml").is_file():
        return f"no Lean project at {PROJECT}"
    if not (PROJECT / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib" / "Tactic" / "Linarith.olean").is_file():
        return f"Mathlib is not downloaded; run `lake exe cache get` in {PROJECT}"
    return core_problem()


def installed_packages(project, timeout):
    """Use installed dependencies without Lake scanning every tracked source file.

    Revision checks remain; dependency installation and rebuilding are explicit.
    """
    manifest = json.loads((project / "lake-manifest.json").read_text())
    entries = []
    for entry in manifest["packages"]:
        entry = dict(entry)
        if entry["type"] == "git":
            folder = project / manifest.get("packagesDir", ".lake/packages") / entry["name"]
            revision = subprocess.run(["git", "-C", str(folder), "rev-parse", "HEAD"],
                                      capture_output=True, text=True, timeout=timeout)
            if revision.returncode or revision.stdout.strip() != entry["rev"]:
                raise RuntimeError(f"installed dependency {entry['name']} differs from lake-manifest.json; restore it before checking")
            if entry.get("subDir"):
                folder /= entry["subDir"]
            entry.update(type="path", dir=str(folder.resolve()))
        elif entry["type"] == "path":
            entry["dir"] = str((project / entry["dir"]).resolve())
        entries.append(entry)
    return {"version": manifest["version"], "packages": entries}


def lean_path(project=PROJECT, timeout=60):
    """LEAN_PATH for the FEL library and its installed dependencies, after checking their pinned revisions."""
    folders = [project / ".lake" / "build" / "lib" / "lean"]
    for entry in installed_packages(project, timeout)["packages"]:
        folders.append(Path(entry["dir"]) / ".lake" / "build" / "lib" / "lean")
    return os.pathsep.join(str(folder) for folder in folders)


def socket_path_ready():
    """A Lean server is already running, so using Lean costs nothing extra."""
    try:
        return core_problem() is None and socket_path().exists()
    except OSError:
        return False


def socket_path(project=PROJECT):
    """One server per FEL build: rebuilding FEL changes the name, so a stale server is never asked."""
    built = sorted((project / ".lake" / "build" / "lib" / "lean").glob("FEL*.olean")) + sorted(
        (project / ".lake" / "build" / "lib" / "lean" / "FEL").rglob("*.olean"))
    stamp = "|".join(f"{path}:{path.stat().st_mtime_ns}" for path in built)
    digest = hashlib.sha256(f"{project.resolve()}|{stamp}".encode()).hexdigest()[:16]
    folder = Path(os.environ.get("XDG_RUNTIME_DIR") or tempfile.gettempdir())
    return folder / f"fel-lean-{digest}.sock"


def serve(idle=None):
    """Load FEL and Mathlib into one Lean process and answer checks on a Unix socket until idle.

    Loading Mathlib takes minutes from a slow disk; a check then takes well under a second.
    """
    idle = float(os.environ.get("FEL_LEAN_IDLE", 3600)) if idle is None else idle
    path = socket_path()
    env = dict(os.environ, LEAN_PATH=lean_path())
    lean = subprocess.Popen([shutil.which("lean") or str(Path.home() / ".elan" / "bin" / "lean"), "--run",
                             str(PROJECT / "FELServer.lean")], cwd=PROJECT, env=env, text=True,
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    if json.loads(lean.stdout.readline() or "{}").get("ready") is not True:
        raise SystemExit("the Lean server did not start")
    listener = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    staging = path.with_suffix(f".{os.getpid()}")
    listener.bind(str(staging))
    os.replace(staging, path)
    mine = os.stat(path).st_ino
    listener.listen()
    listener.settimeout(idle)
    try:
        while lean.poll() is None:
            try:
                connection, _ = listener.accept()
            except socket.timeout:
                break
            with connection, connection.makefile("rw", encoding="utf-8") as stream:
                try:
                    source = json.loads(stream.readline())["source"]
                except (ValueError, KeyError, TypeError, OSError):
                    continue
                lean.stdin.write(json.dumps({"source": source}) + "\n")
                lean.stdin.flush()
                reply = []
                for line in lean.stdout:  # read the whole reply even if the client has gone, to stay in step
                    reply.append(line)
                    if json.loads(line).get("done"):
                        break
                try:
                    stream.writelines(reply)
                    stream.flush()
                except OSError:
                    pass
    finally:
        listener.close()
        try:
            if os.stat(path).st_ino == mine:
                path.unlink()
        except FileNotFoundError:
            pass
        lean.kill()


def ask_server(source, timeout):
    """The server's reply lines for one source, starting the server if none is running."""
    path = socket_path()
    started = time.monotonic()
    server = None
    while True:
        try:
            connection = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
            connection.connect(str(path))
            break
        except (FileNotFoundError, ConnectionRefusedError):
            connection.close()
            if server is None:
                with open(path.with_suffix(".log"), "a") as log:
                    server = subprocess.Popen([sys.executable, str(Path(__file__).resolve()), "serve"], cwd=PROJECT,
                                              stdin=subprocess.DEVNULL, stdout=log, stderr=log, start_new_session=True)
            elif server.poll() is not None:
                tail = path.with_suffix(".log").read_text(errors="replace").strip().splitlines()[-1:]
                raise RuntimeError(f"the Lean server stopped while starting: {' '.join(tail) or server.returncode}")
            if time.monotonic() - started > timeout:
                raise TimeoutError(f"the Lean server did not start within {timeout:.0f} s")
            time.sleep(0.5)
    connection.settimeout(timeout)
    with connection, connection.makefile("rw", encoding="utf-8") as stream:
        stream.write(json.dumps({"source": source}) + "\n")
        stream.flush()
        lines = []
        for line in stream:
            if json.loads(line).get("done"):
                return lines
            lines.append(line)
    raise RuntimeError("the Lean server stopped during a check")


def ask_lake(source, timeout):
    """Run Lean once through Lake, loading Mathlib from disk; slow, used only with FEL_LEAN_SERVER=off."""
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "World.lean"
        path.write_text(source, encoding="utf-8")
        overrides = Path(folder) / "packages.json"
        overrides.write_text(json.dumps(installed_packages(PROJECT, timeout)))
        done = subprocess.run([lake(), "--packages", str(overrides), "env", "lean", "--json", str(path)], cwd=PROJECT,
                              capture_output=True, text=True, timeout=timeout)
    lines = done.stdout.splitlines()
    if done.returncode != 0 and not lines:
        raise RuntimeError((done.stderr or "")[-2000:] or f"lean exited with {done.returncode}")
    return lines


def run(world, timeout=1800, force=False):
    """Run Lean on the world's source and sort its messages by record."""
    result = Result()
    result.problem = unready(force)
    if result.problem:
        return result
    cached = felk_recheck(world.source)
    if cached is not None:
        return cached
    try:
        if os.environ.get("FEL_LEAN_SERVER") == "off":
            lines = ask_lake(world.source, timeout)
        else:
            lines = ask_server(world.source, timeout)
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.TimeoutExpired) as problem:
        result.problem = str(problem)
        return result
    result.ran = True
    for line in lines:
        try:
            message = json.loads(line)
        except ValueError:
            continue
        text = message.get("data", "")
        if text.startswith("FEL_REPORT "):
            report = json.loads(text[len("FEL_REPORT "):])
            result.reports[report["theorem"]] = report
        elif message.get("severity") == "error":
            owner = world.record_at(message.get("pos", {}).get("line", 1))
            result.errors.setdefault(owner, []).append(text.strip())
    if not result.errors and result.reports and all("sorryAx" not in r["axioms"] for r in result.reports.values()):
        felk_store(world.source, result.reports)
    return result


# Proof files: once Lean accepts a world, keep only the constants its proofs use (lean/FELKernel). The same
# world is then re-checked by Lean's kernel from that small file, with no Mathlib and no tactics.
FELK_CACHE = Path(os.environ.get("FEL_FELK_CACHE", Path.home() / ".cache" / "fel-lean" / "felk"))


def felk_tool(name):
    tool = PROJECT / ".lake" / "build" / "bin" / name
    return tool if tool.is_file() and os.environ.get("FEL_FELK") != "off" else None


def felk_key(source):
    return FELK_CACHE / hashlib.sha256(source.encode("utf-8")).hexdigest()


def felk_store(source, reports):
    """Write the world's proof file in the background; checking does not wait for it."""
    extract = felk_tool("fel-extract")
    if not extract:
        return
    key = felk_key(source)
    if key.with_suffix(".trusted.felk").is_file():
        return
    try:
        FELK_CACHE.mkdir(parents=True, exist_ok=True)
        key.with_suffix(".lean").write_text(source, encoding="utf-8")
        key.with_suffix(".reports.json").write_text(json.dumps(reports), encoding="utf-8")
        env = dict(os.environ, LEAN_PATH=lean_path())
        subprocess.Popen([str(extract), str(key.with_suffix(".lean")), str(key)], env=env, cwd=PROJECT,
                         stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.TimeoutExpired):
        pass


def felk_recheck(source, timeout=120):
    """A Result rebuilt from the proof file, after Lean's kernel re-checks every theorem in it; None if there is none."""
    check = felk_tool("fel-check")
    key = felk_key(source)
    felk, reports = key.with_suffix(".trusted.felk"), key.with_suffix(".reports.json")
    if not (check and felk.is_file() and reports.is_file()):
        return None
    key.with_suffix(".full.felk").unlink(missing_ok=True)  # the cache needs only the trusted file
    try:
        saved = json.loads(reports.read_text(encoding="utf-8"))
        done = subprocess.run([str(check), str(felk), *saved], capture_output=True, text=True, timeout=timeout)
    except (OSError, ValueError, subprocess.TimeoutExpired):
        return None
    if done.returncode != 0:
        return None
    result = Result()
    result.ran = True
    result.reports = saved
    return result


def proof_problem(text):
    """Why a proof script is not allowed, or None. Every line is indented into one `by` block, so it stays tactics."""
    found = FORBIDDEN.search(text)
    return f"a proof may not use {found.group(1)!r}" if found else None


def roots(checker, conflicts=()):
    """The records Lean must see: Lean-checked claims, conflicting pairs, axioms and words linked to Mathlib."""
    found = set(checker.lean_proofs) | {identifier for pair in conflicts for identifier in pair}
    for record in list(checker.records.values()) + list(checker.archived_records.values()):
        if record["form"] == "fel" and (record.get("lean") or record.get("subkind") == "axiom"):
            found.add(record["id"])
    return found


def verify(checker, conflicts=(), probe=False, timeout=1800, everything=False, force=False):
    """Compile, run Lean, and return (world, result, verdicts).

    verdicts maps each fel-lean-0.1 hypothesis to {"ok": bool, "reason": str, "cited": set of record ids}.
    """
    world = World(checker, conflicts, probe, None if everything else roots(checker, conflicts))
    result = run(world, timeout, force) if world.theorems or world.conflicts or probe or checker.lean_wanted else run_skipped()
    verdicts = {}
    by_name = {}
    for identifier, name in world.names.items():
        by_name[name] = identifier
    for identifier, info in world.theorems.items():
        if not result.ran:
            verdicts[identifier] = {"ok": False, "reason": f"Lean did not run: {result.problem}", "cited": set()}
            continue
        report = result.reports.get(info["theorem"])
        errors = result.errors.get(identifier)
        if errors or not proved(result, info["theorem"]):
            verdicts[identifier] = {"ok": False, "reason": (errors or ["no report from Lean"])[0], "cited": set()}
            continue
        extra = set(report["axioms"]) - info["allowed_axioms"]
        if extra:
            verdicts[identifier] = {"ok": False, "reason": f"the proof uses axioms not in from: {sorted(extra)}", "cited": set()}
            continue
        used = {info["arguments"][h] for h in report["hypotheses"] if h in info["arguments"]}
        constants = {c.split(".")[0] for c in report["constants"]} | set(report["axioms"])
        # Hypothesis types show up as constants too, so propositions count only through the hypotheses used.
        used |= {by_name[c] for c in constants if c in by_name and by_name[c] not in world.props}
        record = checker.records.get(identifier) or checker.archived_records[identifier]
        verdicts[identifier] = {"ok": True, "reason": "", "cited": used & set(record["from"])}
    return world, result, verdicts


def proved(result, theorem):
    """Lean accepted the theorem: it reported on it and the proof does not rest on sorry (what a failed proof becomes)."""
    report = result.reports.get(theorem)
    return report is not None and "sorryAx" not in report["axioms"]


def run_skipped():
    result = Result()
    result.ran = True
    return result


def proof_digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


if __name__ == "__main__":
    if sys.argv[1:] == ["serve"]:
        serve()
    else:
        sys.exit("usage: fel_lean.py serve   (started automatically by checks; FEL_LEAN_IDLE sets the idle exit in seconds)")
