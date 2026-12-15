#!/usr/bin/env python3
"""
FEL 2.0 — Controlled Natural English -> Deterministic Canonical FEL -> Lean 4 Kernel.

Milestone 1 supports:
  - Namespace declarations
  - Parameterized `Class` and `Structure` definitions (fields + laws)
  - Direct and recursive `Define` declarations
  - `Empirical` hashed-evidence proposition declarations (never silent axioms)
  - `Theorem` declarations with structured Controlled-English proof blocks:
      Assume, Have, By induction on (Base case / Inductive step),
      Split conjunction (Left / Right), Unfold, Rewrite using,
      Simplify using, By arithmetic, By reflexivity, By exact,
      Calculate (equational reasoning)
  - Deterministic canonical printer (`same AST -> same FEL -> same Lean -> same SHA-256`)
  - Live Lean 4 kernel verification (`#print axioms`, zero `sorry`) with FEL-line error mapping.
"""
from __future__ import annotations

import argparse
import dataclasses
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class Fel2Error(Exception):
    def __init__(self, msg: str, line: int | None = None):
        self.line = line
        super().__init__(f"Line {line}: {msg}" if line is not None else msg)


@dataclasses.dataclass
class FieldDecl:
    kind: str  # "field" or "law"
    name: str
    ty: str
    line: int


@dataclasses.dataclass
class RecordDecl:
    kind: str  # "Class" or "Structure"
    name: str
    params: str
    members: list[FieldDecl]
    line: int


@dataclasses.dataclass
class RecDefDecl:
    name: str
    params: str
    rec_var: str
    ret_ty: str
    base_expr: str
    step_var: str
    step_expr: str
    line: int


@dataclasses.dataclass
class SimpleDefDecl:
    name: str
    params: str
    ret_ty: str
    expr: str
    line: int


@dataclasses.dataclass
class EmpiricalDecl:
    name: str
    sha256: str
    prop: str
    line: int


@dataclasses.dataclass
class ProofStep:
    kind: str
    args: dict[str, Any]
    line: int
    children: list[ProofStep] = dataclasses.field(default_factory=list)


@dataclasses.dataclass
class TheoremDecl:
    name: str
    params: str
    prop: str
    steps: list[ProofStep]
    line: int


@dataclasses.dataclass
class Program:
    namespace: str | None
    decls: list[Any]


def _strip_dot(s: str) -> str:
    s = s.strip()
    return s[:-1].strip() if s.endswith(".") else s


def _split_csv(s: str) -> list[str]:
    return [x.strip() for x in s.split(",") if x.strip()]


def _parse_proof_block(lines: list[tuple[int, int, str]], idx: int, base_indent: int) -> tuple[list[ProofStep], int]:
    """Parse indented proof steps at indent >= base_indent."""
    steps: list[ProofStep] = []
    n = len(lines)
    while idx < n:
        ln, ind, text = lines[idx]
        if text == "End." and ind < base_indent:
            break
        if ind < base_indent:
            break

        # Block headers
        m = re.match(r"^By induction on ([A-Za-z0-9_']+):$", text)
        if m:
            var = m.group(1)
            idx += 1
            if idx >= n or lines[idx][2] != "Base case:":
                raise Fel2Error("Expected 'Base case:' inside induction block", ln)
            base_ln, base_ind, _ = lines[idx]
            idx += 1
            base_steps, idx = _parse_proof_block(lines, idx, base_ind + 1)
            if idx >= n:
                raise Fel2Error("Expected 'Inductive step <k> with <ih>:'", base_ln)
            m_step = re.match(r"^Inductive step ([A-Za-z0-9_']+) with ([A-Za-z0-9_']+):$", lines[idx][2])
            if not m_step:
                raise Fel2Error(f"Expected 'Inductive step <k> with <ih>:', got: {lines[idx][2]}", lines[idx][0])
            step_ind = lines[idx][1]
            idx += 1
            ind_steps, idx = _parse_proof_block(lines, idx, step_ind + 1)
            steps.append(
                ProofStep(
                    kind="induction",
                    args={"var": var, "step_var": m_step.group(1), "ih": m_step.group(2)},
                    line=ln,
                    children=[
                        ProofStep("base", {}, base_ln, base_steps),
                        ProofStep("succ", {}, ln, ind_steps),
                    ],
                )
            )
            continue

        m_ord = re.match(r"^By order induction on ([A-Za-z0-9_']+):$", text)
        if m_ord:
            var = m_ord.group(1)
            idx += 1
            if idx >= n or lines[idx][2] != "Base case:":
                raise Fel2Error("Expected 'Base case:' inside order induction block", ln)
            base_ln, base_ind, _ = lines[idx]
            idx += 1
            base_steps, idx = _parse_proof_block(lines, idx, base_ind + 1)
            if idx >= n:
                raise Fel2Error("Expected 'Step <m> with <ih>:'", base_ln)
            m_step = re.match(r"^Step ([A-Za-z0-9_']+) with ([A-Za-z0-9_']+):$", lines[idx][2])
            if not m_step:
                raise Fel2Error(f"Expected 'Step <m> with <ih>:', got: {lines[idx][2]}", lines[idx][0])
            step_ind = lines[idx][1]
            idx += 1
            ind_steps, idx = _parse_proof_block(lines, idx, step_ind + 1)
            steps.append(
                ProofStep(
                    kind="order_induction",
                    args={"var": var, "step_var": m_step.group(1), "ih": m_step.group(2)},
                    line=ln,
                    children=[
                        ProofStep("refl", {}, base_ln, base_steps),
                        ProofStep("step", {}, ln, ind_steps),
                    ],
                )
            )
            continue

        if text == "Split conjunction:":
            idx += 1
            if idx >= n or lines[idx][2] != "Left:":
                raise Fel2Error("Expected 'Left:' after 'Split conjunction:'", ln)
            left_ln, left_ind, _ = lines[idx]
            idx += 1
            left_steps, idx = _parse_proof_block(lines, idx, left_ind + 1)
            if idx >= n or lines[idx][2] != "Right:":
                raise Fel2Error("Expected 'Right:' inside 'Split conjunction:'", left_ln)
            right_ln, right_ind, _ = lines[idx]
            idx += 1
            right_steps, idx = _parse_proof_block(lines, idx, right_ind + 1)
            steps.append(
                ProofStep(
                    kind="split_and",
                    args={},
                    line=ln,
                    children=[
                        ProofStep("left", {}, left_ln, left_steps),
                        ProofStep("right", {}, right_ln, right_steps),
                    ],
                )
            )
            continue

        # Single-line proof tactics
        if text.startswith("Assume "):
            names = _strip_dot(text[len("Assume "):])
            steps.append(ProofStep("assume", {"names": names}, ln))
        elif text.startswith("Have "):
            m_have = re.match(r"^Have ([A-Za-z0-9_']+)\s*:\s*(.+?)\s+by\s+(.+)\.$", text)
            if not m_have:
                raise Fel2Error(f"Invalid 'Have' step: {text}", ln)
            steps.append(
                ProofStep(
                    "have",
                    {"name": m_have.group(1), "prop": m_have.group(2).strip(), "reason": m_have.group(3).strip()},
                    ln,
                )
            )
        elif text.startswith("Unfold "):
            names = _split_csv(_strip_dot(text[len("Unfold "):]))
            steps.append(ProofStep("unfold", {"names": names}, ln))
        elif text.startswith("Rewrite using "):
            lems = _split_csv(_strip_dot(text[len("Rewrite using "):]))
            steps.append(ProofStep("rewrite", {"lemmas": lems}, ln))
        elif text.startswith("Simplify using "):
            lems = _split_csv(_strip_dot(text[len("Simplify using "):]))
            steps.append(ProofStep("simp", {"lemmas": lems}, ln))
        elif text == "Simplify.":
            steps.append(ProofStep("simp", {"lemmas": []}, ln))
        elif text == "By arithmetic.":
            steps.append(ProofStep("omega", {}, ln))
        elif text == "By reflexivity.":
            steps.append(ProofStep("rfl", {}, ln))
        elif text.startswith("By exact "):
            expr = _strip_dot(text[len("By exact "):])
            steps.append(ProofStep("exact", {"expr": expr}, ln))
        elif text.startswith("Apply "):
            expr = _strip_dot(text[len("Apply "):])
            steps.append(ProofStep("apply", {"expr": expr}, ln))
        elif text.startswith("Substitute "):
            var = _strip_dot(text[len("Substitute "):])
            steps.append(ProofStep("subst", {"var": var}, ln))
        else:
            raise Fel2Error(f"Unrecognized proof step: {text}", ln)
        idx += 1

    return steps, idx


def parse_fel2(source: str) -> Program:
    raw_lines: list[tuple[int, int, str]] = []
    for i, raw in enumerate(source.splitlines(), start=1):
        # Strip `--` comments
        no_comment = raw.split("--", 1)[0].rstrip()
        if not no_comment.strip():
            continue
        indent = len(no_comment) - len(no_comment.lstrip(" "))
        raw_lines.append((i, indent, no_comment.strip()))

    namespace: str | None = None
    decls: list[Any] = []
    idx = 0
    n = len(raw_lines)

    while idx < n:
        ln, ind, text = raw_lines[idx]
        if ind != 0:
            raise Fel2Error(f"Unexpected indentation at top level: {text}", ln)

        m_ns = re.match(r"^Namespace ([A-Za-z0-9_.]+)\.$", text)
        if m_ns:
            namespace = m_ns.group(1)
            idx += 1
            continue

        m_rec = re.match(r"^(Class|Structure) ([A-Za-z0-9_']+) over (.+):$", text)
        if m_rec:
            kind, name, params = m_rec.group(1), m_rec.group(2), m_rec.group(3).strip()
            members: list[FieldDecl] = []
            idx += 1
            while idx < n and raw_lines[idx][2] != "End.":
                mln, _, mtxt = raw_lines[idx]
                mf = re.match(r"^(field|law) ([A-Za-z0-9_']+)\s*:\s*(.+)\.$", mtxt)
                if not mf:
                    raise Fel2Error(f"Invalid member inside {kind} {name}: {mtxt}", mln)
                members.append(FieldDecl(mf.group(1), mf.group(2), mf.group(3).strip(), mln))
                idx += 1
            if idx >= n or raw_lines[idx][2] != "End.":
                raise Fel2Error(f"Missing 'End.' for {kind} {name}", ln)
            decls.append(RecordDecl(kind, name, params, members, ln))
            idx += 1
            continue

        m_rdef = re.match(
            r"^Define ([A-Za-z0-9_']+)\s*(.*?)\s*by recursion on ([A-Za-z0-9_']+)\s*:\s*(.+):$",
            text,
        )
        if m_rdef:
            name, params, rec_var, ret_ty = (
                m_rdef.group(1),
                m_rdef.group(2).strip(),
                m_rdef.group(3),
                m_rdef.group(4).strip(),
            )
            idx += 1
            if idx >= n or not raw_lines[idx][2].startswith("case 0 => "):
                raise Fel2Error(f"Expected 'case 0 => ...' in Define {name}", ln)
            base_expr = _strip_dot(raw_lines[idx][2][len("case 0 => "):])
            idx += 1
            m_step = re.match(r"^case ([A-Za-z0-9_']+) \+ 1 => (.+)\.$", raw_lines[idx][2]) if idx < n else None
            if not m_step:
                raise Fel2Error(f"Expected 'case <k> + 1 => ...' in Define {name}", ln)
            step_var, step_expr = m_step.group(1), m_step.group(2).strip()
            idx += 1
            if idx >= n or raw_lines[idx][2] != "End.":
                raise Fel2Error(f"Missing 'End.' for Define {name}", ln)
            decls.append(RecDefDecl(name, params, rec_var, ret_ty, base_expr, step_var, step_expr, ln))
            idx += 1
            continue

        m_sdef = re.match(r"^Define ([A-Za-z0-9_']+)\s*(.*?)\s*:\s*(.+?)\s*:=\s*(.+)\.$", text)
        if m_sdef:
            decls.append(
                SimpleDefDecl(
                    m_sdef.group(1),
                    m_sdef.group(2).strip(),
                    m_sdef.group(3).strip(),
                    m_sdef.group(4).strip(),
                    ln,
                )
            )
            idx += 1
            continue

        m_emp = re.match(r"^Empirical ([A-Za-z0-9_']+)\s+\[sha256:([0-9a-fA-F]+)\]\s*:\s*(.+)\.$", text)
        if m_emp:
            decls.append(EmpiricalDecl(m_emp.group(1), m_emp.group(2).lower(), m_emp.group(3).strip(), ln))
            idx += 1
            continue

        m_thm = re.match(r"^Theorem ([A-Za-z0-9_']+)\s*(.*?)\s*:\s*(.+)\.$", text)
        if m_thm:
            name, params, prop = m_thm.group(1), m_thm.group(2).strip(), m_thm.group(3).strip()
            idx += 1
            if idx >= n or raw_lines[idx][2] != "Proof:":
                raise Fel2Error(f"Expected 'Proof:' after Theorem {name}", ln)
            idx += 1
            steps, idx = _parse_proof_block(raw_lines, idx, 2)
            if idx >= n or raw_lines[idx][2] != "End.":
                raise Fel2Error(f"Missing 'End.' for Theorem {name}", ln)
            decls.append(TheoremDecl(name, params, prop, steps, ln))
            idx += 1
            continue

        raise Fel2Error(f"Unrecognized top-level declaration: {text}", ln)

    return Program(namespace=namespace, decls=decls)


def _format_steps(steps: list[ProofStep], indent: int) -> list[str]:
    pad = " " * indent
    out: list[str] = []
    for st in steps:
        if st.kind == "assume":
            out.append(f"{pad}Assume {st.args['names']}.")
        elif st.kind == "have":
            out.append(f"{pad}Have {st.args['name']} : {st.args['prop']} by {st.args['reason']}.")
        elif st.kind == "unfold":
            out.append(f"{pad}Unfold {', '.join(st.args['names'])}.")
        elif st.kind == "rewrite":
            out.append(f"{pad}Rewrite using {', '.join(st.args['lemmas'])}.")
        elif st.kind == "simp":
            if st.args["lemmas"]:
                out.append(f"{pad}Simplify using {', '.join(st.args['lemmas'])}.")
            else:
                out.append(f"{pad}Simplify.")
        elif st.kind == "omega":
            out.append(f"{pad}By arithmetic.")
        elif st.kind == "rfl":
            out.append(f"{pad}By reflexivity.")
        elif st.kind == "exact":
            out.append(f"{pad}By exact {st.args['expr']}.")
        elif st.kind == "apply":
            out.append(f"{pad}Apply {st.args['expr']}.")
        elif st.kind == "subst":
            out.append(f"{pad}Substitute {st.args['var']}.")
        elif st.kind == "induction":
            out.append(f"{pad}By induction on {st.args['var']}:")
            out.append(f"{pad}  Base case:")
            out.extend(_format_steps(st.children[0].children, indent + 4))
            out.append(f"{pad}  Inductive step {st.args['step_var']} with {st.args['ih']}:")
            out.extend(_format_steps(st.children[1].children, indent + 4))
        elif st.kind == "order_induction":
            out.append(f"{pad}By order induction on {st.args['var']}:")
            out.append(f"{pad}  Base case:")
            out.extend(_format_steps(st.children[0].children, indent + 4))
            out.append(f"{pad}  Step {st.args['step_var']} with {st.args['ih']}:")
            out.extend(_format_steps(st.children[1].children, indent + 4))
        elif st.kind == "split_and":
            out.append(f"{pad}Split conjunction:")
            out.append(f"{pad}  Left:")
            out.extend(_format_steps(st.children[0].children, indent + 4))
            out.append(f"{pad}  Right:")
            out.extend(_format_steps(st.children[1].children, indent + 4))
    return out


def canonical_fel2(prog: Program) -> str:
    """Deterministic canonical FEL 2.0 printer (idempotent & lossless)."""
    lines: list[str] = []
    if prog.namespace:
        lines.append(f"Namespace {prog.namespace}.")
        lines.append("")
    for d in prog.decls:
        if isinstance(d, RecordDecl):
            lines.append(f"{d.kind} {d.name} over {d.params}:")
            for m in d.members:
                lines.append(f"  {m.kind} {m.name} : {m.ty}.")
            lines.append("End.")
        elif isinstance(d, RecDefDecl):
            p = f" {d.params}" if d.params else ""
            lines.append(f"Define {d.name}{p} by recursion on {d.rec_var} : {d.ret_ty}:")
            lines.append(f"  case 0 => {d.base_expr}.")
            lines.append(f"  case {d.step_var} + 1 => {d.step_expr}.")
            lines.append("End.")
        elif isinstance(d, SimpleDefDecl):
            p = f" {d.params}" if d.params else ""
            lines.append(f"Define {d.name}{p} : {d.ret_ty} := {d.expr}.")
        elif isinstance(d, EmpiricalDecl):
            lines.append(f"Empirical {d.name} [sha256:{d.sha256}] : {d.prop}.")
        elif isinstance(d, TheoremDecl):
            p = f" {d.params}" if d.params else ""
            lines.append(f"Theorem {d.name}{p} : {d.prop}.")
            lines.append("Proof:")
            lines.extend(_format_steps(d.steps, 2))
            lines.append("End.")
        lines.append("")
    return "\n".join(lines).rstrip() + "\n"


def _emit_reason(reason: str) -> str:
    if reason == "arithmetic":
        return "omega"
    if reason == "reflexivity":
        return "rfl"
    if reason.startswith("exact "):
        return reason
    if reason.startswith("rewrite using "):
        lems = _split_csv(reason[len("rewrite using "):])
        return f"rw [{', '.join(lems)}]"
    if reason.startswith("simplify using "):
        lems = _split_csv(reason[len("simplify using "):])
        return f"simp [{', '.join(lems)}]"
    return f"exact {reason}"


def _emit_steps(steps: list[ProofStep], indent: int, out: list[str], src_map: dict[int, int]) -> None:
    pad = " " * indent
    def add(line_text: str, fel_line: int) -> None:
        out.append(line_text)
        src_map[len(out)] = fel_line

    for st in steps:
        if st.kind == "assume":
            add(f"{pad}intro {st.args['names']}", st.line)
        elif st.kind == "have":
            add(f"{pad}have {st.args['name']} : {st.args['prop']} := by {_emit_reason(st.args['reason'])}", st.line)
        elif st.kind == "unfold":
            add(f"{pad}dsimp only [{', '.join(st.args['names'])}]", st.line)
        elif st.kind == "rewrite":
            add(f"{pad}rw [{', '.join(st.args['lemmas'])}]", st.line)
        elif st.kind == "simp":
            if st.args["lemmas"]:
                add(f"{pad}simp [{', '.join(st.args['lemmas'])}]", st.line)
            else:
                add(f"{pad}simp", st.line)
        elif st.kind == "omega":
            add(f"{pad}omega", st.line)
        elif st.kind == "rfl":
            add(f"{pad}rfl", st.line)
        elif st.kind == "exact":
            add(f"{pad}exact {st.args['expr']}", st.line)
        elif st.kind == "apply":
            add(f"{pad}apply {st.args['expr']}", st.line)
        elif st.kind == "subst":
            add(f"{pad}subst {st.args['var']}", st.line)
        elif st.kind == "induction":
            add(f"{pad}induction {st.args['var']} with", st.line)
            add(f"{pad}| zero =>", st.children[0].line)
            _emit_steps(st.children[0].children, indent + 2, out, src_map)
            add(f"{pad}| succ {st.args['step_var']} {st.args['ih']} =>", st.children[1].line)
            _emit_steps(st.children[1].children, indent + 2, out, src_map)
        elif st.kind == "order_induction":
            add(f"{pad}induction {st.args['var']} with", st.line)
            add(f"{pad}| refl =>", st.children[0].line)
            _emit_steps(st.children[0].children, indent + 2, out, src_map)
            add(f"{pad}| @step {st.args['step_var']} _ {st.args['ih']} =>", st.children[1].line)
            _emit_steps(st.children[1].children, indent + 2, out, src_map)
        elif st.kind == "split_and":
            add(f"{pad}constructor", st.line)
            add(f"{pad}·", st.children[0].line)
            _emit_steps(st.children[0].children, indent + 2, out, src_map)
            add(f"{pad}·", st.children[1].line)
            _emit_steps(st.children[1].children, indent + 2, out, src_map)


def compile_to_lean(prog: Program) -> tuple[str, dict[int, int], list[str]]:
    """Compile FEL 2.0 AST deterministically to Lean 4 core (zero Mathlib)."""
    out: list[str] = []
    src_map: dict[int, int] = {}
    theorems: list[str] = []

    def add(line_text: str, fel_line: int = 1) -> None:
        out.append(line_text)
        src_map[len(out)] = fel_line

    add("-- Generated deterministically by FEL 2.0 (tools/fel2.py)")
    if prog.namespace:
        add(f"namespace {prog.namespace}")
        add("")

    for d in prog.decls:
        if isinstance(d, RecordDecl):
            kw = "class" if d.kind == "Class" else "structure"
            add(f"{kw} {d.name} {d.params} where", d.line)
            for m in d.members:
                add(f"  {m.name} : {m.ty}", m.line)
            add("", d.line)
        elif isinstance(d, RecDefDecl):
            p = f" {d.params}" if d.params else ""
            add(f"def {d.name}{p} : Nat → {d.ret_ty}", d.line)
            add(f"  | 0 => {d.base_expr}", d.line)
            add(f"  | {d.step_var} + 1 => {d.step_expr}", d.line)
            add("", d.line)
        elif isinstance(d, SimpleDefDecl):
            p = f" {d.params}" if d.params else ""
            add(f"def {d.name}{p} : {d.ret_ty} := {d.expr}", d.line)
            add("", d.line)
        elif isinstance(d, EmpiricalDecl):
            add(f"-- Empirical premise (WMFS hash sha256:{d.sha256}; NOT an axiom)", d.line)
            add(f"def {d.name} : Prop := {d.prop}", d.line)
            add("", d.line)
        elif isinstance(d, TheoremDecl):
            p = f" {d.params}" if d.params else ""
            add(f"theorem {d.name}{p} : {d.prop} := by", d.line)
            _emit_steps(d.steps, 2, out, src_map)
            add("", d.line)
            theorems.append(d.name)

    if prog.namespace:
        add(f"end {prog.namespace}")
        add("")

    for thm in theorems:
        fq = f"{prog.namespace}.{thm}" if prog.namespace else thm
        add(f"#print axioms {fq}")

    return "\n".join(out).rstrip() + "\n", src_map, theorems


def verify_fel2(source: str) -> dict[str, Any]:
    prog = parse_fel2(source)
    canon = canonical_fel2(prog)
    # Re-parse canonical to guarantee determinism
    prog_canon = parse_fel2(canon)
    lean_src, src_map, theorems = compile_to_lean(prog_canon)
    canon_sha = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    lean_sha = hashlib.sha256(lean_src.encode("utf-8")).hexdigest()
    fel_lines = canon.splitlines()

    with tempfile.NamedTemporaryFile(mode="w", suffix=".lean", delete=False, encoding="utf-8") as tf:
        tf.write(lean_src)
        tmp_path = Path(tf.name)

    try:
        proc = subprocess.run(["lean", str(tmp_path)], capture_output=True, text=True, timeout=60)
        raw_out = (proc.stdout or "") + "\n" + (proc.stderr or "")
    finally:
        try:
            tmp_path.unlink()
        except OSError:
            pass

    if proc.returncode != 0:
        # Map Lean error lines back to FEL 2.0 lines
        mapped_errors = []
        for m in re.finditer(rf"{re.escape(str(tmp_path))}:(\d+):(\d+):\s*error:\s*(.+)", raw_out):
            lean_ln = int(m.group(1))
            fel_ln = src_map.get(lean_ln, 1)
            fel_stmt = fel_lines[fel_ln - 1].strip() if 1 <= fel_ln <= len(fel_lines) else ""
            mapped_errors.append(
                {
                    "fel_line": fel_ln,
                    "fel_text": fel_stmt,
                    "lean_line": lean_ln,
                    "message": m.group(3).strip(),
                }
            )
        return {
            "ok": False,
            "canonical_sha256": canon_sha,
            "lean_sha256": lean_sha,
            "theorems": theorems,
            "axioms": {},
            "errors": mapped_errors,
            "raw_output": raw_out.strip()[-1500:],
        }

    # Parse `#print axioms` output
    axioms_by_thm: dict[str, list[str]] = {}
    bad_axioms: list[str] = []
    for line in raw_out.splitlines():
        m_none = re.match(r"^'([^']+)' does not depend on any axioms", line.strip())
        if m_none:
            axioms_by_thm[m_none.group(1)] = []
        m_ax = re.match(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", line.strip())
        if m_ax:
            axs = [a.strip() for a in m_ax.group(2).split(",") if a.strip()]
            axioms_by_thm[m_ax.group(1)] = axs
            for a in axs:
                if a not in ALLOWED_AXIOMS:
                    bad_axioms.append(f"{m_ax.group(1)}:{a}")

    return {
        "ok": len(bad_axioms) == 0 and len(axioms_by_thm) == len(theorems),
        "canonical_sha256": canon_sha,
        "lean_sha256": lean_sha,
        "theorems": theorems,
        "axioms": axioms_by_thm,
        "bad_axioms": bad_axioms,
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="FEL 2.0 Controlled English -> Lean 4 compiler & verifier")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_can = sub.add_parser("canonical")
    p_can.add_argument("file")

    p_cmp = sub.add_parser("compile")
    p_cmp.add_argument("file")
    p_cmp.add_argument("-o", "--out", default="")

    p_ver = sub.add_parser("verify")
    p_ver.add_argument("file")

    args = ap.parse_args()
    src = Path(args.file).read_text(encoding="utf-8")

    if args.cmd == "canonical":
        print(canonical_fel2(parse_fel2(src)), end="")
    elif args.cmd == "compile":
        prog = parse_fel2(canonical_fel2(parse_fel2(src)))
        lean_src, _, _ = compile_to_lean(prog)
        if args.out:
            Path(args.out).write_text(lean_src, encoding="utf-8")
            print(f"Wrote {args.out} (sha256:{hashlib.sha256(lean_src.encode()).hexdigest()[:16]})")
        else:
            print(lean_src, end="")
    elif args.cmd == "verify":
        res = verify_fel2(src)
        print(json.dumps(res, indent=2))
        sys.exit(0 if res["ok"] else 1)


if __name__ == "__main__":
    main()
