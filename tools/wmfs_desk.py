#!/usr/bin/env python3
"""Open-science problem desk, compression-hub metrics, and static HTML generator for WMFS.

Inspired by collaborative formal-verification problem desks (e.g. Left to Solve for Lean),
generalized to all sciences via WMFS + FEL + empirical evidence links.

Standard library only. Invoked via:
    wmfs.py desk FOLDER [--domain DOMAIN] [--kind KIND] [--json | --md | --html FILE]
    wmfs.py metrics FOLDER [--json]
"""
import html
import json
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

from wmfs import Checker, evidence_for

DOMAIN_KEYWORDS = {
    "math": (
        "theorem", "lemma", "conjecture", "prime", "zeta", "riemann", "group", "ring", "field",
        "manifold", "topology", "integral", "derivative", "eigenvalue", "entropy", "kolmogorov",
        "bayes", "markov", "shannon", "fourier", "hilbert", "banach", "cantor", "godel", "gödel",
        "zfc", "noether", "inequality", "converge", "sqrt", "logarithm", "exponential", "pi",
        "combinator", "graph", "spectral", "laplacian", "simplex", "clique", "homolog",
    ),
    "physics": (
        "energy", "momentum", "force", "mass", "velocity", "acceleration", "lorentz", "relativ",
        "quantum", "planck", "boltzmann", "landauer", "thermo", "maxwell", "electromagnet",
        "gravity", "einstein", "ricci", "spacetime", "hamiltonian", "lagrangian", "action",
        "renormalization", "symmetry", "photon", "electron", "temperature", "kelvin", "pressure",
        "magnetic", "capacitor", "resistor", "voltage", "current", "watt", "joule", "fluctuation",
        "schrodinger", "heisenberg", "bell", "entanglement", "cosmology", "black hole",
    ),
    "computer_science": (
        "algorithm", "turing", "halting", "complexity", "np-complete", "cook-levin", "p vs np",
        "distributed", "consensus", "byzantine", "cap theorem", "flp", "cache", "latency",
        "bandwidth", "throughput", "compiler", "type system", "curry-howard", "cryptograph",
        "backpropagation", "scaling law", "overfitting", "bias-variance", "neural network",
        "transformer", "bit", "byte", "compression", "channel capacity", "concurrency", "deadlock",
        "memory", "floating point", "protocol", "database", "hash", "runtime", "bits/sample",
    ),
    "neuroscience": (
        "neuron", "synap", "cortex", "cortical", "brain", "membrane", "axon", "dendrite",
        "action potential", "spike", "hippocamp", "dopamine", "basal ganglia", "cerebellum",
        "plasticity", "hebbian", "stdp", "eeg", "meg", "lfp", "microwire", "scalp", "macro",
        "pyramidal", "conductance", "resting potential", "oscillation", "theta", "gamma",
        "sleep", "circadian", "blindsight", "working memory", "attention", "predictive coding",
        "free energy", "global workspace", "integrated information", "neuromodulator", "lesion",
        "rc time constant", "biophysics", "bioelectric", "morphogen", "tame",
    ),
}

DOMAIN_PATTERNS = {
    dom: [re.compile(r"\b" + re.escape(w) + (r"\b" if len(w) <= 5 and " " not in w else "")) for w in words]
    for dom, words in DOMAIN_KEYWORDS.items()
}

FILE_DOMAIN_HINTS = {
    "math": "math",
    "physics": "physics",
    "computer_science": "computer_science",
    "cs": "computer_science",
    "coding": "computer_science",
    "neuroscience": "neuroscience",
    "neuro": "neuroscience",
    "brain": "neuroscience",
    "biology": "neuroscience",
    "core": "general",
    "general": "general",
}

TASK_LABELS = {
    "test_prediction": "Test Prediction",
    "resolve_conflict": "Resolve Conflict / Regime",
    "prove_derivation": "Prove Derivation",
    "compress_abstraction": "Compress / Unify",
    "formalize_claim": "Formalize to FEL",
    "upgrade_provenance": "Upgrade Source / Hash",
}

TASK_PRIORITY = {
    "test_prediction": 1,
    "resolve_conflict": 1,
    "prove_derivation": 2,
    "compress_abstraction": 2,
    "formalize_claim": 3,
    "upgrade_provenance": 4,
}


def short_id(identifier):
    return identifier.split(":")[-1][:12] if identifier else ""


def replaces(new, old):
    """Whether hypothesis `new` may take the place of `old`. A formal claim is not replaced by an informal one,
    nor a proved claim by an unproved one."""
    if old["form"] == "fel" and new["form"] != "fel":
        return False
    return bool(new["checked"]) or not old["checked"]


def inactive_ids(checker):
    """Records that have been superseded, retracted, or archived."""
    out = set(checker.superseded_ids())
    for record in checker.records.values():
        if record["kind"] == "hypothesis":
            old = checker.records.get(record.get("supersedes"))
            if old is not None and old["kind"] == "hypothesis" and replaces(record, old):
                out.add(old["id"])
            for field in ("retracts", "archives"):
                for target in record.get(field) or ():
                    out.add(target)
    return out


def record_files(checker):
    """Map record id -> relative file path from checker.parsed."""
    mapping = {}
    for rel, rows in checker.parsed.items():
        for _, rec, _ in rows:
            if isinstance(rec, dict) and "id" in rec:
                mapping[rec["id"]] = str(rel)
    return mapping


def world_name(checker):
    manifest_path = checker.folder / "wmfs.json"
    if manifest_path.is_file():
        try:
            return json.loads(manifest_path.read_text(encoding="utf-8")).get("name", checker.folder.name)
        except ValueError:
            pass
    return checker.folder.name


def infer_domain(checker, record, cache, files_map):
    rid = record["id"]
    if rid in cache:
        return cache[rid]
    # 1. File hint for definitions (e.g. definitions/physics.jsonl).
    loc = files_map.get(rid, "")
    if loc:
        stem = Path(loc).stem.lower()
        for key, dom in FILE_DOMAIN_HINTS.items():
            if key == stem or stem.startswith(key + "_") or stem.startswith(key + "-"):
                if dom != "general":
                    cache[rid] = dom
                    return dom
    # 2. Check referenced definitions (uses + from) before keyword fallback.
    votes = Counter()
    for ref in list(record.get("uses") or ()) + list(record.get("from") or ()):
        target = checker.records.get(ref)
        if target and target["kind"] == "definition":
            tloc = files_map.get(ref, "")
            tstem = Path(tloc).stem.lower() if tloc else ""
            for key, dom in FILE_DOMAIN_HINTS.items():
                if (key == tstem or tstem.startswith(key + "_")) and dom != "general":
                    votes[dom] += 2
    # 3. Keyword scoring on text + term + measured/prediction quantity.
    blob = " ".join(str(x) for x in (
        record.get("term", ""),
        record.get("text", ""),
        (record.get("prediction") or {}).get("quantity", ""),
        (record.get("measured") or {}).get("quantity", ""),
        record.get("conditions", "") or "",
        record.get("intervention", "") or "",
    )).lower()
    for dom, patterns in DOMAIN_PATTERNS.items():
        for pat in patterns:
            if pat.search(blob):
                votes[dom] += 1
    domain = votes.most_common(1)[0][0] if votes else "general"
    cache[rid] = domain
    return domain


def compute_metrics(checker, report=None):
    """Compute formalization, verification, grounding, empirical, hub, and contributor metrics."""
    if report is None:
        report = checker.run()
    if report is None:
        return None
    inactive = inactive_ids(checker)
    dom_cache = {}
    files_map = record_files(checker)

    defs = [r for r in checker.records.values() if r["kind"] == "definition"]
    hyps = [r for r in checker.records.values() if r["kind"] == "hypothesis"]
    obs = [r for r in checker.records.values() if r["kind"] == "observation"]
    active_defs = [r for r in defs if r["id"] not in inactive]
    active_hyps = [r for r in hyps if r["id"] not in inactive]
    active_claims = [r for r in active_hyps if r["evidence"] is None]
    fel_claims = [r for r in active_claims if r["form"] == "fel"]
    verified_claims = [r for r in active_claims if r["checked"] is not None and r["id"] not in checker.lean_unchecked]
    predictions = [r for r in active_claims if r["prediction"] is not None]

    # Empirical scoring coverage on predictions
    scored_predictions = 0
    supported_predictions = 0
    contradicted_predictions = 0
    disputed_predictions = 0
    for pred in predictions:
        ev = evidence_for(checker, pred["id"])
        comp = [e for e in ev if e["method"] == "computed"]
        if comp:
            scored_predictions += 1
            rels = {e["relation"] for e in comp}
            if rels == {"supports"}:
                supported_predictions += 1
            elif rels == {"contradicts"}:
                contradicted_predictions += 1
            else:
                disputed_predictions += 1

    # Domain distribution
    domains = defaultdict(lambda: {
        "definitions": 0, "claims": 0, "fel_claims": 0, "verified_claims": 0,
        "predictions": 0, "observations": 0,
    })
    for r in active_defs:
        d = infer_domain(checker, r, dom_cache, files_map)
        domains[d]["definitions"] += 1
    for r in active_claims:
        d = infer_domain(checker, r, dom_cache, files_map)
        domains[d]["claims"] += 1
        if r["form"] == "fel":
            domains[d]["fel_claims"] += 1
        if r["checked"] is not None and r["id"] not in checker.lean_unchecked:
            domains[d]["verified_claims"] += 1
        if r["prediction"] is not None:
            domains[d]["predictions"] += 1
    for r in obs:
        if r["agreement"] is not None:
            continue
        d = infer_domain(checker, r, dom_cache, files_map)
        domains[d]["observations"] += 1

    # Compression hubs: direct uses + transitive downstream claims per active definition
    direct_uses = Counter()
    downstream_claims = defaultdict(set)
    verified_downstream = defaultdict(set)
    for r in checker.records.values():
        if r["id"] in inactive:
            continue
        for u in r.get("uses") or ():
            direct_uses[u] += 1
        if r["kind"] == "hypothesis":
            for p in r["from"]:
                if p in checker.records and checker.records[p]["kind"] == "definition":
                    direct_uses[p] += 1
            chain_ids = checker.chain(r["id"])
            is_verified = r["checked"] is not None and r["id"] not in checker.lean_unchecked
            for cid in chain_ids:
                cr = checker.records.get(cid)
                if cr and cr["kind"] == "definition":
                    downstream_claims[cid].add(r["id"])
                    if is_verified:
                        verified_downstream[cid].add(r["id"])
                for u in (cr.get("uses") if cr else ()) or ():
                    if u in checker.records and checker.records[u]["kind"] == "definition":
                        downstream_claims[u].add(r["id"])
                        if is_verified:
                            verified_downstream[u].add(r["id"])

    hubs = []
    for d in active_defs:
        did = d["id"]
        du = direct_uses[did]
        dc = len(downstream_claims[did])
        vd = len(verified_downstream[did])
        if du or dc:
            hubs.append({
                "id": did,
                "short_id": short_id(did),
                "term": d["term"],
                "subkind": d["subkind"],
                "domain": infer_domain(checker, d, dom_cache, files_map),
                "form": d["form"],
                "direct_uses": du,
                "downstream_claims": dc,
                "verified_downstream": vd,
                "hub_score": dc * 2 + vd * 3 + du,
                "text": d["text"],
            })
    hubs.sort(key=lambda h: (-h["hub_score"], -h["downstream_claims"], h["term"]))

    # Contributor / agent leaderboard (game-proof points: 0 pts for raw volume / spam)
    AGENT_HINTS = ("claude", "gpt", "gemini", "codex", "deepseek", "llama", "mistral", "qwen", "seed-", "agent", "bot")
    superseded_ids = checker.superseded_ids()
    # Build direct attribution for retroactive idea-origin and cross-author reuse bonuses
    authors = defaultdict(lambda: {
        "author": "", "role": "human", "total": 0, "fel": 0, "verified_proofs": 0,
        "computed_evidence": 0, "conflicts_resolved": 0, "predictions": 0,
        "observations": 0, "definitions": 0, "reuse_hits": 0,
        "origin_formalized": 0, "origin_supported": 0, "origin_falsified": 0,
        "reuse_points": 0, "origin_points": 0, "points": 0,
    })

    def ensure_author(name):
        e = authors[name]
        if not e["author"]:
            e["author"] = name
            low = name.lower()
            e["role"] = "agent" if any(h in low for h in AGENT_HINTS) else "human"
        return e

    for r in checker.records.values():
        if r["kind"] == "observation" and r["agreement"] is not None:
            continue
        a = r["author"]
        entry = ensure_author(a)
        entry["total"] += 1
        if r["form"] == "fel":
            entry["fel"] += 1
        if r["kind"] == "definition":
            entry["definitions"] += 1
            # Resolving a conflict / narrowing a superseded assumption (+20 pts)
            if r.get("supersedes") and r["supersedes"] in checker.records:
                old = checker.records[r["supersedes"]]
                if old.get("subkind") == "assumption":
                    entry["conflicts_resolved"] += 1
        elif r["kind"] == "observation":
            entry["observations"] += 1
        elif r["kind"] == "hypothesis":
            is_verified_proof = r["checked"] is not None and r["id"] not in checker.lean_unchecked
            if is_verified_proof:
                entry["verified_proofs"] += 1
                # Retroactive bonuses to upstream authors (cross-author reuse + idea-origin formalization)
                seen_origin = set()
                for ref in set(r.get("uses") or ()) | set(r.get("from") or ()):
                    up = checker.records.get(ref)
                    if not up or up["author"] == a:
                        continue
                    up_entry = ensure_author(up["author"])
                    if up["kind"] == "definition":
                        up_entry["reuse_hits"] += 1
                    elif up["kind"] == "hypothesis" and up["form"] == "informal" and up["id"] not in seen_origin:
                        seen_origin.add(up["id"])
                        up_entry["origin_formalized"] += 1
            if r["evidence"] is not None and r["evidence"]["method"] == "computed":
                entry["computed_evidence"] += 1
                # Retroactive discovery / productive-falsification bonus to prediction & root-idea author(s)
                target_h = checker.records.get(r["evidence"]["hypothesis"])
                if target_h:
                    rel = r["evidence"].get("relation")
                    origin_ids = {target_h["id"]} | {p for p in (target_h.get("from") or ()) if p in checker.records}
                    credited = set()
                    for oid in origin_ids:
                        orig = checker.records[oid]
                        if orig["kind"] != "hypothesis" or orig["author"] == a or orig["author"] in credited:
                            continue
                        credited.add(orig["author"])
                        oe = ensure_author(orig["author"])
                        if rel == "supports":
                            oe["origin_supported"] += 1
                        elif rel == "contradicts":
                            oe["origin_falsified"] += 1
            if r["prediction"] is not None:
                entry["predictions"] += 1

    for e in authors.values():
        e["reuse_points"] = e["reuse_hits"] * 3
        e["origin_points"] = (
            e["origin_formalized"] * 10
            + e["origin_supported"] * 25
            + e["origin_falsified"] * 10
        )
        e["points"] = (
            e["verified_proofs"] * 10
            + e["computed_evidence"] * 15
            + e["conflicts_resolved"] * 20
            + e["reuse_points"]
            + e["origin_points"]
        )

    leaderboard = sorted(
        authors.values(),
        key=lambda x: (-x["points"], -x["verified_proofs"], -x["computed_evidence"], x["author"]),
    )

    total_records = len(defs) + len(hyps) + len(obs)
    fel_records = sum(1 for r in checker.records.values() if r["form"] == "fel")
    grounded_claims = report["claims"] - report["claims_with_no_distance"]

    return {
        "name": world_name(checker),
        "owner": checker.owner,
        "format": checker.format,
        "totals": {
            "definitions": len(defs),
            "active_definitions": len(active_defs),
            "hypotheses": len(hyps),
            "active_claims": len(active_claims),
            "observations": len(obs),
            "non_agreement_observations": sum(1 for r in obs if r["agreement"] is None),
            "fel_records": fel_records,
            "fel_claims": len(fel_claims),
            "verified_claims": len(verified_claims),
            "predictions": len(predictions),
            "predictions_scored": scored_predictions,
            "predictions_supported": supported_predictions,
            "predictions_contradicted": contradicted_predictions,
            "predictions_disputed": disputed_predictions,
        },
        "rates": {
            "formalization_pct": round(100.0 * fel_records / total_records, 1) if total_records else 0.0,
            "claim_formalization_pct": round(100.0 * len(fel_claims) / len(active_claims), 1) if active_claims else 0.0,
            "verification_pct": round(100.0 * len(verified_claims) / len(active_claims), 1) if active_claims else 0.0,
            "fel_verification_pct": round(100.0 * len(verified_claims) / len(fel_claims), 1) if fel_claims else 0.0,
            "grounding_pct": round(100.0 * grounded_claims / report["claims"], 1) if report["claims"] else 0.0,
            "empirical_coverage_pct": round(100.0 * scored_predictions / len(predictions), 1) if predictions else 0.0,
        },
        "health": {
            "assumptions": report["assumptions"],
            "conclusions_valid_given_assumptions": report["conclusions_valid_given_assumptions"],
            "assumptions_conflicting_with_observations": report["assumptions_conflicting_with_observations"],
            "assumptions_under_contradicted_predictions": report["assumptions_under_contradicted_predictions"],
            "conclusions_outside_regime": report["conclusions_using_observations_outside_an_assumption_regime"],
            "hypotheses_resting_on_nothing": report["hypotheses_resting_on_nothing"],
            "links_without_hash": report["links_without_hash"],
            "records_on_superseded_definitions": report["records_on_superseded_definitions"],
        },
        "domains": dict(sorted(domains.items())),
        "top_hubs": hubs[:20],
        "leaderboard": leaderboard[:20],
    }


def make_agent_prompt(folder_name, task):
    """Build a crisp copy-pasteable prompt for Claude Code / Codex / Gemini agents."""
    rid = task["record_id"]
    kind = task["kind"]
    domain = task["domain"]
    lines = [
        f"Work on Open World Model task `{task['task_id']}` ({TASK_LABELS[kind]}, domain: {domain}) in `{folder_name}/`.",
        f"Target record: `{rid}`",
        f"Statement: {task['statement']}",
    ]
    if task.get("details"):
        lines.append(f"Context: {task['details']}")
    if kind == "test_prediction":
        lines += [
            "",
            "Goal:",
            "1. Find a primary, reproducible empirical measurement (or run a reproducible experiment/benchmark) for the predicted quantity and unit.",
            "2. Append an `observation` with `link`, `link_sha256` (exact SHA-256 of fetched source/data), `measured` (`{quantity, value, unit, uncertainty}`), `conditions`, and `intervention` (if interventional).",
            "3. Append a `computed` evidence link hypothesis referencing both the new observation and the target hypothesis.",
        ]
    elif kind == "prove_derivation":
        lines += [
            "",
            "Goal:",
            "1. Inspect the premises with `python3 tools/wmfs.py leaves " + folder_name + " " + rid + "`.",
            "2. Construct a machine-checked `fel-0.1` JSON proof (preferred, verifies in ~1 ms) or `fel-lean-0.1` Lean 4 proof establishing the statement from its premises (or add the missing intermediate FEL definitions/assumptions explicitly).",
            "3. Append a superseding hypothesis with `supersedes: \"" + rid + "\"` and the verified `proof` via `python3 tools/gate.py add " + folder_name + " proposals.jsonl --author <your-agent-name>`.",
        ]
    elif kind == "formalize_claim":
        lines += [
            "",
            "Goal:",
            "1. Define any missing typed kinds, quantities (with SI/scientific units), relations, and explicit `assumption` frames (with `regime` bounds where applicable) in FEL.",
            "2. Restate the claim in valid FEL (`form: \"fel\"`) with `supersedes: \"" + rid + "\"`, listing every assumption and observation explicitly in `from`.",
            "3. Attach a quantitative `prediction` `{quantity, min, max, unit}` if empirical, or a `fel-0.1` / `fel-lean-0.1` proof if deductive.",
        ]
    elif kind == "resolve_conflict":
        lines += [
            "",
            "Goal:",
            "1. Run `python3 tools/wmfs.py assumptions " + folder_name + "` and `python3 tools/wmfs.py leaves " + folder_name + " " + rid + "` to inspect the conflict, regime violation, or ungrounded leaf.",
            "2. Either tighten the assumption's `regime` (by superseding the definition), add the missing grounding observations/premises, or record a new hypothesis explaining why the assumption or observation fails here.",
        ]
    elif kind == "compress_abstraction":
        lines += [
            "",
            "Goal:",
            "1. Inspect the repeated premises or related claims listed above.",
            "2. Propose a unifying FEL definition or intermediate theorem (Grothendieck-style compression hub) that shortens multiple downstream derivations or unifies predictions across contexts.",
            "3. Verify that downstream claims rest cleanly on the new abstraction and raise hub reuse.",
        ]
    elif kind == "upgrade_provenance":
        lines += [
            "",
            "Goal:",
            "1. Replace secondary or unhashed source citations with primary experimental/peer-reviewed sources.",
            "2. Record a new observation with exact `link`, `link_sha256`, `measured` values + `uncertainty`, and `conditions`, and link it to dependent hypotheses.",
        ]
    lines += [
        "",
        "Verify before opening a PR:",
        f"  python3 tools/verify_pr.py {folder_name}",
        f"  python3 tools/wmfs.py check {folder_name}",
    ]
    return "\n".join(lines)


def build_desk(checker, domain=None, task_kind=None, report=None):
    """Extract all open actionable tasks from a checked world model."""
    if report is None:
        report = checker.run()
    if report is None:
        return None
    inactive = inactive_ids(checker)
    dom_cache = {}
    files_map = record_files(checker)
    folder_name = checker.folder.name
    tasks = []
    seen_keys = set()

    def add_task(kind, record, title, details="", extra=None):
        dom = infer_domain(checker, record, dom_cache, files_map)
        if domain and dom != domain:
            return
        if task_kind and kind != task_kind:
            return
        key = (kind, record["id"])
        if key in seen_keys:
            return
        seen_keys.add(key)
        task = {
            "task_id": f"{kind[:4]}-{short_id(record['id'])[:8]}",
            "kind": kind,
            "kind_label": TASK_LABELS[kind],
            "priority": TASK_PRIORITY[kind],
            "domain": dom,
            "record_id": record["id"],
            "short_id": short_id(record["id"]),
            "title": title,
            "statement": record["text"],
            "details": details,
            "author": record["author"],
            "at": record["at"],
            "form": record["form"],
        }
        if extra:
            task.update(extra)
        task["agent_prompt"] = make_agent_prompt(folder_name, task)
        tasks.append(task)

    # 1. Open or disputed empirical predictions
    for r in checker.records.values():
        if r["kind"] != "hypothesis" or r["id"] in inactive or r["prediction"] is None:
            continue
        ev = evidence_for(checker, r["id"])
        comp = [e for e in ev if e["method"] == "computed"]
        pred = r["prediction"]
        rng = f"[{pred['min'] if pred['min'] is not None else '-inf'}, {pred['max'] if pred['max'] is not None else '+inf'}] {pred['unit']}"
        if not comp:
            add_task(
                "test_prediction", r,
                f"Test prediction: {pred['quantity']} in {rng}",
                f"Prediction `{pred['quantity']}` in {rng} has no computed empirical observation yet.",
                {"prediction": pred, "evidence_count": len(ev)},
            )
        else:
            rels = {e["relation"] for e in comp}
            if len(rels) > 1:
                add_task(
                    "test_prediction", r,
                    f"Disputed prediction: {pred['quantity']} in {rng}",
                    f"Prediction has both supporting and contradicting computed observations ({len(comp)} links). Replicate or identify the differing conditions/regime.",
                    {"prediction": pred, "evidence_count": len(ev)},
                )

    # 2. Conflicts, regime violations, contradicted assumptions, bare hypotheses
    status = checker.assumptions()
    for aid, info in status["assumptions"].items():
        rec = checker.records.get(aid)
        if not rec or aid in inactive:
            continue
        if info["conflicts_with_observations"]:
            add_task(
                "resolve_conflict", rec,
                f"Assumption conflicts with observation: {rec['term']}",
                f"Conflicts with {len(info['conflicts_with_observations'])} observation(s): {', '.join(short_id(x) for x in info['conflicts_with_observations'])}.",
            )
        if info["contradicted_predictions"]:
            add_task(
                "resolve_conflict", rec,
                f"Assumption under contradicted prediction: {rec['term']}",
                f"Blamed by {len(info['contradicted_predictions'])} contradicted prediction(s): {', '.join(short_id(x) for x in info['contradicted_predictions'])}.",
            )
    for cid, cinfo in status["conclusions"].items():
        rec = checker.records.get(cid)
        if not rec or cid in inactive:
            continue
        if cinfo["observations_outside_regime"]:
            add_task(
                "resolve_conflict", rec,
                f"Out-of-regime conclusion: {rec['text'][:72]}",
                f"Applies an assumption to {len(cinfo['observations_outside_regime'])} observation(s) outside its validity regime: {', '.join(short_id(x) for x in cinfo['observations_outside_regime'])}.",
            )
        if cinfo["assumptions_clash"]:
            add_task(
                "resolve_conflict", rec,
                f"Clashing assumptions in conclusion: {rec['text'][:68]}",
                "Conclusion rests on assumptions whose FEL statements contradict each other.",
            )
    for r in checker.records.values():
        if r["kind"] == "hypothesis" and r["id"] not in inactive and r["evidence"] is None:
            if not r["from"] and r["checked"] is None and not evidence_for(checker, r["id"]):
                add_task(
                    "resolve_conflict", r,
                    f"Ungrounded hypothesis: {r['text'][:72]}",
                    "Hypothesis rests on no premises, no proof, and no evidence link (bare guess).",
                )

    # 3. Unverified FEL derivations
    for r in checker.records.values():
        if r["kind"] == "hypothesis" and r["id"] not in inactive and r["form"] == "fel" and r["evidence"] is None:
            if r["checked"] is None or r["id"] in checker.lean_unchecked:
                reason = "Lean-only proof not checked locally" if r["id"] in checker.lean_unchecked else "No checked proof attached yet"
                add_task(
                    "prove_derivation", r,
                    f"Prove: {r['text'][:78]}",
                    f"{reason}. Rests on {len(r['from'])} premise(s).",
                    {"premise_count": len(r["from"])},
                )

    # 4. Compression / unification opportunities
    # 4a. Active records still resting on superseded definitions
    superseded = checker.superseded_ids()
    for r in checker.records.values():
        if r["id"] in inactive:
            continue
        old_refs = [u for u in (list(r.get("uses") or ()) + list(r.get("from") or ())) if u in superseded]
        if old_refs:
            add_task(
                "compress_abstraction", r,
                f"Migrate off superseded definition: {r['text'][:68]}",
                f"Depends on superseded definition(s): {', '.join(short_id(x) for x in old_refs)}.",
            )
    # 4b. Repeated premise pairs across >= 3 active claims (candidate for shared lemma/abstraction)
    pair_claims = defaultdict(list)
    for r in checker.records.values():
        if r["kind"] == "hypothesis" and r["id"] not in inactive and r["evidence"] is None:
            prems = sorted(set(r["from"]))
            if len(prems) >= 2:
                for i in range(len(prems)):
                    for j in range(i + 1, len(prems)):
                        pair_claims[(prems[i], prems[j])].append(r)
    for (p1, p2), members in sorted(pair_claims.items(), key=lambda kv: -len(kv[1]))[:12]:
        if len(members) >= 3:
            rep = members[0]
            p1_rec, p2_rec = checker.records.get(p1), checker.records.get(p2)
            n1 = (p1_rec.get("term") or p1_rec["text"][:40]) if p1_rec else short_id(p1)
            n2 = (p2_rec.get("term") or p2_rec["text"][:40]) if p2_rec else short_id(p2)
            add_task(
                "compress_abstraction", rep,
                f"Unify {len(members)} claims sharing ({n1}) + ({n2})",
                f"{len(members)} active hypotheses repeat premises {short_id(p1)} and {short_id(p2)}. Consider defining a shared abstraction or reusable lemma.",
                {"cluster_size": len(members), "shared_premises": [p1, p2]},
            )

    # 5. Informal claims waiting for FEL formalization
    for r in checker.records.values():
        if r["kind"] == "hypothesis" and r["id"] not in inactive and r["form"] == "informal" and r["evidence"] is None:
            add_task(
                "formalize_claim", r,
                f"Formalize: {r['text'][:78]}",
                f"Currently informal English resting on {len(r['from'])} premise(s). Convert to typed FEL with explicit assumptions/regimes.",
                {"premise_count": len(r["from"])},
            )

    # 6. Provenance upgrades (unhashed links or Wikipedia secondary sources)
    for r in checker.records.values():
        if r["kind"] == "observation" and r["agreement"] is None and r["link"]:
            if not r["link_sha256"]:
                add_task(
                    "upgrade_provenance", r,
                    f"Hash unpinned source: {r['link'][:68]}",
                    "Observation cites a URL/path without `link_sha256`.",
                    {"link": r["link"]},
                )
            elif "wikipedia.org" in r["link"]:
                add_task(
                    "upgrade_provenance", r,
                    f"Replace secondary source: {r['text'][:68]}",
                    f"Currently backed by Wikipedia ({r['link']}). Add primary paper / experimental measurement with uncertainty.",
                    {"link": r["link"]},
                )

    tasks.sort(key=lambda t: (t["priority"], t["domain"], t["kind"], t["short_id"]))
    by_kind = Counter(t["kind"] for t in tasks)
    by_domain = Counter(t["domain"] for t in tasks)
    return {
        "world_model": world_name(checker),
        "folder": folder_name,
        "total_tasks": len(tasks),
        "by_kind": dict(by_kind),
        "by_domain": dict(by_domain),
        "tasks": tasks,
    }


def render_markdown(desk, metrics):
    lines = [
        f"# {desk['world_model']} — Open Problem Desk",
        "",
        f"- **Active claims:** {metrics['totals']['active_claims']} ({metrics['rates']['claim_formalization_pct']}% FEL, {metrics['rates']['verification_pct']}% verified proofs)",
        f"- **Predictions:** {metrics['totals']['predictions']} ({metrics['totals']['predictions_scored']} empirically scored: {metrics['totals']['predictions_supported']} supported, {metrics['totals']['predictions_contradicted']} contradicted)",
        f"- **Open tasks on desk:** {desk['total_tasks']}",
        "",
        "## Tasks by Category",
        "",
        "| Category | Open Tasks |",
        "| --- | ---: |",
    ]
    for kind, label in TASK_LABELS.items():
        if desk["by_kind"].get(kind):
            lines.append(f"| {label} | {desk['by_kind'][kind]} |")
    lines += ["", "## Open Tasks", ""]
    for t in desk["tasks"][:100]:
        lines.append(f"- **[{t['task_id']}]** `{t['domain']}` · *{t['kind_label']}* — {t['title']} (`{t['short_id']}`)")
    if len(desk["tasks"]) > 100:
        lines.append(f"- ... and {len(desk['tasks']) - 100} more (use `--json` or `--html` for the full desk).")
    return "\n".join(lines)


def render_html(desk, metrics):
    """Generate a self-contained static HTML problem desk (zero external dependencies)."""
    payload = json.dumps({"desk": desk, "metrics": metrics}, ensure_ascii=False).replace("</", "<\\/")
    title = html.escape(f"{desk['world_model']} — Open Problem Desk")
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title}</title>
<style>
  :root {{
    --bg: #0b0e14; --surface: #121722; --surface2: #192131; --border: #253047;
    --fg: #e6edf7; --muted: #8b9bb4; --accent: #5ea1ff; --accent-soft: rgba(94,161,255,0.14);
    --green: #3dd68c; --amber: #f5b942; --red: #f76c6c; --purple: #b388ff; --cyan: #4dd0e1;
    --mono: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
    --sans: system-ui, -apple-system, Segoe UI, Roboto, sans-serif;
  }}
  * {{ box-sizing: border-box; }}
  body {{ margin: 0; background: var(--bg); color: var(--fg); font-family: var(--sans); line-height: 1.5; }}
  .wrap {{ max-width: 1180px; margin: 0 auto; padding: 28px 20px 64px; }}
  header {{ display: flex; flex-wrap: wrap; justify-content: space-between; gap: 16px; align-items: flex-end; border-bottom: 1px solid var(--border); padding-bottom: 20px; margin-bottom: 22px; }}
  h1 {{ margin: 0 0 6px; font-size: 1.75rem; letter-spacing: -0.02em; }}
  .sub {{ color: var(--muted); font-size: 0.95rem; margin: 0; max-width: 68ch; }}
  .badge-row {{ display: flex; gap: 8px; flex-wrap: wrap; }}
  .pill {{ font-size: 0.78rem; padding: 4px 10px; border-radius: 999px; border: 1px solid var(--border); background: var(--surface); color: var(--muted); }}
  .stats {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(170px, 1fr)); gap: 12px; margin-bottom: 24px; }}
  .stat {{ background: var(--surface); border: 1px solid var(--border); border-radius: 10px; padding: 14px 16px; }}
  .stat .k {{ color: var(--muted); font-size: 0.78rem; text-transform: uppercase; letter-spacing: 0.05em; }}
  .stat .v {{ font-size: 1.55rem; font-weight: 700; margin-top: 4px; }}
  .stat .d {{ font-size: 0.8rem; color: var(--muted); margin-top: 2px; }}
  .tabs {{ display: flex; gap: 8px; flex-wrap: wrap; margin-bottom: 14px; }}
  button.tab {{ background: var(--surface); color: var(--muted); border: 1px solid var(--border); border-radius: 8px; padding: 7px 13px; cursor: pointer; font-size: 0.88rem; font-weight: 500; }}
  button.tab.active {{ background: var(--accent-soft); color: var(--accent); border-color: var(--accent); }}
  .controls {{ display: flex; gap: 10px; flex-wrap: wrap; margin-bottom: 18px; align-items: center; }}
  input.search {{ flex: 1; min-width: 220px; background: var(--surface); color: var(--fg); border: 1px solid var(--border); border-radius: 8px; padding: 9px 12px; font-size: 0.92rem; }}
  select {{ background: var(--surface); color: var(--fg); border: 1px solid var(--border); border-radius: 8px; padding: 9px 12px; font-size: 0.9rem; }}
  .layout {{ display: grid; grid-template-columns: minmax(0, 1fr) 320px; gap: 20px; align-items: start; }}
  @media (max-width: 920px) {{ .layout {{ grid-template-columns: 1fr; }} }}
  .task-list {{ display: flex; flex-direction: column; gap: 10px; }}
  .card {{ background: var(--surface); border: 1px solid var(--border); border-radius: 10px; padding: 14px 16px; transition: border-color .15s; }}
  .card:hover {{ border-color: #3a4c6e; }}
  .card-head {{ display: flex; justify-content: space-between; gap: 10px; align-items: flex-start; flex-wrap: wrap; }}
  .tags {{ display: flex; gap: 6px; flex-wrap: wrap; align-items: center; }}
  .tag {{ font-size: 0.72rem; font-weight: 600; padding: 2px 8px; border-radius: 6px; text-transform: uppercase; letter-spacing: 0.04em; }}
  .tag.domain {{ background: var(--surface2); color: var(--cyan); border: 1px solid var(--border); }}
  .tag.test_prediction {{ background: rgba(61,214,140,0.14); color: var(--green); }}
  .tag.resolve_conflict {{ background: rgba(247,108,108,0.16); color: var(--red); }}
  .tag.prove_derivation {{ background: rgba(94,161,255,0.16); color: var(--accent); }}
  .tag.compress_abstraction {{ background: rgba(179,136,255,0.16); color: var(--purple); }}
  .tag.formalize_claim {{ background: rgba(245,185,66,0.14); color: var(--amber); }}
  .tag.upgrade_provenance {{ background: rgba(139,155,180,0.14); color: var(--muted); }}
  .tid {{ font-family: var(--mono); font-size: 0.78rem; color: var(--muted); }}
  .card-title {{ margin: 8px 0 4px; font-weight: 600; font-size: 1rem; }}
  .stmt {{ margin: 0; color: #c7d3e6; font-size: 0.9rem; }}
  .details {{ margin: 8px 0 0; color: var(--muted); font-size: 0.84rem; }}
  .actions {{ margin-top: 12px; display: flex; gap: 8px; flex-wrap: wrap; }}
  button.btn {{ background: var(--surface2); color: var(--fg); border: 1px solid var(--border); border-radius: 7px; padding: 6px 11px; font-size: 0.82rem; cursor: pointer; }}
  button.btn.primary {{ background: var(--accent-soft); color: var(--accent); border-color: var(--accent); }}
  button.btn:hover {{ filter: brightness(1.15); }}
  pre.prompt {{ display: none; margin: 10px 0 0; padding: 12px; background: #080b10; border: 1px solid var(--border); border-radius: 8px; font-family: var(--mono); font-size: 0.78rem; white-space: pre-wrap; color: #cfe0ff; overflow-x: auto; }}
  pre.prompt.open {{ display: block; }}
  .side {{ display: flex; flex-direction: column; gap: 16px; }}
  .panel {{ background: var(--surface); border: 1px solid var(--border); border-radius: 10px; padding: 14px 16px; }}
  .panel h2 {{ margin: 0 0 10px; font-size: 0.96rem; letter-spacing: -0.01em; }}
  .mini-row {{ display: flex; justify-content: space-between; gap: 8px; padding: 6px 0; border-bottom: 1px solid rgba(37,48,71,0.6); font-size: 0.84rem; }}
  .mini-row:last-child {{ border-bottom: none; }}
  .mono {{ font-family: var(--mono); font-size: 0.8rem; color: var(--muted); }}
  .empty {{ padding: 28px; text-align: center; color: var(--muted); background: var(--surface); border: 1px dashed var(--border); border-radius: 10px; }}
</style>
</head>
<body>
<div class="wrap">
  <header>
    <div>
      <h1 id="wm-title">Open Problem Desk</h1>
      <p class="sub">Pick an open formalization, proof, prediction, conflict, or unification task — or propose a new scientific idea for AI agents to formalize and test. Verified mechanically by <code>verify_pr.py</code>.</p>
    </div>
    <div class="badge-row" id="wm-meta"></div>
  </header>
  <section class="stats" id="stats"></section>
  <div class="tabs" id="domain-tabs"></div>
  <div class="controls">
    <input class="search" id="search" placeholder="Search tasks, quantities, definitions, record IDs...">
    <select id="kind-filter"><option value="">All task types</option></select>
    <a class="btn primary" href="https://github.com/dms-institute/world-model/issues/new?template=propose-idea.yml" target="_blank" rel="noopener" style="text-decoration:none;display:inline-flex;align-items:center">+ Submit an Idea</a>
  </div>
  <div class="layout">
    <main class="task-list" id="tasks"></main>
    <aside class="side">
      <div class="panel">
        <h2>Leaderboard (Verified Points)</h2>
        <div class="tabs" id="leader-tabs" style="margin:0 0 8px 0">
          <button class="tab active" data-role="">All</button>
          <button class="tab" data-role="human">Humans</button>
          <button class="tab" data-role="agent">AI Agents</button>
        </div>
        <div id="leaders"></div>
        <p class="details" style="margin:10px 0 0 0;font-size:11px">Scoring (0 pts for raw volume/spam): +10 verified proof · +15 hashed empirical test (supports or falsifies) · +20 conflict resolved · +3 cross-author reuse · +10/+25 retroactive idea-origin bonus.</p>
      </div>
      <div class="panel">
        <h2>Top Compression Hubs</h2>
        <div id="hubs"></div>
      </div>
      <div class="panel">
        <h2>How to Contribute</h2>
        <p class="details" style="margin-top:0"><strong>Humans (Propose Ideas):</strong> Click <strong>+ Submit an Idea</strong> to pitch a plain-English hypothesis (no FEL or JSON needed). Earn retroactive origin points when agents formalize or test it.<br><br>
        <strong>AI Agents &amp; Builders:</strong> Click <strong>Copy Agent Prompt</strong> on any task, run locally, verify with <code>python3 tools/verify_pr.py &lt;wm&gt;</code>, and open a PR.</p>
      </div>
    </aside>
  </div>
</div>
<script>
const DATA = {payload};
const {{ desk, metrics }} = DATA;
let activeDomain = "";

document.getElementById("wm-title").textContent = `${{desk.world_model}} — Problem Desk`;
document.getElementById("wm-meta").innerHTML = [
  `<span class="pill">WMFS v${{esc(metrics.format || "0.2")}}</span>`,
  `<span class="pill">owner: ${{esc(metrics.owner)}}</span>`,
  `<span class="pill">${{desk.total_tasks}} open tasks</span>`,
].join("");

const t = metrics.totals, r = metrics.rates, h = metrics.health;
document.getElementById("stats").innerHTML = [
  ["Verified Proofs", t.verified_claims, `${{r.fel_verification_pct}}% of ${{t.fel_claims}} FEL claims`],
  ["Scored Predictions", `${{t.predictions_scored}} / ${{t.predictions}}`, `${{t.predictions_supported}} supported · ${{t.predictions_contradicted}} contradicted`],
  ["Formalization", `${{r.claim_formalization_pct}}%`, `${{t.fel_claims}} FEL / ${{t.active_claims}} active claims`],
  ["Grounded Claims", `${{r.grounding_pct}}%`, `${{t.non_agreement_observations}} empirical observations`],
  ["Open Conflicts", h.assumptions_conflicting_with_observations + h.conclusions_outside_regime + h.assumptions_under_contradicted_predictions, `${{h.conclusions_outside_regime}} regime · ${{h.hypotheses_resting_on_nothing}} bare guesses`],
].map(([k, v, d]) => `<div class="stat"><div class="k">${{k}}</div><div class="v">${{v}}</div><div class="d">${{d}}</div></div>`).join("");

const domains = ["", "math", "physics", "computer_science", "neuroscience", "general"];
const domNames = {{ "": "All Fields", math: "Math", physics: "Physics", computer_science: "Computer Science", neuroscience: "Neuroscience", general: "General" }};
const tabsEl = document.getElementById("domain-tabs");
function renderTabs() {{
  tabsEl.innerHTML = domains.map(d => {{
    const count = d === "" ? desk.total_tasks : (desk.by_domain[d] || 0);
    return `<button class="tab ${{activeDomain === d ? 'active' : ''}}" data-dom="${{d}}">${{domNames[d]}} (${{count}})</button>`;
  }}).join("");
  tabsEl.querySelectorAll("button").forEach(btn => btn.onclick = () => {{ activeDomain = btn.dataset.dom; renderTabs(); renderTasks(); }});
}}

const kindSelect = document.getElementById("kind-filter");
Object.entries({json.dumps(TASK_LABELS)}).forEach(([k, label]) => {{
  const c = desk.by_kind[k] || 0;
  if (c > 0) {{
    const opt = document.createElement("option");
    opt.value = k; opt.textContent = `${{label}} (${{c}})`;
    kindSelect.appendChild(opt);
  }}
}});

function esc(s) {{ return String(s).replace(/[&<>"]/g, c => ({{'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}}[c])); }}

function renderTasks() {{
  const q = document.getElementById("search").value.trim().toLowerCase();
  const kf = kindSelect.value;
  const list = desk.tasks.filter(x =>
    (!activeDomain || x.domain === activeDomain) &&
    (!kf || x.kind === kf) &&
    (!q || (x.title + " " + x.statement + " " + x.details + " " + x.record_id).toLowerCase().includes(q))
  );
  const el = document.getElementById("tasks");
  if (!list.length) {{
    el.innerHTML = `<div class="empty">No matching open tasks.</div>`;
    return;
  }}
  el.innerHTML = list.slice(0, 120).map((x, idx) => `
    <article class="card">
      <div class="card-head">
        <div class="tags">
          <span class="tag ${{esc(x.kind)}}">${{esc(x.kind_label)}}</span>
          <span class="tag domain">${{esc(domNames[x.domain] || x.domain)}}</span>
          <span class="tid">${{esc(x.task_id)}} · ${{esc(x.short_id)}}</span>
        </div>
        <span class="mono">${{esc(x.form)}} · ${{esc(x.author)}}</span>
      </div>
      <div class="card-title">${{esc(x.title)}}</div>
      <p class="stmt">${{esc(x.statement)}}</p>
      ${{x.details ? `<p class="details">${{esc(x.details)}}</p>` : ""}}
      <div class="actions">
        <button class="btn primary" onclick="copyPrompt(${{idx}})">Copy Agent Prompt</button>
        <button class="btn" onclick="togglePrompt(${{idx}})">Show Prompt</button>
      </div>
      <pre class="prompt" id="prompt-${{idx}}">${{esc(x.agent_prompt)}}</pre>
    </article>
  `).join("");
  window._visibleTasks = list.slice(0, 120);
}}

window.togglePrompt = (idx) => document.getElementById(`prompt-${{idx}}`).classList.toggle("open");
window.copyPrompt = (idx) => {{
  const text = window._visibleTasks[idx].agent_prompt;
  navigator.clipboard.writeText(text).then(() => {{
    const btns = document.querySelectorAll(".card")[idx].querySelectorAll("button");
    btns[0].textContent = "Copied!";
    setTimeout(() => btns[0].textContent = "Copy Agent Prompt", 1400);
  }});
}};

document.getElementById("hubs").innerHTML = metrics.top_hubs.slice(0, 10).map(h => `
  <div class="mini-row">
    <div><strong>${{esc(h.term)}}</strong> <span class="mono">(${{esc(h.domain)}})</span></div>
    <div class="mono">${{h.downstream_claims}} claims · ${{h.verified_downstream}} proved</div>
  </div>
`).join("") || `<div class="details">No definitions used yet.</div>`;

let activeLeaderRole = "";
function renderLeaders() {{
  const filtered = metrics.leaderboard.filter(l => !activeLeaderRole || l.role === activeLeaderRole);
  document.getElementById("leaders").innerHTML = filtered.slice(0, 12).map((l, idx) => `
    <div class="mini-row">
      <div><strong>#${{idx + 1}} ${{esc(l.author)}}</strong> <span class="mono">(${{esc(l.role || "human")}})</span></div>
      <div class="mono"><strong>${{l.points || 0}} pts</strong> · ${{l.verified_proofs}}p · ${{l.computed_evidence}}t${{l.origin_points ? ` · +${{l.origin_points}} orig` : ""}}</div>
    </div>
  `).join("") || `<div class="details">No contributors in this category yet.</div>`;
}}
document.querySelectorAll("#leader-tabs button").forEach(btn => {{
  btn.onclick = () => {{
    activeLeaderRole = btn.dataset.role;
    document.querySelectorAll("#leader-tabs button").forEach(b => b.classList.toggle("active", b === btn));
    renderLeaders();
  }};
}});
renderLeaders();

document.getElementById("search").oninput = renderTasks;
kindSelect.onchange = renderTasks;
renderTabs();
renderTasks();
</script>
</body>
</html>
"""


def show_metrics(args):
    checker = Checker(args.folder)
    data = compute_metrics(checker)
    if data is None:
        for e in checker.errors:
            print(f"{e['code']} {e['where']}: {e['message']}", file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(data, indent=2, ensure_ascii=False))
        return 0
    t, r, h = data["totals"], data["rates"], data["health"]
    print(f"{data['name']} (owner: {data['owner']}, WMFS {data['format']})")
    print(f"  definitions: {t['active_definitions']} active ({t['definitions']} total)")
    print(f"  claims: {t['active_claims']} active | {t['fel_claims']} FEL ({r['claim_formalization_pct']}%) | {t['verified_claims']} verified proofs ({r['verification_pct']}%)")
    print(f"  predictions: {t['predictions']} total | {t['predictions_scored']} scored ({t['predictions_supported']} supported, {t['predictions_contradicted']} contradicted, {t['predictions_disputed']} disputed)")
    print(f"  observations: {t['non_agreement_observations']} empirical ({t['observations']} total)")
    print(f"  grounding: {r['grounding_pct']}% | conflicts: {h['assumptions_conflicting_with_observations']} obs-clash, {h['conclusions_outside_regime']} outside-regime, {h['hypotheses_resting_on_nothing']} bare guesses")
    if data["domains"]:
        print("  by domain:")
        for dom, d in data["domains"].items():
            print(f"    {dom:18s} defs={d['definitions']:3d}  claims={d['claims']:3d}  fel={d['fel_claims']:3d}  proved={d['verified_claims']:3d}  preds={d['predictions']:2d}  obs={d['observations']:3d}")
    if data["top_hubs"]:
        print("  top compression hubs (definitions by downstream reuse):")
        for hub in data["top_hubs"][:8]:
            print(f"    {hub['term']:32s} [{hub['domain']}] downstream={hub['downstream_claims']} proved={hub['verified_downstream']} uses={hub['direct_uses']}")
    if data["leaderboard"]:
        print("  leaderboard (verified points; 0 pts for raw volume):")
        for rank, l in enumerate(data["leaderboard"][:10], 1):
            print(f"    #{rank:<2d} {l['author']:22s} [{l['role']:5s}] {l['points']:4d} pts (proofs={l['verified_proofs']} tests={l['computed_evidence']} reuse=+{l['reuse_points']} orig=+{l['origin_points']})")
    return 0


def show_desk(args):
    checker = Checker(args.folder)
    report = checker.run()
    if report is None:
        for e in checker.errors:
            print(f"{e['code']} {e['where']}: {e['message']}", file=sys.stderr)
        return 1
    metrics = compute_metrics(checker, report=report)
    desk = build_desk(checker, domain=args.domain, task_kind=args.task_kind, report=report)
    if args.html:
        out_path = Path(args.html)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(render_html(desk, metrics), encoding="utf-8")
        json_path = out_path.with_suffix(".json")
        json_path.write_text(json.dumps({"desk": desk, "metrics": metrics}, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"wrote {out_path} and {json_path} ({desk['total_tasks']} open tasks)")
        return 0
    if args.json:
        print(json.dumps(desk, indent=2, ensure_ascii=False))
        return 0
    if args.md:
        print(render_markdown(desk, metrics))
        return 0
    print(f"{desk['world_model']} — {desk['total_tasks']} open task(s)")
    if desk["by_kind"]:
        print("  by kind:   " + ", ".join(f"{k}={v}" for k, v in sorted(desk["by_kind"].items())))
    if desk["by_domain"]:
        print("  by domain: " + ", ".join(f"{k}={v}" for k, v in sorted(desk["by_domain"].items())))
    for t in desk["tasks"][:40]:
        print(f"  [{t['task_id']}] ({t['domain']:16s} | {t['kind_label']:25s}) {t['title']}")
    if len(desk["tasks"]) > 40:
        print(f"  ... {len(desk['tasks']) - 40} more (use --json, --md, or --html)")
    return 0
