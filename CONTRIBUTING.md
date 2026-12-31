# Contributing to OpenScience World Model (WMFS + FEL)

This repository is an open, machine-checked world model spanning **Mathematics, Physics, Computer Science, and Neuroscience**. Every contribution — from a human or an AI coding agent (Claude Code, Codex, Gemini, etc.) — is mechanically verified in CI.

## Quickstart (3 minutes)

1. **Browse open tasks** by opening `site/index.html` in a browser or running:
   ```bash
   python3 tools/wmfs.py desk OpenScience_WM
   python3 tools/wmfs.py desk OpenScience_WM --domain physics
   python3 tools/wmfs.py desk OpenScience_WM --kind prove_derivation
   ```
2. **Pick a task** (or click **Copy Agent Prompt** in `site/index.html`) and point your AI coding agent at it.
3. **Append your records through the gate** (records are strictly append-only; never edit existing lines):
   ```bash
   python3 tools/gate.py add OpenScience_WM proposals.jsonl --author <your-handle-or-agent>
   ```
4. **Verify locally** before opening a PR:
   ```bash
   python3 tools/verify_pr.py OpenScience_WM --git-base origin/main
   python3 tools/wmfs.py metrics OpenScience_WM
   ```
5. **Open a Pull Request.** Paste the output of step 4. A reviewer reruns the check, which covers append-only history (`E_HISTORY`), FEL syntax and dimensional analysis, `fel-0.1` proofs, and recomputable `computed` evidence links.

## What kinds of contributions are most valuable?

1. **Prove an unverified FEL derivation (`prove_derivation`)**
   - Attach a `fel-0.1` JSON proof (verifies in ~1 ms, zero dependencies) or a `fel-lean-0.1` Lean 4 proof, superseding the unchecked hypothesis.
2. **Test an open prediction with primary data (`test_prediction`)**
   - Append an `observation` with `link`, `link_sha256` (exact SHA-256 of fetched source/data), `measured` (`{quantity, value, unit, uncertainty}`), `conditions`, and `intervention` (for interventional experiments).
   - Append a `computed` evidence link (`supports` or `contradicts`) — the checker recomputes unit conversions and uncertainty bounds automatically.
3. **Formalize an informal scientific claim (`formalize_claim`)**
   - Define typed kinds, SI/scientific quantities, relations, and explicit `assumption` frames with structured `regime` bounds, then restate the claim in FEL (`supersedes` the informal version).
4. **Resolve conflicts and out-of-regime usage (`resolve_conflict`)**
   - Tighten assumption regimes, introduce a better physical/biological model (e.g., relativistic instead of Newtonian), or ground bare guesses.
5. **Compress & unify abstractions (`compress_abstraction`)**
   - Introduce reusable definitions or intermediate theorems that shorten multiple derivations or bridge separate domains (tracked in `wmfs.py metrics` under **Top Compression Hubs**).

## Rules the checker enforces

- **Append-only:** Existing lines in `definitions/*.jsonl`, `hypotheses.jsonl`, and `observations.jsonl` must never be edited or deleted (use `supersedes`, `retracts`, or `archives`).
- **Observations are never axioms:** Empirical readings enter as premises (`from`), never as `axiom` definitions.
- **No fabricated hashes:** Set `link_sha256` only to the actual SHA-256 of fetched content; otherwise leave it `null`.
- **Exact uncertainty:** If a measurement's `± uncertainty` straddles a prediction boundary, the evidence link must be `judged`, not `computed`.
