# Start here: World Model (WMFS + FEL)

This is the reference implementation of WMFS (World Model Format Specification) and FEL (Formal English Language): a format for world models made of observations, hypotheses and definitions, and a checker that verifies them. It ships the `fel` and `wmfs` CLIs, a Lean 4 proof backend, the General World Model (`GWM/`) and `OpenScience_WM/`, the model behind [DMSI Open Research](https://dmsinstitute.org/research/).

## Setup

```bash
python3 -m pip install -e .        # or: uv sync
fel --help
wmfs --help
wmfs check WMFS_WM
python3 tools/wmfs.py check OpenScience_WM
python3 tools/wmfs.py desk OpenScience_WM          # list open problems
```

For Mathlib-backed proofs, build the Lean project in `lean/` and set `FEL_LEAN_PROJECT` to it.

## Read in

1. [README.md](README.md), then [WMFS.md](WMFS.md) (the spec; generated from `WMFS_WM/`).
2. [FEL2_SPEC.md](FEL2_SPEC.md) for FEL 2.0, then `examples/battery/` as a small worked model.
3. [CONTRIBUTING.md](CONTRIBUTING.md) for the gate, append-only rules and checks.

Settled: records are append-only and machine-checked; the checker (`tools/wmfs.py`) is standard library only. Open: WMFS is draft v0.2, with documented defaults for undecided points, and FEL 2.0 is at Milestone 1. Propose spec changes as a pull request that edits `WMFS_WM/` and regenerates `WMFS.md`.

## Good first tasks

1. Prove an unverified FEL derivation from the Problem Desk (`wmfs.py desk OpenScience_WM --kind prove_derivation`).
2. Test an open prediction with primary data: add an observation with a `link_sha256` and a `computed` evidence link.
3. Formalize an informal claim in `OpenScience_WM` as FEL with explicit assumptions.
4. Add a new verifiable-software example under `examples/leetcode/` with `Spec.lean` and check it with `wmfs.py code`.

## How to contribute

1. Create a branch from `main`. Keep each change small.
2. Add records through `python3 tools/gate.py add ...`; never edit existing lines.
3. Run `python3 tools/verify_pr.py OpenScience_WM --git-base origin/main` before pushing.
4. Open a pull request against `main` on [GitHub](https://github.com/dms-institute/world-model).

## Who to ask

David (DMSI). Ask in your pull request, or email contact@dmsinstitute.org. Propose ideas and tasks in [Open Research](https://github.com/dms-institute/open-research).
