# World Model

This repository contains the FEL and WMFS reference implementation.
Install the `fel` and `wmfs` command-line tools from the checkout:

New contributors: see [START_HERE.md](START_HERE.md).

```bash
python3 -m pip install -e .
fel --help
wmfs --help
wmfs check WMFS_WM
```

The [WMFS specification](WMFS.md), [Lean proof backend](lean/), and
[runnable examples](examples/) are included. For Mathlib-backed theorem
checks from a wheel install, set `FEL_LEAN_PROJECT` to the checkout’s
`lean/` directory after building the Lean project.

WMFS (World Model Format Specification) and FEL (Formal English Language): a format for world models made of observations, hypotheses and definitions, plus a checker that verifies them. Part of the [Dynamical Motif Systems Institute](https://dmsinstitute.org).

- **WMFS**, the format: `WMFS_WM/` is the specification written as a world model; `WMFS.md` is its generated readable view. Draft v0.2 includes documented defaults for open decisions.
- **`OpenScience_WM/`**: the model behind [DMS Institute Community Science](https://dmsinstitute.org/science/), with a [generated Problem Desk](site/index.html). Generate the desk with `wmfs desk OpenScience_WM --html site/index.html`.
- **`GWM/`**: the General World Model (Mathlib-linked math words and WordNet noun kinds).
- **`examples/battery/`**: a small worked example.
- **`examples/vault/`, `examples/escrow/`, `examples/ledger/`, `examples/leetcode/`**: verifiable-software FEL specifications (`Spec.lean`, `Impl.lean`, `LAWS.bend`) for a solvent vault, a financial escrow policy, a double-entry atomic ledger, and five LeetCode problems (LC 70, LC 704, LC 278, LC 1, LC 88).
- **`Frankel_WM/`, `RH_WM/`**: study models of a textbook and of a published proof.
- **`tools/wmfs.py`**: reference checker, standard library only.
- **`tools/fel.py`**: FEL v0.1 verifier and proof checker. `wmfs.py` runs it on every record marked `fel`.
- **`tools/fel_code.py`**: deterministic compiler from FEL specifications to interchangeable verifiable-software backends (`lean` and `bend`).

```
python3 tools/wmfs.py check OpenScience_WM
python3 tools/wmfs.py assumptions examples/battery [ID]
python3 tools/wmfs.py changes OpenScience_WM --previous EARLIER_COPY   # or --since 2026-11-11T00:00:00Z
python3 tools/wmfs.py code examples/vault --backend both --out-dir /tmp/vault_out --scaffold
python3 tools/wmfs.py code examples/leetcode/lc704_binary_search --backend lean --spec-file examples/leetcode/lc704_binary_search/Spec.lean --verify examples/leetcode/lc704_binary_search/Impl.lean
cd tools && python3 -m unittest test_fel test_wmfs test_spec test_felmath test_fel_english test_desk_and_science test_fel_code
```

`assumptions` shows what each hypothesis rests on: the assumption definitions reached through `from`, at any depth, and any link in that chain without a verified FEL proof. A verified link counts only the premises its proof cites. A conclusion is "valid given its assumptions" when every link is verified. Each FEL assumption is also checked against active FEL observations and other assumptions (negations and non-overlapping exact bounds), and blamed by any contradicted prediction that rests on it. These are reported, never errors.

`changes` is the review view of a task: what it added since an earlier copy or time. It lists changed meanings first, since redefining a word like "safe" or "acceptable" changes a value. Each new claim shows its why (the definitions it reasons from), its assumptions and whether it is verified. A closing list flags what needs a person: a changed meaning that earlier conclusions used, new conflicts, unverified links, and claims on meanings since replaced.

## Nothing unchanged is checked twice (added 2026-11-14)

The checker keeps what it has already verified in `~/.cache/wmfs/` (or `$XDG_CACHE_HOME/wmfs/`), keyed by content: each line's bytes (format, fields, id hash), each FEL statement's id together with a digest of the definitions in force when it was written (parse, uses), each proof's record id with that digest, each built vocabulary, and, for a whole folder, the hash of every file. Every key also includes a hash of the checker's own code, so changing the checker re-checks everything. A changed record, a new record, or a new meaning for a word it uses gets a new key and is checked; nothing else is. The cache is kept out of the world model on purpose, since a shared folder must not be able to claim its own records passed. `WMFS_CACHE=off` disables it. The gate checks a batch by laying it over the folder in memory instead of copying the folder.

On the 69k-word GWM: first check about 11 s, an unchanged folder about 0.8 s, adding one claim through the gate about 7 s, and the next check about 6 s. Most of what remains is reading and indexing the 138k records, not checking them.

## Exact math without Lean (added 2026-11-14)

FEL's own checker (`fel-0.1`, `tools/fel.py`) now computes the math words linked to Mathlib: square root, exponential, natural logarithm, sine, cosine, tangent, absolute value and pi (`tools/felmath.py`). It uses exact fractions and series with a proven remainder, rounded outward to 40 digits, so a value is exact only when it really is rational ("The square root of 9 is 3.") and an inequality holds only when the bounds prove it ("The number pi is between 3.14159 and 3.1416."). The `compute` proof step uses it. Each such check takes about 1 ms, and the gate accepts these eight links without Lean. The GWM's math claims and the battery example's claims now have `fel-0.1` proofs, superseding their Lean versions, so everything in this repository checks without Lean. Lean stays available for proofs the built-in rules cannot do.

## FELKernel: checking with only the relevant definitions (added 2026-12-17)

[`lean/FELKernel/`](lean/FELKernel/) extracts the constants a world's proofs actually use (about 1,800 of Mathlib's 360,000 for the GWM) into a small file, and checks it with Lean's kernel alone: no Mathlib, no tactics. The GWM's two Mathlib proofs check in about 0.13–0.4 s from a 1.7 MB file using 87 MB of RAM. By comparison, `lean` with `import FEL` takes about 1.3 s and 2.6 GB, and needs 5.9 GB of Mathlib on disk. Building a small kernel of our own comes next.

## Lean 4 back end (added 2026-11-12)

People read and write FEL; Lean 4 with Mathlib checks proofs underneath. `tools/fel_lean.py` compiles the records needed by proofs, conflicts, axioms and Mathlib links to one Lean file, following their `uses` and `from` dependencies. The vocabulary stays in JSONL; unrelated kinds are not compiled. Pass `wmfs.py lean FOLDER --all` only when you explicitly want every FEL record compiled:

| FEL record | Lean |
|---|---|
| "A motor is a kind of actuator." | `structure Motor_… extends Actuator_…` |
| A named thing, a primitive word, a quantity of a thing | `opaque` constant (a definition, not an axiom) |
| "… means …" | `@[fel_def] def` |
| A word with `"lean": "Real.sqrt"` | `abbrev` of that Mathlib constant |
| Assumption, observation, claim | `@[fel_def] def … : Prop` |
| Claim checked by `fel-lean-0.1` | `theorem` taking the assumptions, observations and claims in `from` as hypotheses |
| Definition with subkind `axiom` | `axiom` (the only way to get one) |

So the Lean environment is always consistent: trusting a reading or a frame is a hypothesis of the theorem that uses it, never an axiom. A proof is a tactic script in `proofs/<sha256>.lean` (`fel_auto` unfolds meanings and tries arithmetic and logic). The checker rejects scripts that could switch off the kernel (`sorry`, `set_option`, `native_decide`, …) and proofs whose `#print axioms` includes an axiom not listed in `from`. Lean reports which hypotheses each proof used, and `assumptions`/`changes` count only those.

```
python3 tools/wmfs.py lean examples/battery --out /tmp/World.lean   # compile needed records, check proofs, prove conflicts in Lean
python3 tools/wmfs.py lean examples/battery --goal ID               # the theorem a proof of hypothesis ID must prove
```

The Lake project is `lean/` (Lean v4.33.0-rc1, Mathlib v4.33.0-rc1, library `FEL`: `FEL.Core` for the encoding, `fel_auto` and `#fel_report`, and `FEL.Math` for the Mathlib parts that `lean` links may name). **Lean is on whenever Mathlib is installed** (`FEL_LEAN=off` switches it off; claims with Lean proofs are then reported as "not checked by Lean" and counted as unverified links, and the gate refuses new Mathlib links or axioms). The first check starts `lean/FELServer.lean`, one background process that loads Mathlib once (about a second from an SSD) and checks each world on a socket, exiting after an hour idle (`FEL_LEAN_IDLE`). Once Lean accepts a world, `fel-extract` writes its proof file (`lean/FELKernel`) to `~/.cache/fel-lean/felk` (`FEL_FELK_CACHE`) in the background; the same world is later re-checked from that file by Lean's kernel alone (`fel-check`, about 0.1–0.4 s, no Mathlib, no server). `FEL_FELK=off` skips the proof files. Loading Mathlib reads about 4,400 files (1.1 GB), so keep it on an SSD. `FEL_LEAN_SERVER=off` runs Lean once per check instead. Set it up with `cd lean && MATHLIB_CACHE_DIR=… lake exe cache get`, or point `FEL_LEAN_PROJECT` at another copy. Build the FEL library once with `cd lean && lake build FEL`. Checking uses the installed compiled library and never runs a build; missing or newer FEL sources produce a rebuild instruction. After changing Lean dependencies or project configuration, rebuild explicitly as well. Verification checks installed dependency revisions against the manifest and supplies their local paths to Lake, avoiding a full Git working-tree scan on every check.

## The gate and the GWM (added 2026-11-12)

`tools/gate.py` adopts definitions automatically. It completes short proposals into records (owner, author, time, `uses`, id), checks the whole batch on a scratch copy with the full checker, and, if the batch adds axioms or Mathlib links, runs Lean: a link must name a real constant of the right type, and Lean must fail to prove False from all the axioms. A batch that passes is written along with agreement observations, so no person approves it. Within a batch, `from` may name another proposal as `#N`.

```
python3 tools/gate.py add FOLDER proposals.jsonl --author NAME
python3 tools/gate.py propose FOLDER --source "text to state in FEL"   # LLM writes FEL, gets the checker's errors back, retries
python3 tools/import_wordnet.py kinds.jsonl --root entity --depth 5 --glosses glosses.jsonl
```

`propose` needs `pip install anthropic` and credentials (`ANTHROPIC_API_KEY` or `ant auth login`). It uses `claude-opus-5-5`. `GWM/` is the General World Model: Mathlib-linked math words (square root, exponential, logarithm, sine, cosine, tangent, absolute value, pi), 99,045 WordNet 3.0 entries (noun kinds plus verb and adjective frames; see `GWM/WORDNET_LICENSE` for WordNet's licence), and two claims proved with Mathlib ("The exponential of 0 is 1.", "The square root of 9 is 3."). WordNet definitions are an import (`definitions/imported/wordnet-3.0/`, listed in `wmfs.json` with its digest) adopted by one import agreement; the math words are in `definitions/gate.jsonl`. Definitions are checked in Python. Only the dependency closure of a proof is sent to Lean; vocabulary size does not require compiling every kind as a Lean structure. `--existing GWM` extends the imported vocabulary while reserving names already in use. Tests: `cd tools && python3 -m unittest test_fel test_wmfs test_fel_lean test_import_wordnet`. Install the commands with `pip install .`, which gives `fel`, `wmfs`, `fel-gate` and `fel-import-wordnet`.

## Status of records (added 2026-11-10)

Records are never edited. A hypothesis can change the status of earlier records through optional fields: `supersedes` (one hypothesis it replaces), `retracts` (hypotheses or definitions rejected) and `archives` (set aside without rejecting). Every record can carry `origin`: `owner`, `author` or `author-approved-by-owner`, saying whose idea it is; `author` only says who wrote the record.

To see what is currently live:

```
python3 tools/wmfs_view.py OpenScience_WM > CURRENT_VIEW.md
```

To get wording references before entering a statement, run `python3 tools/gate.py examples FOLDER --source "voltage"`. References include record ids and are never written into the WM. The LLM proposal loop receives these references both initially and after rejection.

Input errors from `fel check`, the WMFS checker, and `fel-gate add` now include example/reference wording. Structured FEL errors include an `examples` list with labels and source ids where available. These references do not supply evidence or adopt statements.

Install with `pip install .` (or `pip install '.[gate]'` for LLM proposals). The distribution includes the exact-math module and the `wmfs-spec` renderer command. Run all local tests with `python3 -m unittest discover -s tools`; optional Lean tests skip when Lean is disabled. The CLI installation was also checked in an isolated environment outside the source directory.

## Verifiable software back ends (`wmfs code`)

`tools/fel_code.py` compiles a checked FEL world model deterministically (no LLM in the spec-translation step) into interchangeable formal-specification targets sharing the same canonical `FEL-SPEC-SHA256` digest:

- **`lean` (`Spec.lean`):** standalone Lean 4 (`structure Impl`, predicates, `structure Laws`) with zero Mathlib dependency. Verification runs `lean` directly (<0.8s per example), rejects `sorry`/tampered specs (`E_SPEC_MISMATCH`, `E_FORBIDDEN_TOKEN`), and checks `#print axioms` stays within standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).
- **`bend` (`LAWS.bend`):** Bend 2.0.40 `law` blocks and `Type`/`Bool` predicates (using `Base`, `Nat`, `Bool`, dependent `@+x: T -> ...` / `&+x: T -> ...` quantifiers, and `|` disjunctions), with the same spec-hash pinning, forbidden-token checks (`?TODO`, `@unsafe`, `sorry`), and live `bend --check-only` / `--verdict` verification (`examples/vault/PROOF.bend` and `examples/leetcode/lc70_climbing_stairs/PROOF.bend` verify live in `0.17s` each).

Included verified examples:
- `examples/vault/` — solvent vault (`preserves_solvency`, `deposit_adds`, `withdraw_bounded`)
- `examples/escrow/` — financial escrow compliance policy (`dispute_blocks_release`, `expired_blocks_release`, `no_double_release`, `never_exceeds_deposit`, `valid_release_pays`)
- `examples/ledger/` — double-entry atomic ledger over a finite map (`conservation_of_supply`, `preserves_solvency`, `frame_other_accounts`, `self_transfer_noop`, `valid_transfer_debits_and_credits`, `frozen_sender_blocked`, `overdraft_blocked`)
- `examples/leetcode/lc70_climbing_stairs/` — $O(N)$ iterative DP
- `examples/leetcode/lc704_binary_search/` — $O(\log N)$ binary search (soundness + completeness over `sorted`)
- `examples/leetcode/lc278_first_bad_version/` — $O(\log N)$ lower-bound search (`first_bad_fails` + `first_bad_minimal`)
- `examples/leetcode/lc1_two_sum/` — existential pair-finding (`has_pair` → `two_sum_sound`)
- `examples/leetcode/lc88_merge_sorted/` — $O(|A|+|B|)$ sorted merge (`merge_length`, `merge_sorted`, `merge_preserves_left`, `merge_preserves_right`, `merge_no_hallucination`)

These examples serve as regression benchmarks for deterministic English → prover compilation and tamper/bug rejection (`test_fel_code.py`). Separately, in structured-planning pilots on TREK (`n = 51`), FEL output reached 28/51 (55%) perfect plans vs 18/51 (35%) for prose (`p = 0.002`) and 14/51 (27%) for native format (FEL vs plain JSON event-list control still in progress).
