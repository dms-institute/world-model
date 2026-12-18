# FELKernel: check proofs with only what they use

Lean loads whole files. `import FEL` brings in about 360,000 constants from Mathlib (5.9 GB of
`.olean` files) to check proofs that use a tiny fraction of them, and re-runs every tactic on each check.
FELKernel separates the two jobs:

1. **Find the proof once** with full Lean and Mathlib (`fel-extract`). It records every constant the
   world's declarations depend on, and nothing else.
2. **Check it anywhere** from that small file (`fel-check`). It uses an empty environment and Lean's kernel only:
   no Mathlib, no tactics, no elaborator.

```
cd lean && lake build fel-extract fel-check
python3 ../tools/wmfs.py lean ../GWM --out /tmp/GWM.lean        # compile a world to Lean (needs Lean on)
lake exe fel-extract /tmp/GWM.lean /tmp/GWM                     # writes GWM.full.felk, GWM.trusted.felk, GWM.json
.lake/build/bin/fel-check /tmp/GWM.trusted.felk proof_98dcee03 proof_f2219237
```

Two files per world:

- **`full`**: every constant, proofs included, down to Lean's three axioms (`propext`, `Quot.sound`,
  `Classical.choice`). Checking it re-checks every Mathlib proof the world rests on.
- **`trusted`**: definitions in full, but Mathlib theorems as statements only. A theorem's proof never
  changes what anything means, so this is enough to check the world's own proofs, as long as those
  library theorems were checked once when Mathlib was built. The file lists them by name, and the checker
  accepts no other axioms.

`fel-check` fails if a named proof rests on an axiom that isn't Lean's own or a declared library
theorem. For example, a `sorry` is reported as `NOT proved bad: rests on undeclared axioms [sorryAx]`.

## Results (2026-12-17, i7-1255U laptop, Lean v4.33.0-rc1, Mathlib v4.33.0-rc1)

| World | Constants used (of ~360,800) | File | Check time | Peak RAM |
|---|---|---|---|---|
| GWM (exp 0 = 1, √9 = 3), today: `lean World.lean` (no `lake env`) | all loaded | 5.9 GB of Mathlib | ~1.3 s | ~2.6 GB (≈1.5 GB of it is Lean itself) |
| GWM, `trusted` | 1,796 (553 library theorems as statements) | 1.7 MB | ~0.13–0.4 s | 87 MB |
| GWM, `full` (re-checks all of Mathlib it uses) | 16,315 | 47 MB | 5.5–13 s | |
| battery example (2 proofs + 1 conflict), `trusted` | 1,588 | 1.5 MB | ~0.12–0.35 s | |
| battery example, `full` | 7,510 | 20 MB | 2.5–5 s | |

`lake env lean` adds about 0.7 s more. Times vary by 2–3× because the laptop was running other work. Loading the file takes under 15 ms
in every case: the time is the kernel checking. These figures are from an SSD. From the USB hard drive,
`import FEL` took over 20 minutes, while the `trusted` files are under 2 MB each.

## In FEL

`tools/fel_lean.py` uses this automatically when `lake build fel-extract fel-check` has been run: after
Lean accepts a world, its `trusted` file goes to `~/.cache/fel-lean/felk/<sha256 of the Lean source>`;
a later check of the same source runs `fel-check` on every theorem instead of Lean with Mathlib, and falls
back to Lean if the file is missing or the kernel rejects it. `FEL_FELK=off` turns this off.

## Next

- **A small kernel of our own.** `.felk` files are Lean's own `.olean` format and tied to one Lean version.
  Next is a stable export format and an independent checker in a few thousand lines (Rust or C++) that
  reads it, so the trusted code is small and readable and doesn't depend on Lean being installed.
  The `full` files are the test: the new kernel must accept exactly what Lean's kernel accepts.
- **Share the library part.** Most of a `trusted` file is the same few hundred real-number definitions.
  Checking them once and caching by hash would make each new world check only its own constants.
