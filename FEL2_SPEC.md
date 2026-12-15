# FEL 2.0 Specification — Controlled Natural English Compiled to Lean 4

**Status:** Milestone 1 Implemented & Kernel-Verified (2026-12-15)  
**Umbrella:** Dynamical Motif Systems Institute (`dmsinstitute.org`, `git.dmsinstitute.org/DMSI/world-model`)

## 1. Design Principle

FEL 2.0 is a **deterministic, canonical Controlled-English frontend** whose single trusted deductive kernel is **Lean 4** (zero `sorry`, zero custom `axiom`s), paired with **WMFS hashed computations** for empirical science and engineering claims.

**Core guarantees:**
1. **Deterministic canonical pipeline:**
   $$\text{FEL 2.0 AST} \;\longrightarrow\; \text{Canonical FEL 2.0} \;\longrightarrow\; \text{Exact Lean 4 source} \;\longrightarrow\; \text{Lean 4 kernel + } \texttt{\#print axioms}$$
2. **Zero hidden axioms:** Deductive theorems must depend only on standard Lean axioms (`{propext, Classical.choice, Quot.sound}` — or zero axioms for constructive proofs). Empirical/computational premises are passed as explicit `Empirical` hypotheses carrying their WMFS SHA-256 hash, never as silent `axiom`s.
3. **FEL-mapped diagnostics:** Every emitted Lean line records its originating FEL 2.0 line number so Lean compiler errors are reported directly against the user's FEL sentence.

---

## 2. Grammar (Milestone 1)

### 2.1 Module & Declarations
- `Namespace <Ident>.` — opens a Lean namespace.
- **Typeclass (`class`):**
  ```fel2
  Class <Name> over (<params>):
    field <name> : <Type>.
    law <name> : <Prop>.
  End.
  ```
- **Structure (`structure`):**
  ```fel2
  Structure <Name> over (<params>):
    field <name> : <Type>.
    law <name> : <Prop>.
  End.
  ```
- **Recursive Definition (`def`):**
  ```fel2
  Define <name> (<params>) by recursion on <var> : <ReturnType>:
    case 0 => <expr>.
    case <k> + 1 => <expr>.
  End.
  ```
- **Direct Definition (`def`):**
  ```fel2
  Define <name> (<params>) : <ReturnType> := <expr>.
  ```

### 2.2 Theorems & Structured Controlled-English Proofs
```fel2
Theorem <Name> (<params>) : <Prop>.
Proof:
  Assume <h1 h2 ...>.
  Have <h> : <Prop> by <tactic-sentence>.
  By induction on <var>:
    Base case:
      ...
    Inductive step <k> with <ih>:
      ...
  Split conjunction:
    Left:
      ...
    Right:
      ...
  Unfold <def1, def2>.
  Rewrite using <lem1, lem2>.
  Simplify using <lem1, lem2>.
  By arithmetic.
  By reflexivity.
  By exact <expr>.
End.
```

### 2.3 Empirical Evidence Bridge (Science & Engineering)
```fel2
Empirical <Name> [sha256:<hex>] : <Prop>.
```
Compiles to a named proposition alias (not a global `axiom`) so downstream theorems explicitly list `(<h> : <Name>)` in their assumptions.

---

## 3. CLI (`tools/fel2.py`)

```bash
# Print deterministic canonical FEL 2.0
python3 tools/fel2.py canonical examples/fel2_milestone1/dmsi_goals.fel2

# Compile deterministically to Lean 4
python3 tools/fel2.py compile examples/fel2_milestone1/dmsi_goals.fel2 -o /tmp/out.lean

# Compile + verify with Lean 4 kernel + check axioms + map errors to FEL lines
python3 tools/fel2.py verify examples/fel2_milestone1/dmsi_goals.fel2
```
