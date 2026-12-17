import Lean
/-!
# FEL kernel: only the relevant definitions

Lean loads whole files: `import Mathlib.Analysis.SpecialFunctions.Sqrt` brings in thousands of modules
and hundreds of thousands of constants, even when a proof uses a few of them. This module computes the
constants a set of roots really depends on, so a proof can be stored and checked with only those.

Two closures:

* `full`: follow the type and value of every constant. Checking the result re-checks every proof
  it rests on, down to Lean's axioms.
* `trusted`: follow types everywhere, values of definitions, but only the *statement* of theorems
  that are not roots. A theorem's proof never changes what anything means (proof irrelevance), so
  this is enough to check the roots, as long as the listed library theorems were checked once
  before. Those theorems are written out as axioms and listed by name, so nothing is hidden.
-/
open Lean

namespace FEL.Kernel

/-- What the kernel needs before it can check `c` (in `trusted` mode, a non-root theorem needs only its type). -/
def needs (c : ConstantInfo) (statementOnly : Bool) : NameSet :=
  match c with
  | .thmInfo t => if statementOnly then t.type.getUsedConstantsAsSet else c.getUsedConstantsAsSet
  | _ => c.getUsedConstantsAsSet

structure Result where
  constants : Array ConstantInfo
  /-- Library theorems kept as statements only (`trusted` mode). -/
  trusted : Array Name
  missing : Array Name

/-- Dependency closure of `roots` in `env`. -/
def closure (env : Environment) (roots : Array Name) (trustLibrary : Bool) : Result := Id.run do
  let rootSet : NameSet := roots.foldl (·.insert ·) {}
  let mut seen : NameSet := {}
  let mut stack := roots.toList
  let mut out : Array ConstantInfo := #[]
  let mut trusted : Array Name := #[]
  let mut missing : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      match env.find? n with
      | none => missing := missing.push n
      | some c =>
        let statementOnly := trustLibrary && !rootSet.contains n && c matches .thmInfo _
        if statementOnly then
          out := out.push (.axiomInfo { name := c.name, levelParams := c.levelParams, type := c.type, isUnsafe := false })
          trusted := trusted.push n
        else
          out := out.push c
        for d in needs c statementOnly do
          unless seen.contains d do stack := d :: stack
  return { constants := out, trusted, missing }

/-- Save constants as a module file with no imports: loading it loads exactly these.
The names of library theorems kept as statements go in `extraConstNames`, so the file itself says
which axioms are trusted library results. -/
def save (path : System.FilePath) (cs : Array ConstantInfo) (trusted : Array Name) : IO Unit :=
  saveModuleData path `FELKernelSlim
    { isModule := false, imports := #[], constNames := cs.map (·.name), constants := cs,
      extraConstNames := trusted, entries := #[] }

end FEL.Kernel
