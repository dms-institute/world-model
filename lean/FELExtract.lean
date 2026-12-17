import FELKernel.Closure
/-!
`lake exe fel-extract World.lean OUT` elaborates a world (or any Lean file that starts with
`import FEL` or Mathlib imports) once, then writes only what its declarations depend on:

  OUT.full.felk     every constant needed, proofs included (re-checks everything)
  OUT.trusted.felk  library theorems kept as statements (checks the world's own proofs)
  OUT.json          roots, sizes, the trusted theorems and the timings

`lake exe fel-check OUT.trusted.felk` then checks it with no Mathlib and no tactics.
-/
open Lean Elab FEL.Kernel

def importsOf (source : String) : Array Import :=
  (source.splitOn "\n").foldl (init := #[]) fun acc line =>
    let l := line.trimAscii.toString
    if l.startsWith "import " then
      (l.drop 7).toString.splitOn " " |>.filter (· ≠ "") |>.foldl (fun a m => a.push { module := m.toName }) acc
    else acc

def withoutImports (source : String) : String :=
  "\n".intercalate (source.splitOn "\n" |>.map fun line => if line.trimAscii.toString.startsWith "import " then "" else line)

def ms (a b : Nat) : Float := (b - a).toFloat / 1e6

unsafe def main (args : List String) : IO UInt32 := do
  let [file, out] := args | IO.eprintln "usage: fel-extract FILE.lean OUT"; return 2
  let source ← IO.FS.readFile file
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let t0 ← IO.monoNanosNow
  let base ← importModules (importsOf source) {} (loadExts := true) (leakEnv := true)
  let t1 ← IO.monoNanosNow
  let opts := Elab.async.set {} false
  let (env, msgs) ← Elab.process (withoutImports source) base opts (fileName := file)
  let t2 ← IO.monoNanosNow
  let mut failed := false
  for m in msgs.toList do
    if m.severity == .error then failed := true
    IO.eprintln (← m.toString)
  if failed then return 1
  let roots := env.constants.foldStage2 (fun acc n _ => if base.contains n then acc else acc.push n) #[]
  let total := env.constants.fold (fun n _ _ => n + 1) 0
  let mut report : Array (String × Json) := #[
    ("file", toJson file), ("roots", toJson (roots.map (·.toString))),
    ("environment_constants", toJson total),
    ("import_ms", toJson (ms t0 t1)), ("elaborate_ms", toJson (ms t1 t2))]
  for (mode, trust) in [("full", false), ("trusted", true)] do
    let r := closure env roots trust
    unless r.missing.isEmpty do
      IO.eprintln s!"missing constants: {r.missing}"
      return 1
    let path : System.FilePath := s!"{out}.{mode}.felk"
    save path r.constants r.trusted
    let bytes := (← path.metadata).byteSize
    report := report.push (mode, Json.mkObj [
      ("constants", toJson r.constants.size), ("bytes", toJson bytes),
      ("trusted_theorems", toJson (r.trusted.map (·.toString)))])
    IO.println s!"{mode}: {r.constants.size} of {total} constants, {bytes} bytes, {r.trusted.size} trusted theorems"
  IO.FS.writeFile s!"{out}.json" (Json.mkObj report.toList).pretty
  IO.println s!"import {ms t0 t1} ms, elaborate {ms t1 t2} ms"
  return 0
