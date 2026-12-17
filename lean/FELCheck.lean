import Lean
/-!
`lake exe fel-check FILE.felk [NAME ...]` loads a file written by `fel-extract` into an empty
environment and sends every declaration to Lean's kernel. No Mathlib, no tactics, no elaborator:
only the constants in the file and the kernel. Lists every axiom it accepted (Lean's own axioms,
plus any library theorems a `trusted` file keeps as statements) and checks that each NAME is present.
-/
open Lean

/-- Axioms that `root` rests on, following the constants stored in the file. -/
partial def axiomsOf (map : Std.HashMap Name ConstantInfo) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  let mut stack := [root]
  while true do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      if let some c := map[n]? then
        if c matches .axiomInfo _ then found := found.insert n
        for d in c.getUsedConstantsAsSet do stack := d :: stack
  return found

def ms (a b : Nat) : Float := (b - a).toFloat / 1e6

unsafe def main (args : List String) : IO UInt32 := do
  let file :: names := args | IO.eprintln "usage: fel-check FILE.felk [NAME ...]"; return 2
  let t0 ← IO.monoNanosNow
  let (data, region) ← readModuleData file
  let t1 ← IO.monoNanosNow
  let mut map : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do map := map.insert c.name c
  let _ ← (← mkEmptyEnvironment).replay map
  let t2 ← IO.monoNanosNow
  let axioms := data.constants.filterMap fun c => if c matches .axiomInfo _ then some c.name else none
  IO.println s!"checked {data.constants.size} constants: load {ms t0 t1} ms, kernel {ms t1 t2} ms"
  IO.println s!"axioms ({axioms.size}): {if axioms.size ≤ 12 then toString axioms.toList else toString (axioms.toList.take 12) ++ " ..."}"
  -- Every axiom must be one of Lean's three, or a library theorem the extractor declared as trusted.
  let mut ok := true
  let mut allowed : NameSet := [`propext, `Quot.sound, `Classical.choice].foldl (·.insert ·) {}
  -- A `trusted` file names the library theorems it keeps as statements; anything else is undeclared.
  allowed := data.extraConstNames.foldl (·.insert ·) allowed |>.erase `sorryAx
  unless data.extraConstNames.isEmpty do
    IO.println s!"trusted library theorems (checked when the library was built): {data.extraConstNames.size}"
  for a in axioms do
    unless allowed.contains a do IO.eprintln s!"undeclared axiom {a}"; ok := false
  for n in names do
    match map[n.toName]? with
    | some (.thmInfo _) =>
      let bad := (axiomsOf map n.toName).toList.filter (!allowed.contains ·)
      if bad.isEmpty then IO.println s!"proved {n}"
      else IO.eprintln s!"NOT proved {n}: rests on undeclared axioms {bad}"; ok := false
    | some c => if c matches .axiomInfo _ then IO.eprintln s!"{n} is only assumed"; ok := false
                else IO.println s!"checked {n}"
    | none => IO.eprintln s!"missing {n}"; ok := false
  region.free
  return if ok then 0 else 1
