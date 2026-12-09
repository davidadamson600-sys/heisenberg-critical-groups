import Lean.Replay

/-!
Read a batch of project object files as data. Only their direct imports
and the transitive dependencies of those imports form the base environment.
Pass every new logical declaration in the batch through Lean's kernel.
The driver groups independent modules and checks the whole import closure.
-/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args.isEmpty then throw <| IO.userError "Expected at least one module"
  let mut imports : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for arg in args do
    let mod := arg.toName
    let (data, _) ← readModuleData (← findOLean mod)
    for i in data.imports do
      if !i.runtimeOnly then imports := imports.push i
    for c in data.constants do
      if c.isUnsafe || c.isPartial then continue
      if let .axiomInfo _ := c then
        throw <| IO.userError s!"Project axiom {c.name}"
      if let some old := decls[c.name]? then
        unless old.type == c.type && old.levelParams == c.levelParams do
          throw <| IO.userError s!"Incompatible declarations of {c.name}"
      decls := decls.insert c.name c
  let base ← importModules imports {}
  for arg in args do
    if (base.getModuleIdx? arg.toName).isSome then
      throw <| IO.userError s!"Batch imports its own target {arg}"
  let mut work := decls
  for (n, c) in decls do
    if let some old := base.find? n then
      unless old.type == c.type && old.levelParams == c.levelParams do
        throw <| IO.userError s!"Conflicting imported constant {n}"
      work := work.erase n
  if args.contains "Heisenberg.Main" then
    for n in [`Heisenberg.classification, `Heisenberg.uniform_classification,
        `Heisenberg.classificationEquiv, `Heisenberg.isomorphic_iff_exceptional,
        `Heisenberg.multiplicities_unique, `Heisenberg.no_higher_factor] do
      unless work.contains n do throw <| IO.userError s!"Missing project result {n}"
  let checked ← Environment.replay work base
  for (n, _) in work do
    unless checked.contains n do throw <| IO.userError s!"Missing replayed constant {n}"
  IO.println s!"Checked {work.size} declarations in {args.length} modules."
