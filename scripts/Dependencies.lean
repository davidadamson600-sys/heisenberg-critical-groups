import Lean

/-!
Read the dependency sets of the compiled declarations. These checks are
diagnostic and do not provide proofs or axioms to the mathematical project.
-/
open Lean

def inspectRoot (env : Environment) (root : Name) (required forbidden : List Name) : IO Unit := do
  unless env.contains root do throw <| IO.userError s!"Missing {root}"
  let (_, state) := ((CollectAxioms.collect root).run env).run {}
  for a in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throw <| IO.userError s!"Unexpected axiom {a}"
  for n in required do
    unless state.visited.contains n do throw <| IO.userError s!"Missing dependency {n}"
  for n in forbidden do
    if state.visited.contains n then throw <| IO.userError s!"Unexpected dependency {n}"
  IO.println s!"{root}"
  IO.println s!"  Axioms: {state.axioms.toList}"
  for n in required do IO.println s!"  Uses {n}"
  for n in forbidden do IO.println s!"  Independent of {n}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Heisenberg}] {}
  inspectRoot env `Heisenberg.spanning_tree_valuation
    [`Heisenberg.CyclicCertificates.tree_five, `Heisenberg.CyclicCertificates.tree_seven,
     `Heisenberg.CyclicCertificates.tree_nineteen_exceptional, `Heisenberg.tree_large,
     `Heisenberg.Kirchhoff.UndirectedTrees]
    [`Heisenberg.classification, `Heisenberg.uniform_classification,
     `Heisenberg.classification_ge_seven, `Heisenberg.Five.classification,
     `Heisenberg.Seven.classification, `Heisenberg.Nineteen.exceptional_classification,
     `Heisenberg.primary_order_formula, `Heisenberg.primary_exponent,
     `Heisenberg.GraphAssembly.classification_of_middle_data]
  inspectRoot env `Heisenberg.classification
    [`Heisenberg.classification_ge_seven, `Heisenberg.Five.classification,
     `Heisenberg.CentralCharacter.exists_comparison,
     `Heisenberg.CentralRank.graph_realization,
     `Heisenberg.GraphAssembly.classification_of_middle_data,
     `Heisenberg.spanning_tree_valuation, `Heisenberg.reducedLaplacian] []
