import Heisenberg

/-!
An independent statement of the matrix and the closed integer formulas.
The powers and signs on the right hand sides are those of the manuscript.
No numerical sampling or rank assumptions enter this comparison.
-/

namespace Manuscript

open Heisenberg

variable {p : ℕ} [Fact p.Prime]

abbrev V (p : ℕ) := ZMod p × ZMod p × ZMod p
abbrev Rows (p : ℕ) := {v : V p // v ≠ (0,0,0)}

def move (t : ZMod p) (u v : V p) : Prop :=
  let (x,y,z) := u
  v = (x+1,y,z) ∨ v = (x,y+1,z+x) ∨ v = (x+1,y+1,z+x+t)

def edge (t : ZMod p) (u v : V p) : Prop := move t u v ∨ move t v u

theorem graph_matches (t : ZMod p) (u v : V p) :
    (graph p t).Adj u v ↔ edge t u v := by
  obtain ⟨x,y,z⟩ := u
  obtain ⟨a,b,c⟩ := v
  rfl

noncomputable def matrix (t : ZMod p) : Matrix (Rows p) (Rows p) ℤ := by
  classical
  exact fun i j => (if i = j then 6 else 0) - (if edge t i.val j.val then 1 else 0)

theorem matrix_matches (t : ZMod p) : matrix t = reducedLaplacian p t := by
  classical
  ext i j
  change (if i = j then (6:ℤ) else 0) - (if edge t i.val j.val then 1 else 0) =
    (if i.val = j.val then 6 else 0) - (if (graph p t).Adj i.val j.val then 1 else 0)
  simp only [graph_matches, Subtype.val_inj]

abbrev Quot (p : ℕ) [Fact p.Prime] (M : Matrix (Rows p) (Rows p) ℤ) :=
  (Rows p → ℤ) ⧸ LinearMap.range M.mulVecLin

abbrev Part (p : ℕ) [Fact p.Prime] (M : Matrix (Rows p) (Rows p) ℤ) := ↥(pPrimary p (Quot p M))

theorem membership (t : ZMod p) (x : Quot p (matrix t)) :
    x ∈ pPrimary p (Quot p (matrix t)) ↔ ∃ j : ℕ, addOrderOf x = p ^ j :=
  mem_primary_iff_order x

def s (t : ZMod p) : ℕ :=
  if 2 * (2*t-1)^2 = 3 then (if p = 19 then 6 else 4) else 2

def g (p : ℕ) : ℕ := if p % 3 = 2 then 2 else 10

theorem formulas (hp : 5 ≤ p) (t : ZMod p) :
    (m₁ t : ℤ) = (p : ℤ)^2 + ((s t : ℤ)-3)*p + 1 - 2*((s t : ℤ)-1)^2 ∧
    (m₂ t : ℤ) = 2*(p : ℤ) - 2 - g p + ((s t : ℤ)-1)^2 ∧
    m₃ p = g p := by
  have hsq : p + 1 ≤ p^2 := by nlinarith
  have hlarge : 25 ≤ p^2 := by nlinarith
  have hg : g p ≤ 10 := by unfold g; split <;> decide
  have hlo : g p ≤ 2*p-1 := by
    by_cases h : p = 5
    · subst p; decide
    · omega
  change (m₁ t : ℤ) = (p : ℤ)^2 + ((depth t : ℤ)-3)*p + 1 - 2*((depth t : ℤ)-1)^2 ∧
    (m₂ t : ℤ) = 2*(p : ℤ) - 2 - topMultiplicity p + ((depth t : ℤ)-1)^2 ∧
    m₃ p = topMultiplicity p
  change topMultiplicity p ≤ 2*p-1 at hlo
  by_cases he : Exceptional t
  · by_cases hn : p = 19
    · subst p
      simp only [m₁, m₂, m₃, depth, if_pos he, if_pos rfl]
      norm_num [topMultiplicity]
    · simp only [m₁, m₂, m₃, depth, if_pos he, if_neg hn,
        Nat.cast_sub (show 17 ≤ p^2+p by omega),
        Nat.cast_sub (show topMultiplicity p ≤ 2*p+7 by omega)]
      push_cast
      constructor
      · ring
      · exact ⟨by ring, trivial⟩
  · simp only [m₁, m₂, m₃, depth, if_neg he,
      Nat.cast_sub (show 1 ≤ p^2-p by omega), Nat.cast_sub (show p ≤ p^2 by omega),
      Nat.cast_sub hlo, Nat.cast_sub (show 1 ≤ 2*p by omega)]
    push_cast
    constructor
    · ring
    · exact ⟨by ring, trivial⟩

theorem group_matches (hp : 5 ≤ p) (t : ZMod p) :
    Nonempty (Part p (matrix t) ≃+
      ((Fin (m₁ t) → ZMod p) × (Fin (m₂ t) → ZMod (p^2)) ×
       (Fin (m₃ p) → ZMod (p^3)))) := by
  rw [matrix_matches]
  exact classification hp t

theorem exact_exponent (hp : 5 ≤ p) (t : ZMod p) :
    AddMonoid.exponent (Part p (matrix t)) = p^3 := by
  rw [matrix_matches]
  exact primary_exponent hp t

theorem trees (hp : 5 ≤ p) (t : ZMod p) :
    let τ := Nat.card {H : SimpleGraph (V p) // H ≤ graph p t ∧ H.IsTree}
    (τ.factorization p : ℤ) = (p : ℤ)^2 + ((s t : ℤ) + 1)*p + g p - 3 ∧
      τ.factorization p = m₁ t + 2*m₂ t + 3*m₃ p := by
  refine ⟨?_, spanning_tree_valuation hp t⟩
  have h := congrArg (Nat.cast : ℕ → ℤ) (spanning_tree_closed_formula hp t)
  push_cast at h
  change ((Nat.card (Kirchhoff.UndirectedTrees t)).factorization p : ℤ) =
    (p : ℤ)^2 + ((depth t : ℤ) + 1)*p + topMultiplicity p - 3
  exact eq_sub_of_add_eq h

end Manuscript

#print axioms Manuscript.graph_matches
#print axioms Manuscript.matrix_matches
#print axioms Manuscript.membership
#print axioms Manuscript.formulas
#print axioms Manuscript.group_matches
#print axioms Manuscript.exact_exponent
#print axioms Manuscript.trees
