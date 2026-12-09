import Heisenberg.BlockDescent
import Heisenberg.GridDeterminant
import Heisenberg.TopFromTrees

namespace Heisenberg

variable {p : ℕ} [Fact p.Prime]

/-- The large-prime tree formula through depth four. This includes ordinary
twists at 19. The two remaining twists there require a longer expansion. -/
theorem tree_large (hp : 11 ≤ p) (t : ZMod p) (ht : depth t ≤ 4) :
    (Nat.card (Kirchhoff.UndirectedTrees t)).factorization p = m₁ t + 2*m₂ t + 3*m₃ p := by
  apply (TreeProduct.tree_valuation_iff (by omega) t).mpr
  apply RamifiedOrder.order_of_local_computation (by omega)
  intro R _ _ _ _ h hρ hz hne
  exact ScaledGrid.central_determinant_order hp t ht h hρ hz hne

theorem exponent_large (hp : 11 ≤ p) (t : ZMod p) (ht : depth t ≤ 4) :
    AddMonoid.exponent (Primary p t) = p^3 :=
  (top_of_tree_valuation (by omega) t (tree_large hp t ht)).1

end Heisenberg
