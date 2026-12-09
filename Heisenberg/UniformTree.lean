import Heisenberg.Exponent
import Heisenberg.CyclicEvaluation
import Heisenberg.NineteenTransfer
import Heisenberg.SevenLayers

namespace Heisenberg

variable {p : ℕ} [hp' : Fact p.Prime]

/-- The valuation of the number of undirected spanning trees, derived
from the characteristic-zero product and the integral order computation. -/
theorem spanning_tree_valuation (hp : 5 ≤ p) (t : ZMod p) :
    (Nat.card (Kirchhoff.UndirectedTrees t)).factorization p = m₁ t + 2*m₂ t + 3*m₃ p := by
  rcases prime_cases hp with rfl|rfl|hl
  · exact CyclicCertificates.tree_five t
  · exact CyclicCertificates.tree_seven t
  · by_cases he : p=19
    · subst p
      by_cases ht : Exceptional t
      · rw [CyclicCertificates.tree_nineteen_exceptional t ht]
        simp [m₁,m₂,m₃,topMultiplicity,ht]
      · exact tree_large hl t (by simp [depth,ht])
    · exact tree_large hl t (by unfold depth; split_ifs <;> omega)

theorem spanning_tree_closed_formula (hp : 5 ≤ p) (t : ZMod p) :
    (Nat.card (Kirchhoff.UndirectedTrees t)).factorization p + 3 =
      p^2 + (depth t + 1)*p + topMultiplicity p := by
  rw [spanning_tree_valuation hp,weighted_count hp]

/-- Unconditional multiplicity of the largest cyclic factor. -/
theorem primary_last_card (hp : 5 ≤ p) (t : ZMod p) :
    Nat.card (LinearMap.range ((p^2 : ℕ) • (LinearMap.id : Primary p t →ₗ[ℤ] Primary p t))) =
      p^(m₃ p) :=
  (top_of_tree_valuation hp t (spanning_tree_valuation hp t)).2

/-- All higher factors vanish, and the number of cyclic factors of order
p³ is the claimed number even before determining the lower two counts. -/
theorem primary_top_multiplicity (hp : 5 ≤ p) (t : ZMod p) :
    ∃ a b : ℕ, Nonempty (Primary p t ≃+ Layers p a b (m₃ p)) := by
  letI := critical_finite hp t
  obtain ⟨a,b,c,⟨e⟩⟩ := three_layers_of_annihilator _ (primary_annihilated hp t)
  have hc := Nat.pow_right_injective hp'.out.one_lt
    ((last_card_of_layers e).symm.trans (primary_last_card hp t))
  exact ⟨a,b,⟨hc ▸ e⟩⟩

/-- The remaining lower multiplicities are equivalent to a single
finite-field nullity computation on the original graph. -/
theorem classification_iff_first_count (hp : 5 ≤ p) (t : ZMod p) :
    Nonempty (Primary p t ≃+ Layers p (m₁ t) (m₂ t) (m₃ p)) ↔
      Nat.card (Killed p (Primary p t)) = p^(m₁ t + m₂ t + m₃ p) := by
  rw [classification_iff_first_and_trees hp t,and_iff_left (spanning_tree_valuation hp t)]

theorem Nineteen.exceptional_classification (t : ZMod 19) (ht : Exceptional t) :
    Nonempty (Primary 19 t ≃+ Layers 19 369 51 10) :=
  (Nineteen.exceptional_classification_iff t ht).mpr
    ⟨NineteenTransfer.exceptional_first_card t ht,CyclicCertificates.tree_nineteen_exceptional t ht⟩

noncomputable def Nineteen.exceptional_equiv (t : ZMod 19) (ht : Exceptional t) :
    Primary 19 t ≃+ Layers 19 369 51 10 :=
  (Nineteen.exceptional_classification t ht).some

end Heisenberg
