import Heisenberg.PrimaryOrder
import Heisenberg.Moments
import Heisenberg.GraphOrder
import Mathlib.Data.Nat.Factorization.Basic

namespace Heisenberg

variable {p : ℕ} [hp' : Fact p.Prime]

def primaryMoments (hp : 5 ≤ p) (t : ZMod p) : Primary p t →+ Vertex p :=
  (momentMap hp t).toAddMonoidHom.comp (pPrimary p (CriticalGroup p t)).subtype

/-- The actual p-primary critical group has a quotient (ℤ/p)³. -/
theorem primary_moments_surjective (hp : 5 ≤ p) (t : ZMod p) :
    Function.Surjective (primaryMoments hp t) := by
  letI := critical_finite hp t
  intro b
  obtain ⟨x,hx⟩ := moment_surjective hp t b
  let n := addOrderOf x
  let m := n / p^(n.factorization p)
  have hn : n ≠ 0 := (addOrderOf_pos x).ne'
  have hprod : p^(n.factorization p)*m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hm : (m : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact Nat.not_dvd_ordCompl hp'.out hn
  have hmem : m • x ∈ pPrimary p (CriticalGroup p t) := by
    refine ⟨n.factorization p, ?_⟩
    rw [← mul_smul, hprod]
    exact addOrderOf_nsmul_eq_zero x
  let u := ((m : ZMod p)⁻¹).val
  refine ⟨u • (⟨m • x,hmem⟩ : Primary p t), ?_⟩
  change momentMap hp t (u • (m • x)) = b
  rw [map_nsmul, map_nsmul, hx]
  have hc (a : ZMod p) : u • (m • a) = a := by
    simp [u, nsmul_eq_mul, ← mul_assoc, hm]
  exact Prod.ext (hc b.1) (Prod.ext (hc b.2.1) (hc b.2.2))

theorem primary_card_lower_bound (hp : 5 ≤ p) (t : ZMod p) :
    p^3 ≤ Nat.card (Primary p t) := by
  letI := critical_finite hp t
  have h := Nat.card_le_card_of_surjective _ (primary_moments_surjective hp t)
  simpa [Vertex, Nat.card_prod, Nat.card_zmod, pow_succ, mul_assoc] using h

theorem primary_card_from_det (hp : 5 ≤ p) (t : ZMod p) :
    Nat.card (Primary p t) = p^((reducedLaplacian p t).det.natAbs.factorization p) := by
  letI := critical_finite hp t
  rw [← critical_order hp t]
  exact primary_card p (CriticalGroup p t)

end Heisenberg
