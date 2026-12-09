import Heisenberg.GridDescent
import Heisenberg.QuadraticField
import Heisenberg.JetDeterminant

/-!
# Exact order of the nonlinear determinant away from the three small checks

A splitting field is introduced only for a finite polynomial computation.
The final formula concerns the original integral matrix over a local domain.
-/

namespace Heisenberg.ScaledGrid

open Polynomial IsLocalRing TreeProduct JetEvaluation

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
  [Algebra (ZMod p) (ResidueField R)]

theorem center_polynomial_order (hp11 : 11≤p) (t : ZMod p) (ht : depth t ≤ 4) :
    ∃ Q : (ZMod p)[X], centerPolynomial t = X^(2*(depth t-1))*Q ∧ Q.coeff 0 ≠ 0 := by
  obtain ⟨K,hK,hA,ω,hω⟩ := splitting_field (ZMod p)
  have h3 : (3:K) ≠ 0 := NonlinearPerturbation.denominator_ne (k:=K) hp11 3 (by decide)
  have hd : ω^2-ω≠0 := by
    have hs : (ω^2-ω)^2 = -3 := by linear_combination (ω^2-3*ω+3)*hω
    intro hz
    rw [hz,zero_pow (by decide : (2:ℕ)≠0)] at hs
    exact h3 (neg_eq_zero.mp hs.symm)
  obtain ⟨a,ha,e⟩ := centered_order hp11 (ω^2-ω)⁻¹ ω hω (inv_mul_cancel₀ hd)
    (constants K) (atZero K) (atZero_constants K) (unit_atZero K)
    _ (reduce_pow X 7) (atZero_X K) t
  exact detect_center hp11 t (by omega) a ha e

/-- The exact determinant of the central Fourier block, up to a unit, for
large primes and the two orders determined at precision seven. -/
theorem central_determinant_order (hp11 : 11≤p) (t : ZMod p) (ht : depth t ≤ 4)
    (h : R) (hρ : residue R h = 0) (hz : (1+h^2)^p=1) (hne : 1+h^2≠1) :
    ∃ u : R, IsUnit u ∧ (centralMatrix (1+h^2) t 1).det = h^(2*(p-1+depth t))*u := by
  have hpos : 1 ≤ depth t := by unfold depth; split_ifs <;> decide
  rw [show 2*(p-1+depth t)=2*p+2*(depth t-1) by omega]
  exact central_determinant_of_polynomial hp11 t h hρ hz hne (by omega)
    (center_polynomial_order hp11 t ht)

end Heisenberg.ScaledGrid
