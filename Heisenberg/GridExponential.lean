import Heisenberg.CyclicGrid
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Heisenberg.DividedExp

/-!
# Simultaneous exponential form of the two integral generators

The polynomial Q=(exp(ηW)−1)/h is defined by cancelling the displayed power
of h term by term before taking a quotient. The commutation law is first
proved one order higher, then passed to the lower precision via honest scalar
cancellation. There is no division by h in a ring where it is nilpotent.
-/

namespace Heisenberg.ScaledGrid

open TruncatedBCH

set_option linter.unusedSectionVars false

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

theorem truncW_map (ρ : R →+* S) (p : ℕ) [Fact p.Prime] :
    ρ.mapMatrix (truncW p R) = truncW p S := by
  ext i j
  change ρ (if i.val=j.val+1 then 1 else 0) = if i.val=j.val+1 then 1 else 0
  split_ifs <;> simp only [map_natCast,map_zero,map_one]

theorem truncD_map (ρ : R →+* S) (p : ℕ) [Fact p.Prime] :
    ρ.mapMatrix (truncD p R) = truncD p S := by
  ext i j
  change ρ (if j.val=i.val+1 then (j.val:R) else 0) = if j.val=i.val+1 then (j.val:S) else 0
  split_ifs <;> simp only [map_natCast,map_zero,map_one]

theorem cyclic_unimodular [IsLocalRing R] (p : ℕ) [Fact p.Prime]
    (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hρ : IsLocalRing.residue R h = 0) :
    IsUnit (cyclic (divided h (truncW p R))).det := by
  let ρ := IsLocalRing.residue R
  have he : (divided h (truncW p R)).map ρ = truncW p (IsLocalRing.ResidueField R) :=
    (divided_reduction hu h ρ hρ _).trans (truncW_map ρ p)
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [RingHom.map_det]
  change ((cyclic (divided h (truncW p R))).map ρ).det ≠ 0
  rw [cyclic_map,he,cyclic_W,Matrix.det_one]
  exact one_ne_zero

/-- The exponential of the derivative fixes the constant polynomial. -/
theorem expD_constant (p : ℕ) [Fact p.Prime] (x : R) (i : ZMod p) :
    exp9 R (x • truncD p R) i 0 = if i=0 then 1 else 0 := by
  let D := x • truncD p R
  have hz (j : ZMod p) : D j 0 = 0 := by simp [D,truncD]
  have hpw (n : ℕ) : (D^(n+1)) i 0 = 0 := by
    rw [pow_succ,Matrix.mul_apply]
    simp [hz]
  change exp9 R D i 0 = _
  rw [exp9,Finset.sum_range_succ',Matrix.add_apply,Matrix.sum_apply]
  simp [Matrix.smul_apply,hpw,Matrix.one_apply]

/-- Simultaneous similarity of the affine and multiplication generators to
exponentials in the lower-precision ring. The sole loss of one power of h is
recorded by the cancellation property of ρ. -/
theorem exponential_intertwine (p : ℕ) [Fact p.Prime]
    (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R)) (hc : (p:R)=0)
    (h : R) (hh : h^10=0) (ρ : R →+* S) (cancel : ∀ x y, h*x=h*y → ρ x=ρ y)
    (a b : S) :
    SemiconjBy (cyclic (divided (ρ h) (truncW p S)))
      (recipe p a b (1+ρ h • truncW p S) (integralS p (ρ h)))
      (recipe p a b (exp9 S (eta (ρ h) • truncW p S)) (exp9 S (eta (ρ h) • truncD p S))) := by
  let B := exp9 R (eta h • truncD p R)
  let Q := divided h (truncW p R)
  have e : h • (B*Q) = h • (((1+h^2) • Q + h • (1:Mat p R))*B) :=
    divided_scaled hu h hh _ _ (trunc_commutator p hc)
  have eq : ρ.mapMatrix (B*Q) = ρ.mapMatrix (((1+h^2) • Q + h • (1:Mat p R))*B) := by
    ext i j
    exact cancel _ _ (congrArg (fun M : Mat p R => M i j) e)
  have eb : ρ.mapMatrix B = exp9 S (eta (ρ h) • truncD p S) := by
    rw [show B=exp9 R (eta h • truncD p R) from rfl,exp9_map hu,matrix_smul_map,eta_map hu,truncD_map]
  have eq' : ρ.mapMatrix Q = divided (ρ h) (truncW p S) := by
    rw [show Q=divided h (truncW p R) from rfl,divided_map hu,truncW_map]
  rw [map_mul,map_mul,map_add,matrix_smul_map,matrix_smul_map,map_add,map_one,map_pow,map_one,
    eb,eq'] at eq
  rw [exp9_divided (ρ h) (truncW p S)]
  exact cyclic_intertwine_recipe _ _ _ _ _
    (divided_nilpotent _ _ _ (truncW_nilpotent p S)) eq (expD_constant _ _)

end

end Heisenberg.ScaledGrid
