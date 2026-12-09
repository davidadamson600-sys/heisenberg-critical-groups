import Mathlib.Algebra.Field.ZMod
import Heisenberg.GridExponential
import Heisenberg.GridQuotients
import Heisenberg.CenteredBlock
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Integral comparison with the centered oscillator expansion

The two changes of variable are invertible over the truncated coefficient
ring. We first compare the unnormalized operators at precision nine. Dividing
their *matrix entries* by h² then gives an identity at precision seven.
-/

namespace Heisenberg.ScaledGrid

open TruncatedBCH TruncatedCosh CenteredBlock

noncomputable section

set_option linter.unusedSectionVars false

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

theorem factorial_units [IsLocalRing R] [Algebra (ZMod p) (IsLocalRing.ResidueField R)]
    (hp11 : 11 ≤ p) : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R) := by
  intro i hi
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [map_natCast,←map_natCast (algebraMap (ZMod p) (IsLocalRing.ResidueField R))]
  apply (map_ne_zero_iff _ (algebraMap (ZMod p) (IsLocalRing.ResidueField R)).injective).mpr
  rw [Ne,ZMod.natCast_zmod_eq_zero_iff_dvd,hp.out.dvd_factorial]
  omega

theorem map_factorial_units (ρ : R →+* S) (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R)) :
    ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:S) := by
  intro i hi
  rw [←map_natCast ρ]
  exact (hu i hi).map ρ

theorem val_neg_cast (t : ZMod p) (hc : (p:R) = 0) : ((-t).val:R) = -(t.val:R) := by
  by_cases ht : t=0
  · subst t
    simp
  · haveI : NeZero t := ⟨ht⟩
    rw [ZMod.val_neg_of_ne_zero,Nat.cast_sub t.val_lt.le,hc,zero_sub]

theorem recipe_exponential {A : Type*} [Ring A] [Algebra R A]
    (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R)) (hc : (p:R)=0)
    (h : R) (hh : h^10=0) (t : ZMod p) (W D : A) :
    recipe p ((1+h^2)^t.val) ((1+h^2)^(-t).val)
      (exp9 R (eta h • W)) (exp9 R (eta h • D)) = block (eta h) (t.val:R) W D := by
  have he : (eta h)^10=0 := by rw [eta,mul_pow,hh,zero_mul]
  rw [recipe,exp9_last_power p hp.out.one_le hc hu _ he,
    exp9_last_power p hp.out.one_le hc hu _ he,←eta_exp hu h hh,
    exp9_square_power hu _ he,exp9_square_power hu _ he,val_neg_cast t hc,neg_mul]
  rfl

/-- Normalize the change of parameter explicitly. The factor speed(h)²
is the unit by which η² differs from h². -/
def centeredSeries (p : ℕ) [Fact p.Prime] (h v : R) : Mat p R :=
  (speed h)^2 • (∑ j ∈ Finset.range 7, (eta h)^j • scaledJet
    (truncW p R) (truncD p R) (-(truncW p R+truncD p R)) v j)

theorem centeredSeries_scale (p : ℕ) [Fact p.Prime] (h v : R) :
    h^2 • centeredSeries p h v = ∑ j ∈ Finset.range 7, (eta h)^(j+2) • scaledJet
    (truncW p R) (truncD p R) (-(truncW p R+truncD p R)) v j := by
  rw [centeredSeries,smul_smul,←mul_pow,←eta,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_smul,pow_add,mul_comm]

theorem cyclic_unit_map [IsLocalRing R] (p : ℕ) [Fact p.Prime] (ρ : R →+* S)
    (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hρ : IsLocalRing.residue R h = 0) :
    IsUnit (cyclic (divided (ρ h) (truncW p S))) := by
  let C := cyclic (divided h (truncW p R))
  have huC : IsUnit C.det := cyclic_unimodular p hu h hρ
  have hC : IsUnit C := by
    let V := Ring.inverse C.det • C.adjugate
    refine ⟨⟨C,V,?_,?_⟩,rfl⟩
    · rw [show V=Ring.inverse C.det • C.adjugate from rfl,Matrix.mul_smul,
        Matrix.mul_adjugate,smul_smul,Ring.inverse_mul_cancel _ huC,one_smul]
    · rw [show V=Ring.inverse C.det • C.adjugate from rfl,Matrix.smul_mul,
        Matrix.adjugate_mul,smul_smul,Ring.inverse_mul_cancel _ huC,one_smul]
  have e := hC.map (RingHom.mapMatrix (m:=ZMod p) ρ)
  change IsUnit ((cyclic (divided h (truncW p R))).map ρ) at e
  rw [cyclic_map] at e
  change IsUnit (cyclic (ρ.mapMatrix (divided h (truncW p R)))) at e
  rwa [divided_map hu,truncW_map] at e

theorem order_nine_similarity [IsLocalRing R] [IsDomain R]
    (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R)) (t : ZMod p)
    {h : R} (hh : h ≠ 0) (hρ : IsLocalRing.residue R h = 0)
    (hc : (p:Jet h 10)=0) (v : Jet h 9) (hv : 6*v = 1-2*(t.val:Jet h 9))
    (A : Mat p (Jet h 9)) (hA : (reduce h 9 h)^2 • A =
      recipe p ((1+(reduce h 9 h)^2)^t.val) ((1+(reduce h 9 h)^2)^(-t).val)
        (1+reduce h 9 h • truncW p (Jet h 9)) (integralS p (reduce h 9 h))) :
    ∃ U : (Mat p (Jet h 9))ˣ,
      (reduce h 9 h)^2 • (((20160:Jet h 9) • A) * (U:Mat p (Jet h 9))) =
      (reduce h 9 h)^2 • ((U:Mat p (Jet h 9)) * centeredSeries p (reduce h 9 h) v) := by
  let b := reduce h 9 h
  let ρ := lowerPrecision h (by decide : 9 ≤ 10)
  have hc9 : (p:Jet h 9)=0 := by rw [←map_natCast ρ,hc,map_zero]
  have hu9 := map_factorial_units (reduce h 9) hu
  have he := exponential_intertwine p (map_factorial_units (reduce h 10) hu) hc
    _ (reduce_pow h 10) ρ (cancel_one_jet hh 9) ((1+b^2)^t.val) ((1+b^2)^(-t).val)
  have hb : ρ (reduce h 10 h) = b := rfl
  rw [hb,recipe_exponential hu9 hc9 b (pow_eq_zero_of_le (by decide : 9 ≤ 10) (reduce_pow h 9))] at he
  obtain ⟨P,hP⟩ := cyclic_unit_map p (reduce h 9) hu h hρ
  change (P:Mat p (Jet h 9)) = cyclic (divided b (truncW p (Jet h 9))) at hP
  rw [←hP] at he
  have he' : (P:Mat p (Jet h 9)) * (b^2 • A) =
      block (eta b) (t.val:Jet h 9) (truncW p (Jet h 9)) (truncD p (Jet h 9)) * P := by
    rw [show b^2 • A = _ from hA]
    exact he
  have he9 : (eta b)^9=0 := by rw [eta,mul_pow,show b^9=0 from reduce_pow h 9,zero_mul]
  obtain ⟨Q,hQ⟩ := scaled_block hu9 (eta b) he9 _ _ (trunc_commutator p hc9) _ v hv
  rw [←centeredSeries_scale] at hQ
  let U : (Mat p (Jet h 9))ˣ := P⁻¹*Q
  have hcomp : (P:Mat p (Jet h 9)) * U = Q := by
    rw [show (U:Mat p (Jet h 9)) = (↑P⁻¹:Mat p (Jet h 9)) * Q from rfl,←mul_assoc,
      Units.mul_inv,one_mul]
  refine ⟨U,?_⟩
  apply P.isUnit.mul_left_cancel
  change (P:Mat p (Jet h 9)) * (b^2 • (((20160:Jet h 9) • A) * U)) =
      (P:Mat p (Jet h 9)) * (b^2 • ((U:Mat p (Jet h 9)) * centeredSeries p b v))
  rw [←smul_mul_assoc,←mul_assoc,smul_comm (b^2),mul_smul_comm,he',←smul_mul_assoc,
    mul_assoc,hcomp,mul_smul_comm,←mul_assoc (P:Mat p (Jet h 9)),hcomp,←mul_smul_comm]
  exact hQ

end

end Heisenberg.ScaledGrid
