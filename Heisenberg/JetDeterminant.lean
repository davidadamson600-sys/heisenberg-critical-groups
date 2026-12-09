import Heisenberg.MatrixJet
import Heisenberg.JetMinor
import Heisenberg.GridSeven

namespace Heisenberg.JetEvaluation

open Heisenberg.ScaledGrid Heisenberg.LadderPairing Heisenberg.TruncatedCosh
open Heisenberg.OperatorJet Heisenberg.NonlinearPerturbation Matrix

variable {p : ℕ} [hp' : Fact p.Prime] {k R : Type*} [Field k] [CommRing R]
  [Algebra (ZMod p) k]

theorem factorial_units_field (hp : 11 ≤ p) : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:k) := by
  intro i hi
  apply isUnit_iff_ne_zero.mpr
  apply denominator_ne (k:=k) hp
  exact (Nat.factorial_dvd_factorial (by omega : i≤10)).trans (dvd_pow_self _ (by decide))

private theorem centered_zero (hp : 11 ≤ p) (v : k) (x : ZMod p → k) :
    centeredSeries p 0 v *ᵥ x = (20160:k) • hamiltonian x := by
  have hs : speed (0:k) = 1 :=
    speed_residue (factorial_units_field hp) 0 (RingHom.id k) rfl
  have he : centeredSeries p 0 v =
      scaledJet (truncW p k) (truncD p k) (-(truncW p k+truncD p k)) v 0 := by
    rw [centeredSeries,Finset.sum_range_succ']
    simp [eta,hs,pow_succ]
  have hj : physicalJet (p:=p) v 0 = hamiltonian := by
    have h : (20160:k) ≠ 0 := denominator_ne (k:=k) hp 20160 (by decide)
    have hn (A : Module.End k (ZMod p → k)) : (-A)^2 = A^2 := by
      rw [pow_two,pow_two]
      exact neg_mul_neg A A
    rw [physicalJet,scaledJet,smul_smul,inv_mul_cancel₀ h,one_smul,triple,hn,hamiltonian]
  rw [he,←hj]
  exact physical_carries hp (RingHom.id k) v 0 (by decide) x

/-- The distinguished eigenvalue accounts for the entire determinant up to
a unit in the truncated coefficient ring. This argument does not require
that R be a domain or Henselian. -/
theorem centered_determinant (hp : 11 ≤ p) (κ u v : k) (hω : u^2+u+1=0)
    (hnorm : κ*(u^2-u)=1) (φ : k →+* R) (ρ : R →+* k) (hφ : ∀ x, ρ (φ x)=x)
    (hunit : ∀ x, ρ x ≠ 0 → IsUnit x) (h : R) (hh : h^7=0) (hρ : ρ h=0) :
    ∃ a : R, IsUnit a ∧ (centeredSeries p h (φ v)).det =
      (eta h ^ 2 * φ (firstCoefficient p κ v) + eta h ^ 6 * φ (nextCoefficient p κ v)) * a := by
  have hu := map_factorial_units φ (factorial_units_field (k:=k) hp)
  have hs : ρ (speed h) = 1 := speed_residue hu h ρ hρ
  have hu₀ : (20160:k) ≠ 0 := denominator_ne (k:=k) hp 20160 (by decide)
  have hu₁ : IsUnit (20160:R) := hunit _ (by rw [map_ofNat]; exact hu₀)
  have hu₂ : IsUnit (speed h) := hunit _ (by rw [hs]; exact one_ne_zero)
  have hk : κ ≠ 0 := by rintro rfl; simp at hnorm
  let b := stateBasis (by omega : 5 ≤ p) u κ hω hnorm
  let d := fun i : ZMod p => (20160:k) * oscillatorValue κ i
  have hd (j : ZMod p) (hj : j ≠ middle p) : d j ≠ 0 :=
    mul_ne_zero hu₀ (mt (oscillator_zero_iff (by omega : 5≤p) hk j).mp hj)
  have hb (j : ZMod p) (_ : j ≠ middle p) :
      (centeredSeries p h (φ v)).map ρ *ᵥ b j = d j • b j := by
    change ρ.mapMatrix (centeredSeries p h (φ v)) *ᵥ
      (stateBasis (by omega : 5≤p) u κ hω hnorm j) = _
    rw [centeredSeries_map _ _ hu,hρ,hφ,centered_zero hp,stateBasis_apply,
      hamiltonian_state (by omega : 5≤p) u κ hω hnorm,smul_smul]
  obtain ⟨x,hx,he⟩ := centered_eigenpair hp κ u v hω hnorm φ ρ hφ h hh hρ
  have hx' (i : ZMod p) : ρ (x i)=b (middle p) i := by rw [hx]; simp only [b,stateBasis_apply]
  obtain ⟨a,ha,hae⟩ := det_of_residual_basis φ ρ hφ hunit _ b (middle p) d hd hb x _ hx' he
  refine ⟨speed h ^ 2 * 20160 * a,((hu₂.pow 2).mul hu₁).mul ha,?_⟩
  rw [hae]
  ring

/-- Precision seven detects normalized orders two and six. On the exceptional
pair at 19 the right hand side is zero, so this statement makes no claim
about the first nonvanishing term beyond the available precision. -/
theorem centered_order (hp : 11 ≤ p) (κ u : k) (hω : u^2+u+1=0) (hnorm : κ*(u^2-u)=1)
    (φ : k →+* R) (ρ : R →+* k) (hφ : ∀ x, ρ (φ x)=x) (hunit : ∀ x, ρ x ≠ 0 → IsUnit x)
    (h : R) (hh : h^7=0) (hρ : ρ h=0) (t : ZMod p) :
    ∃ a : R, IsUnit a ∧ (centeredSeries p h (φ ((1-2*algebraMap (ZMod p) k t)/6))).det =
      h^(2*(depth t-1))*a := by
  let v := (1-2*algebraMap (ZMod p) k t)/6
  let x := firstCoefficient p κ v
  let y := nextCoefficient p κ v
  obtain ⟨a,ha,e⟩ := centered_determinant hp κ u v hω hnorm φ ρ hφ hunit h hh hρ
  change (centeredSeries p h (φ v)).det = (eta h ^ 2 * φ x + eta h ^ 6 * φ y) * a at e
  have hu := map_factorial_units φ (factorial_units_field (k:=k) hp)
  have hs : ρ (speed h) = 1 := speed_residue hu h ρ hρ
  have hspeed : IsUnit (speed h) := hunit _ (by rw [hs]; exact one_ne_zero)
  have hf : (x=0 ↔ Exceptional t) ∧ (Exceptional t → (y=0 ↔ p=19)) :=
    coefficient_exceptions hp κ (normalization_square u κ hω hnorm) t
  by_cases ht : Exceptional t
  · rw [(hf.1.mpr ht),map_zero,mul_zero,zero_add] at e
    by_cases h19 : p=19
    · refine ⟨1,isUnit_one,?_⟩
      rw [e,(hf.2 ht).mpr h19,map_zero,mul_zero,zero_mul,depth,if_pos ht,if_pos h19,
        pow_eq_zero_of_le (by decide : 7≤2*(6-1)) hh,zero_mul]
    · have hy : IsUnit (φ y) := hunit _ (by rw [hφ]; exact mt (hf.2 ht).mp h19)
      refine ⟨speed h ^ 6 * φ y * a,((hspeed.pow 6).mul hy).mul ha,?_⟩
      rw [e,depth,if_pos ht,if_neg h19,eta,show 2*(4-1)=6 by decide]
      ring
  · have hu' : IsUnit (φ x + eta h ^ 4 * φ y) := by
      apply hunit
      rw [map_add,map_mul,map_pow,eta,map_mul,hρ,zero_mul,zero_pow (by decide : 4≠0),zero_mul,
        add_zero,hφ]
      exact mt hf.1.mp ht
    refine ⟨speed h ^ 2 * (φ x + eta h ^ 4 * φ y) * a,((hspeed.pow 2).mul hu').mul ha,?_⟩
    rw [e,depth,if_neg ht,eta,show 2*(2-1)=2 by decide]
    ring

end Heisenberg.JetEvaluation
