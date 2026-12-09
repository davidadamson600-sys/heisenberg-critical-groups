import Heisenberg.JetBridge
import Heisenberg.JetEvaluation
import Heisenberg.GridCenter

namespace Heisenberg.JetEvaluation

open Finset Matrix Heisenberg.ScaledGrid Heisenberg.LadderPairing Heisenberg.TruncatedCosh
open Heisenberg.OperatorJet Heisenberg.NonlinearPerturbation

variable {p : ℕ} [hp' : Fact p.Prime] {k R : Type*} [Field k] [CommRing R]
  [Algebra (ZMod p) k]

private theorem succ_cast (i j : ZMod p) (h : j.val=i.val+1) : j=i+1 := by
  have h' := congrArg (fun n : ℕ => (n : ZMod p)) h
  simpa only [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] using h'

omit [Algebra (ZMod p) k] in
theorem truncW_raise (φ : k →+* R) : Carries φ (truncW p R) raise := by
  intro x
  funext i
  rw [mulVec,dotProduct,sum_eq_single (i-1)]
  · by_cases hi : i=0
    · simp [hi,truncW,liftVec,raise]
    · have hv : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr (mt (ZMod.val_eq_zero i).mp hi)
      have hb : i.val-1<p := lt_of_le_of_lt (Nat.sub_le _ _) i.val_lt
      have he := ZMod.val_natCast_of_lt hb
      rw [Nat.cast_sub hv,Nat.cast_one,ZMod.natCast_zmod_val] at he
      simp [truncW,he,Nat.sub_add_cancel hv,liftVec,raise,hi]
  · intro j _ hj
    have h : i.val ≠ j.val+1 := fun he => hj (by rw [succ_cast j i he,add_sub_cancel_right])
    simp [truncW,h]
  · simp

theorem truncD_lower (φ : k →+* R) : Carries φ (truncD p R) (lower 1) := by
  intro x
  funext i
  rw [mulVec,dotProduct,sum_eq_single (i+1)]
  · by_cases hi : i.val+1<p
    · have he : (i+1).val=i.val+1 := by
        rw [ZMod.val_add,ZMod.val_one'' hp'.out.ne_one,Nat.mod_eq_of_lt hi]
      have hc : φ (algebraMap (ZMod p) k (i+1)) = ((i+1).val:R) := by
        rw [←map_natCast φ,←map_natCast (algebraMap (ZMod p) k),ZMod.natCast_zmod_val]
      simp only [truncD,if_pos he,liftVec,lower,LinearMap.coe_mk,AddHom.coe_mk,one_mul,
        map_mul,hc]
    · have he : i+1=0 := by
        have ht := i.val_lt
        have hc : i.val+1=p := by omega
        rw [← ZMod.natCast_zmod_val i,←Nat.cast_one (R:=ZMod p),←Nat.cast_add,hc,ZMod.natCast_self]
      change truncD p R i (i+1) * φ (x (i+1)) =
        φ (1 * algebraMap (ZMod p) k (i+1) * x (i+1))
      rw [he]
      simp [truncD]
  · intro j _ hj
    have h : j.val ≠ i.val+1 := fun he => hj (succ_cast _ _ he)
    simp [truncD,h]
  · simp

theorem physical_carries (hp : 11 ≤ p) (φ : k →+* R) (v : k) (j : ℕ) (hj : j<7) :
    Carries φ (scaledJet (truncW p R) (truncD p R) (-(truncW p R+truncD p R)) (φ v) j)
      ((20160:k) • physicalJet v j) := by
  have hu : (20160:k) ≠ 0 := denominator_ne (k:=k) hp 20160 (by decide)
  rw [physicalJet,smul_smul,mul_inv_cancel₀ hu,one_smul]
  have hW := truncW_raise (p:=p) φ
  have hD := truncD_lower (p:=p) φ
  exact hW.scaled hD (hW.add hD).neg v j (by omega)

/-- An actual eigenpair over a possibly nonreduced coefficient ring. The
leading vector is the explicit Gaussian state over its coefficient field,
and both terms of the central scalar include all finite-boundary effects. -/
theorem centered_eigenpair (hp : 11 ≤ p) (κ u v : k) (hω : u^2+u+1=0)
    (hnorm : κ*(u^2-u)=1) (φ : k →+* R) (ρ : R →+* k) (hφ : ∀ x, ρ (φ x)=x)
    (h : R) (hh : h^7=0) (hρ : ρ h=0) :
    ∃ x : ZMod p → R, (∀ i, ρ (x i) = state u κ (middle p) i) ∧
      centeredSeries p h (φ v) *ᵥ x =
        (speed h ^ 2 * (20160 * (eta h ^ 2 * φ (firstCoefficient p κ v) +
          eta h ^ 6 * φ (nextCoefficient p κ v)))) • x := by
  have hk := normalization_square u κ hω hnorm
  obtain ⟨w,ev,hw⟩ := normalized_exists hp κ u v hω hk
  obtain ⟨e0,e1,e2,e3,e4,e5,e6⟩ := normalized_coefficients hp κ u v hω hk w ev hw
  let b := stateBasis (by omega : 5≤p) u κ hω hnorm
  let f := fun n => b.equivFun.symm (w n)
  have f0 : f 0 = state u κ (middle p) := by
    rw [←stateBasis_apply (by omega : 5≤p) u κ hω hnorm]
    apply b.equivFun.injective
    change b.equivFun (b.equivFun.symm (w 0)) = b.equivFun (b (middle p))
    rw [b.equivFun.apply_symm_apply,hw.1]
    funext i
    simp [Basis.equivFun_self,ray,eq_comm]
  have hf (n : ℕ) (hn : n<7) : ∀ i, coefficientEquation (physicalJet v) f ev n i := by
    apply (transport_equations hp κ u v hω hnorm f ev n (by omega)).mpr
    have hf' : (fun j => b.equivFun (f j)) = w := by
      funext j
      exact b.equivFun.apply_symm_apply _
    change ∀ i, coefficientEquation (jet κ u v) (fun j => b.equivFun (f j)) ev n i
    rw [hf']
    exact hw.2.2 n (by omega)
  have u7 : eta h ^ 7 = 0 := by rw [eta,mul_pow,hh,zero_mul]
  have u0 : ρ (eta h)=0 := by rw [eta,map_mul,hρ,zero_mul]
  let x := ∑ j ∈ range 7, eta h ^ j • liftVec φ (f j)
  refine ⟨x,fun i => (reduction φ ρ hφ _ u0 6 f i).trans (congrFun f0 i),?_⟩
  let M := scaledJet (truncW p R) (truncD p R) (-(truncW p R+truncD p R)) (φ v)
  have he := eval_equations φ (eta h) 7 u7 (20160:k) M (physicalJet v) f ev
    (physical_carries hp φ v) hf
  have hs : (∑ i ∈ range 7, eta h ^ i * φ (ev i)) =
      eta h ^ 2 * φ (firstCoefficient p κ v) + eta h ^ 6 * φ (nextCoefficient p κ v) := by
    simp [sum_range_succ,e0,e1,e2,e3,e4,e5,e6]
  rw [hs,map_ofNat] at he
  rw [centeredSeries,smul_mulVec_assoc]
  change speed h ^ 2 • ((∑ i ∈ range 7, eta h ^ i • M i) *ᵥ x) = _
  rw [show (∑ i ∈ range 7, eta h ^ i • M i) *ᵥ x = _ from he,smul_smul]

end Heisenberg.JetEvaluation
