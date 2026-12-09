import Heisenberg.EigenJet
import Heisenberg.TruncatedCosh
import Mathlib.Tactic.IntervalCases

namespace Heisenberg.OperatorJet

open Heisenberg.TruncatedCosh Heisenberg.NonlinearPerturbation Heisenberg.LadderPairing

variable {k : Type*} [Field k] {p : ℕ} [hp' : Fact p.Prime] [Algebra (ZMod p) k]

private theorem clearDenominator (hp : 11 ≤ p) (a c : k) (b : ℕ) (hb : b ∣ (10:ℕ).factorial ^ 3)
    (he : 20160*a = c*b) : 20160*(a/(b:k)) = c := by
  rw [←mul_div_assoc]
  exact (div_eq_iff (denominator_ne (k:=k) hp b hb)).mpr he

theorem scaled_agrees (hp : 11 ≤ p) (κ u v : k) (n : ℕ) (hn : n≤6) :
    scaledJet (rotated (p:=p) κ 1) (rotated κ u) (rotated κ u⁻¹) v n =
      (20160:k) • jet κ u v n := by
  have d2 : 20160*(v^2/2) = 10080*v^2 := clearDenominator hp _ _ 2 (by decide) (by norm_num; ring)
  have d3 : 20160*(v/3) = 6720*v := clearDenominator hp _ _ 3 (by decide) (by norm_num; ring)
  have d3' : 20160*(v^3/3) = 6720*v^3 := clearDenominator hp _ _ 3 (by decide) (by norm_num; ring)
  have d4 : 20160*(v^4/4) = 5040*v^4 := clearDenominator hp _ _ 4 (by decide) (by norm_num; ring)
  have d12 : 20160*(1/12:k) = 1680 := clearDenominator hp _ _ 12 (by decide) (by norm_num)
  have d24 : 20160*(v^2/24) = 840*v^2 := clearDenominator hp _ _ 24 (by decide) (by norm_num; ring)
  have d60 : 20160*(v/60) = 336*v := clearDenominator hp _ _ 60 (by decide) (by norm_num; ring)
  have d360 : 20160*(1/360:k) = 56 := clearDenominator hp _ _ 360 (by decide) (by norm_num)
  have d20160 : 20160*(1/20160:k) = 1 := clearDenominator hp _ _ 20160 (by decide) (by norm_num)
  have h3 : 20160*(3*v^2) = 60480*v^2 := by ring
  have h2 : 20160*(2*v) = 40320*v := by ring
  interval_cases n <;> simp only [scaledJet,jet,smul_add,smul_smul,d2,d3,d3',d4,d12,d24,
    d60,d360,d20160,h3,h2,one_smul,powerSum,triple]

/-- Coefficients in the ordinary polynomial basis, obtained from the actual
multiplication and differentiation matrices, before polarization. -/
def physicalJet (v : k) (n : ℕ) : Module.End k (ZMod p → k) :=
  (20160:k)⁻¹ • scaledJet raise (lower 1) (-(raise+lower 1)) v n

private theorem conj_smul {V : Type*} [AddCommGroup V] [Module k V]
    (e : V ≃ₗ[k] V) (c : k) (A : Module.End k V) :
    e.conjRingEquiv (c • A) = c • e.conjRingEquiv A := by
  apply LinearMap.ext
  intro x
  change e (c • A (e.symm x)) = c • e (A (e.symm x))
  rw [map_smul]

private theorem conj_scaled {V : Type*} [AddCommGroup V] [Module k V]
    (e : V ≃ₗ[k] V) (A B C : Module.End k V) (v : k) (n : ℕ) (hn : n≤6) :
    e.conjRingEquiv (scaledJet A B C v n) =
      scaledJet (e.conjRingEquiv A) (e.conjRingEquiv B) (e.conjRingEquiv C) v n := by
  interval_cases n <;> simp only [scaledJet,triple,map_add,map_pow,map_one,conj_smul]

theorem normalization_square (u κ : k) (hω : u^2+u+1=0) (hnorm : κ*(u^2-u)=1) :
    3*κ^2+1=0 := by
  have hs : (u^2-u)^2 = -3 := by linear_combination (u^2-3*u+3)*hω
  have h : (κ*(u^2-u))^2=1 := by rw [hnorm,one_pow]
  rw [mul_pow,hs] at h
  linear_combination -h

/-- The same finite Gaussian basis simultaneously conjugates every operator
coefficient through order six. -/
theorem jet_conjugation (hp : 11 ≤ p) (κ u v : k) (hω : u^2+u+1=0) (hnorm : κ*(u^2-u)=1)
    (n : ℕ) (hn : n≤6) :
    let e := (stateBasis (by omega : 5≤p) u κ hω hnorm).equivFun
    e.conjRingEquiv (physicalJet v n) = jet κ u v n := by
  let e := (stateBasis (by omega : 5≤p) u κ hω hnorm).equivFun
  obtain ⟨hP,hB⟩ := polar_coordinates (by omega : 5≤p) u κ hω hnorm
  obtain ⟨hW,hD⟩ := polar_invert (p:=p) u κ hnorm
  have hi : u⁻¹ = u^2 := by
    apply inv_eq_of_mul_eq_one_left
    linear_combination (u-1)*hω
  have W : e.conjRingEquiv raise = rotated κ 1 := by
    rw [←hW,map_add]
    change e.conjRingEquiv (polarP u κ) + e.conjRingEquiv (polarB u κ) = rotated κ 1
    rw [hP,hB]
    simp [rotated]
  have D : e.conjRingEquiv (lower 1) = rotated κ u := by
    rw [←hD,map_add,conj_smul,conj_smul,hP,hB,rotated,hi]
  have C : e.conjRingEquiv (-(raise+lower 1)) = rotated κ u⁻¹ := by
    rw [map_neg,map_add,W,D]
    simp only [rotated,inv_inv,inv_one,one_smul]
    rw [hi,show u^2 = -1-u by linear_combination hω]
    module
  have hu : (20160:k) ≠ 0 := denominator_ne (k:=k) hp 20160 (by decide)
  change e.conjRingEquiv (physicalJet v n) = _
  rw [physicalJet,conj_smul,conj_scaled e _ _ _ _ n hn,W,D,C,scaled_agrees hp κ u v n hn,
    smul_smul,inv_mul_cancel₀ hu,one_smul]

omit hp' [Algebra (ZMod p) k] in
private theorem vector_eq (H : ℕ → Module.End k (ZMod p → k)) (w : ℕ → ZMod p → k)
    (ev : ℕ → k) (n : ℕ) :
    (∀ i, coefficientEquation H w ev n i) ↔
      (∑ j ∈ Finset.range (n+1), H j (w (n-j))) =
        ∑ j ∈ Finset.range (n+1), ev j • w (n-j) := by
  rw [funext_iff]
  simp only [coefficientEquation,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem transport_equations (hp : 11 ≤ p) (κ u v : k) (hω : u^2+u+1=0)
    (hnorm : κ*(u^2-u)=1) (w : ℕ → ZMod p → k) (ev : ℕ → k) (n : ℕ) (hn : n≤6) :
    let e := (stateBasis (by omega : 5≤p) u κ hω hnorm).equivFun
    (∀ i, coefficientEquation (physicalJet v) w ev n i) ↔
      ∀ i, coefficientEquation (jet κ u v) (fun m => e (w m)) ev n i := by
  let e := (stateBasis (by omega : 5≤p) u κ hω hnorm).equivFun
  have action (j : ℕ) (hj : j≤6) (x : ZMod p → k) :
      e (physicalJet v j x) = jet κ u v j (e x) := by
    rw [←jet_conjugation hp κ u v hω hnorm j hj]
    change e _ = e (physicalJet v j (e.symm (e x)))
    rw [e.symm_apply_apply]
  dsimp only
  rw [vector_eq,vector_eq,←e.injective.eq_iff,map_sum,map_sum]
  simp only [map_smul]
  have hleft : (∑ j ∈ Finset.range (n+1), e (physicalJet v j (w (n-j)))) =
      ∑ j ∈ Finset.range (n+1), jet κ u v j (e (w (n-j))) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact action j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hn) _
  rw [hleft]

/-- The exceptional scalar conditions for the normalized eigenpair are
proved in the original polynomial coordinates. -/
theorem physical_exceptions (hp : 11 ≤ p) (κ u : k) (hω : u^2+u+1=0)
    (hnorm : κ*(u^2-u)=1) (t : ZMod p) (w : ℕ → ZMod p → k) (ev : ℕ → k)
    (hw : w 0 = state u κ (middle p))
    (hc : ∀ j, 0<j → (stateBasis (by omega : 5≤p) u κ hω hnorm).equivFun (w j) (middle p)=0)
    (he : ∀ n, n≤6 → ∀ i,
      coefficientEquation (physicalJet ((1-2*algebraMap (ZMod p) k t)/6)) w ev n i) :
    (ev 2=0 ↔ Exceptional t) ∧ (Exceptional t → (ev 6=0 ↔ p=19)) := by
  let b := stateBasis (by omega : 5≤p) u κ hω hnorm
  let v : k := (1-2*algebraMap (ZMod p) k t)/6
  apply normalized_exceptions hp κ u hω (normalization_square u κ hω hnorm) t
    (fun n => b.equivFun (w n)) ev
  refine ⟨?_,hc,fun n hn => (transport_equations hp κ u v hω hnorm w ev n hn).mp (he n hn)⟩
  have hb : w 0 = b (middle p) := by rw [hw]; exact (stateBasis_apply _ _ _ _ _ _).symm
  change b.equivFun (w 0) = ray (middle p) 1
  rw [hb]
  funext i
  simp [Basis.equivFun_self,ray,eq_comm]

end Heisenberg.OperatorJet
