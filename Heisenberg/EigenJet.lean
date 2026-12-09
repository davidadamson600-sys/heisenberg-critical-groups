import Heisenberg.OperatorJet
import Heisenberg.JetEquations

namespace Heisenberg.OperatorJet

open Heisenberg.NonlinearPerturbation Heisenberg.LadderPairing

variable {k : Type*} [Field k] {p : ℕ} [hp' : Fact p.Prime] [Algebra (ZMod p) k]

/-- Coefficients after centering the three arguments hUᵢ+vh², summing the
even exponentials, and dividing by h². -/
def jet (κ u v : k) : ℕ → Module.End k (ZMod p → k)
  | 0 => powerSum κ u 2
  | 1 => (2*v) • powerSum κ u 1
  | 2 => (3*v^2) • 1 + (1/12:k) • powerSum κ u 4
  | 3 => (v/3) • powerSum κ u 3
  | 4 => (v^2/2) • powerSum κ u 2 + (1/360:k) • powerSum κ u 6
  | 5 => (v^3/3) • powerSum κ u 1 + (v/60) • powerSum κ u 5
  | 6 => (v^4/4) • 1 + (v^2/24) • powerSum κ u 4 + (1/20160:k) • powerSum κ u 8
  | _ => 0

private theorem odd_middle (hp : 11 ≤ p) (κ u : k) (hu : u≠0) (m : ℕ)
    (hm : (m:ℤ)%2≠0) :
    powerSum κ u m (ray (middle p) 1) (middle p) = 0 := by
  have h := phase_support (p/2) κ (central p) 0 0 m (Or.inr (by omega))
  rw [unrotated_middle] at h
  rw [middle_entry hp κ u hu,h,mul_zero]

private theorem jet_three (hp : 11 ≤ p) (κ u v : k) (hω : u^2+u+1=0) :
    jet (p:=p) κ u v 3 = cubic κ v := by
  have k3 : (3:k) ≠ 0 := denominator_ne (k:=k) hp 3 (by decide)
  rw [jet,cubic_sum κ u hω,smul_smul,div_mul_cancel₀ _ k3,cubic]

def diagonalTwo (κ u v : k) (i : ZMod p) : k :=
  3*v^2 + powerSum κ u 4 (ray i 1) i / 12

theorem jet_two_diagonal (hp : 11 ≤ p) (κ u v : k) (hω : u^2+u+1=0)
    (f : ZMod p → k) (i : ZMod p) :
    jet κ u v 2 f i = diagonalTwo κ u v i * f i := by
  change 3*v^2 * f i + (1/12:k) * powerSum κ u 4 f i = _
  rw [fourth_action hp κ u hω f i,diagonalTwo]
  simp only [div_eq_mul_inv]
  ring

private theorem jet_four_middle (hp : 11 ≤ p) (κ u v : k) (hu : u≠0) (hκ : 3*κ^2+1=0) :
    jet κ u v 4 (ray (middle p) 1) (middle p) = 0 := by
  have h2 : finitePower (p/2) κ (central p) 2 0 = 0 := by
    rw [finitePower_eq (h:=by simp; omega)]
    have h := central_double (k:=k) hp
    norm_num [Perturbation.walk]
    linear_combination κ*h
  have h6 : finitePower (p/2) κ (central p) 6 0 = 0 := (finite_central_moments hp κ hκ).2.1
  change v^2/2 * powerSum κ u 2 (ray (middle p) 1) (middle p) +
      (1/360:k) * powerSum κ u 6 (ray (middle p) 1) (middle p) = 0
  rw [middle_entry hp κ u hu,middle_entry hp κ u hu,h2,h6]
  simp

private theorem jet_six_middle (hp : 11 ≤ p) (κ u v : k) (hu : u≠0) (hκ : 3*κ^2+1=0) :
    jet κ u v 6 (ray (middle p) 1) (middle p) + cubic κ v (correction p κ v) (middle p) =
    nextCoefficient p κ v := by
  change v^4/4 * ray (middle p) (1:k) (middle p) +
      v^2/24 * powerSum κ u 4 (ray (middle p) 1) (middle p) +
      (1/20160:k) * powerSum κ u 8 (ray (middle p) 1) (middle p) + _ = _
  rw [middle_entry hp κ u hu,middle_entry hp κ u hu,cubic_feedback hp κ v hκ,
    nextCoefficient,cubic_return_central hp κ v hκ]
  simp only [ray,if_pos rfl,ite_true,div_eq_mul_inv]
  ring

/-- The precise normalizations are imposed only on the eigenvector. -/
def Normalized (κ u v : k) (w : ℕ → ZMod p → k) (ev : ℕ → k) : Prop :=
  w 0 = ray (middle p) 1 ∧ (∀ j, 0<j → w j (middle p)=0) ∧
    ∀ n, n≤6 → ∀ i, coefficientEquation (jet κ u v) w ev n i

theorem normalized_exists (hp : 11 ≤ p) (κ u v : k) (hω : u^2+u+1=0)
    (hκ : 3*κ^2+1=0) : ∃ (w : ℕ → ZMod p → k) (ev : ℕ → k), Normalized κ u v w ev := by
  have hk : κ ≠ 0 := by rintro rfl; simp at hκ
  have hz := oscillator_zero_iff (p:=p) (by omega : 5≤p) hk
  have h0 (f : ZMod p → k) (i : ZMod p) : jet κ u v 0 f i = oscillatorValue κ i * f i := by
    rw [jet,quadratic_sum κ u hω]; rfl
  obtain ⟨w,ev,hw,hn,_,he⟩ := JetEquations.exists_jet (middle p) (oscillatorValue κ)
    ((hz _).mpr rfl) (fun i hi => mt (hz i).mp hi) (jet κ u v) h0 6
  exact ⟨w,ev,hw,hn,he⟩

/-- Every normalized eigenpair of the centered finite operator through degree
six has the same eigenvalue coefficients, including the cubic feedback. -/
theorem normalized_coefficients (hp : 11 ≤ p) (κ u v : k) (hω : u^2+u+1=0)
    (hκ : 3*κ^2+1=0) (w : ℕ → ZMod p → k) (ev : ℕ → k) (h : Normalized κ u v w ev) :
    ev 0=0 ∧ ev 1=0 ∧ ev 2=firstCoefficient p κ v ∧ ev 3=0 ∧ ev 4=0 ∧ ev 5=0 ∧
      ev 6=nextCoefficient p κ v := by
  obtain ⟨hw,hn,he⟩ := h
  have hk : κ ≠ 0 := by rintro rfl; simp at hκ
  have hu : u ≠ 0 := by rintro rfl; simp at hω
  have hz := oscillator_zero_iff (p:=p) (by omega : 5≤p) hk
  have hd : oscillatorValue κ (middle p) = 0 := (hz _).mpr rfl
  have h0 (f : ZMod p → k) (i : ZMod p) : jet κ u v 0 f i = oscillatorValue κ i * f i := by
    rw [jet,quadratic_sum κ u hω]; rfl
  have h1 : jet (p:=p) κ u v 1 = 0 := by rw [jet,linear_sum κ u hω,smul_zero]
  have wo : w 0 (middle p)=1 := by simp [hw,ray]
  have hl : ev 0=0 := by
    simpa [coefficientEquation,h0,hd,wo] using (he 0 (by decide) (middle p)).symm
  have he1 : ev 1=0 := by
    simpa [coefficientEquation,Finset.sum_range_succ,h0,h1,hd,hl,wo] using
      (he 1 (by decide) (middle p)).symm
  obtain ⟨e2,e3,e4,e5,e6⟩ := sixth_coefficient (middle p) (oscillatorValue κ)
    (diagonalTwo κ u v) hd (fun i hi => mt (hz i).mp hi) (jet κ u v) h0 h1
      (jet_two_diagonal hp κ u v hω) w ev hw hn hl he
  refine ⟨hl,he1,?_,?_,?_,?_,?_⟩
  · rw [e2,diagonalTwo,middle_entry hp κ u hu,firstCoefficient]
  · rw [e3,hw,jet]
    change (v/3)*powerSum κ u 3 (ray (middle p) 1) (middle p)=0
    rw [odd_middle hp κ u hu 3 (by decide),mul_zero]
  · rw [e4,hw,jet_four_middle hp κ u v hu hκ]
  · rw [e5,hw,jet,linear_sum κ u hω,smul_zero,zero_add]
    change (v/60)*powerSum κ u 5 (ray (middle p) 1) (middle p)=0
    rw [odd_middle hp κ u hu 5 (by decide),mul_zero]
  · rw [e6,hw,jet_three hp κ u v hω]
    exact jet_six_middle hp κ u v hu hκ

/-- Vanishing of the actual finite oscillator jet coefficients is detected in
the prime field. The second vanishing only occurs at p=19. -/
theorem normalized_exceptions (hp : 11 ≤ p) (κ u : k) (hω : u^2+u+1=0)
    (hκ : 3*κ^2+1=0) (t : ZMod p) (w : ℕ → ZMod p → k) (ev : ℕ → k)
    (h : Normalized κ u ((1-2*algebraMap (ZMod p) k t)/6) w ev) :
    (ev 2=0 ↔ Exceptional t) ∧ (Exceptional t → (ev 6=0 ↔ p=19)) := by
  obtain ⟨_,_,e2,_,_,_,e6⟩ := normalized_coefficients hp κ u _ hω hκ w ev h
  rw [e2,e6]
  exact coefficient_exceptions hp κ hκ t

end Heisenberg.OperatorJet
