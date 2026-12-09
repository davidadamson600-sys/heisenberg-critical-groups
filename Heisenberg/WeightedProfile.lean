import Heisenberg.WeightedElimination
import Heisenberg.BranchBounds
import Heisenberg.ResidueDiagonal
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin

namespace Heisenberg.WeightedElimination
open Finset

/-- The index 0 and the two strings of nonzero signed differences. -/
abbrev Axis (p : ℕ) := Option (Bool × Fin (p-1))

def lengthAt (p δ i : ℕ) :=
  (p - 1 - i) + if i < (p-1)/2 then min (i+1) δ else 0

def profile (p δ : ℕ) : Axis p → ℕ
  | none => p
  | some (_,i) => lengthAt p δ i.val

theorem profile_le (p δ : ℕ) (i : Axis p) : profile p δ i ≤ p := by
  rcases i with _|⟨_,i⟩
  · exact le_rfl
  · simp only [profile,lengthAt]
    split <;> omega

private theorem triangular (n : ℕ) :
    2 * (∑ i ∈ range n, (i+1)) = n * (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    ring

private theorem truncated (δ h : ℕ) (hd : 1 ≤ δ) (hh : δ-1 ≤ h) :
    2 * (∑ i ∈ range h, min (i+1) δ) + δ^2 = (2*h+1)*δ := by
  induction h,hh using Nat.le_induction with
  | base =>
    have he : (∑ i ∈ range (δ-1), min (i+1) δ) = ∑ i ∈ range (δ-1), (i+1) := by
      exact sum_congr rfl fun i hi => min_eq_left (by simp at hi; omega)
    rw [he,triangular]
    have h : δ-1+1=δ := by omega
    rw [h]
    nlinarith only [h]
  | succ h hh ih =>
    rw [sum_range_succ,min_eq_right (by omega : δ ≤ h+1)]
    nlinarith only [ih]

private theorem prefix_sum (n h δ : ℕ) (hle : h ≤ n) :
    (∑ i ∈ range n, if i < h then min (i+1) δ else 0) =
      ∑ i ∈ range h, min (i+1) δ := by
  rw [←sum_filter]
  congr 1
  ext i
  simp
  omega

theorem profile_sum (p δ : ℕ) (hp : 1 ≤ p) (ho : p%2=1) (hd : 1 ≤ δ)
    (hh : δ-1 ≤ (p-1)/2) :
    (∑ i, profile p δ i) + δ^2 = p^2 + p*δ := by
  have hbase : 2 * (∑ i ∈ range (p-1), (p-1-i)) = (p-1)*p := by
    have he : (∑ i ∈ range (p-1), (p-1-i)) = ∑ i ∈ range (p-1), (i+1) := by
      rw [← sum_range_reflect (fun i => i+1) (p-1)]
      exact sum_congr rfl fun i hi => by simp at hi; omega
    rw [he,triangular,Nat.sub_add_cancel hp]
  have hextra := truncated δ ((p-1)/2) hd hh
  rw [show 2*((p-1)/2)+1=p by omega] at hextra
  rw [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [profile,Fin.sum_univ_eq_sum_range]
  simp only [lengthAt,sum_add_distrib,
    prefix_sum _ _ δ (Nat.div_le_self (p-1) 2)]
  have h₁ : p-1+1=p := by omega
  nlinarith only [hbase,hextra,h₁]

variable {p : ℕ} [hp' : Fact p.Prime]

theorem predicted_sum (hp : 5 ≤ p) (t : ZMod p) :
    (∑ i, profile p (depth t-1) i) = m₁ t + m₂ t + m₃ p + 1 := by
  have ho : p%2=1 := by obtain ⟨k,hk⟩ := hp'.out.odd_of_ne_two (by omega); omega
  have hd : 1 ≤ depth t-1 := by unfold depth; split_ifs <;> omega
  have hh := ladder_in_range hp t
  have hs := profile_sum p (depth t-1) (by omega) ho hd (by omega)
  have hp2 : 25 ≤ p^2 := by nlinarith
  have hp_le : p+1 ≤ p^2 := by nlinarith
  by_cases he : Exceptional t
  · by_cases h19 : p=19
    · subst p
      simp [m₁,m₂,m₃,depth,he,topMultiplicity] at hs ⊢
      omega
    · simp only [m₁,m₂,m₃,depth,if_pos he,if_neg h19,show 4-1=3 from rfl] at hs ⊢
      unfold topMultiplicity
      split <;> omega
  · simp only [m₁,m₂,m₃,depth,if_neg he,show 2-1=1 from rfl] at hs ⊢
    unfold topMultiplicity
    split <;> omega

/-- Passing from a weighted reduction of the harmonic equation to the
first torsion count. The needed reduction is an explicit hypothesis. -/
theorem first_count_of_reduction {D : Type*} [CommRing D] [Finite D]
    (hp : 5 ≤ p) (t : ZMod p) (π : D)
    (hbase : Nat.card (Null π) = p) (hcard : Nat.card D = p^p) (hπ : π^p = 0)
    (A : Axis p → Axis p → D) (h : Controlled π (profile p (depth t-1)) A)
    (e : ResidueTransfer.Full t ≃ Kernel A) :
    Nat.card (Killed p (Primary p t)) = p^(m₁ t + m₂ t + m₃ p) := by
  have hp₀ := hp'.out.pos
  apply Nat.mul_right_cancel hp₀
  rw [ResidueTransfer.full_card hp t, Nat.card_congr e,
    kernel_card (show IsNilpotent π from ⟨p,hπ⟩) _ _ h, ←pow_succ, ←predicted_sum hp t,
    ←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ =>
    ResidueTransfer.cyclic_kernel_card hp₀ π hbase hcard hπ _ (profile_le _ _ i)

end Heisenberg.WeightedElimination
