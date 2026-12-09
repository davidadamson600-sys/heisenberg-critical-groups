import Heisenberg.NonlinearPerturbation

namespace Heisenberg.JetEquations

open Heisenberg.NonlinearPerturbation

variable {k ι : Type*} [Field k]

/-- The known part of the next coefficient equation. Both sums use only
coefficients of the vector and eigenvalue through order n. -/
def residual (H : ℕ → Module.End k (ι → k)) (w : ℕ → ι → k) (ev : ℕ → k)
    (n : ℕ) (i : ι) : k :=
  (∑ j ∈ Finset.range (n+1), H (j+1) (w (n-j)) i) -
    ∑ j ∈ Finset.range n, ev (j+1) * w (n-j) i

private theorem residual_eq (D : ι → k) (H : ℕ → Module.End k (ι → k))
    (h0 : ∀ f i, H 0 f i = D i*f i) (w : ℕ → ι → k) (ev : ℕ → k) (he : ev 0=0)
    (n : ℕ) (i : ι) :
    coefficientEquation H w ev (n+1) i ↔
      D i * w (n+1) i + residual H w ev n i = ev (n+1) * w 0 i := by
  unfold coefficientEquation residual
  rw [Finset.sum_range_succ',Finset.sum_range_succ (f:=fun j => ev j * w (n+1-j) i),
    Finset.sum_range_succ' (f:=fun j => ev j * w (n+1-j) i)]
  simp only [h0,he,zero_mul,show ∀ j : ℕ, n+1-(j+1)=n-j from fun j => by omega,
    Nat.sub_zero,Nat.sub_self,add_zero]
  constructor <;> intro h <;> linear_combination h

private theorem update_preserves (H : ℕ → Module.End k (ι → k))
    (w w' : ℕ → ι → k) (ev ev' : ℕ → k) (n : ℕ)
    (hw : ∀ j, j ≤ n → w' j=w j) (hl : ∀ j, j ≤ n → ev' j=ev j)
    (i : ι) :
    coefficientEquation H w ev n i → coefficientEquation H w' ev' n i := by
  intro h
  unfold coefficientEquation at *
  refine Eq.trans ?_ (Eq.trans h ?_)
  · apply Finset.sum_congr rfl
    intro j _
    rw [hw (n-j) (by omega)]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [hw (n-j) (by omega),hl j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

private theorem update_residual (H : ℕ → Module.End k (ι → k))
    (w w' : ℕ → ι → k) (ev ev' : ℕ → k) (n : ℕ)
    (hw : ∀ j, j ≤ n → w' j=w j) (hl : ∀ j, j ≤ n → ev' j=ev j)
    (i : ι) : residual H w' ev' n i = residual H w ev n i := by
  unfold residual
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [hw (n-j) (by omega)]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [hw (n-j) (by omega),hl (j+1) (Finset.mem_range.mp hj)]

/-- The normalized eigenpair jet exists through any finite order. The recursion
uses only divisions by the nonzero gaps in the leading diagonal. -/
theorem exists_jet [DecidableEq ι] (o : ι) (D : ι → k) (hD : D o=0)
    (hg : ∀ i, i ≠ o → D i ≠ 0) (H : ℕ → Module.End k (ι → k))
    (h0 : ∀ f i, H 0 f i = D i*f i) (N : ℕ) :
    ∃ (w : ℕ → ι → k) (ev : ℕ → k), w 0 = (fun i => if i=o then 1 else 0) ∧
      (∀ j, 0<j → w j o=0) ∧ ev 0=0 ∧
      (∀ n, n≤N → ∀ i, coefficientEquation H w ev n i) := by
  induction N with
  | zero =>
    refine ⟨fun j i => if j=0 then (if i=o then 1 else 0) else 0,fun _ => 0,?_,?_,rfl,?_⟩
    · simp
    · intro j hj
      simp [hj.ne']
    · intro n hn i
      have hn' : n=0 := by omega
      by_cases hi : i=o <;> simp [coefficientEquation,hn',h0,hi,hD]
  | succ n ih =>
    obtain ⟨w,ev,hw,hn,hl,he⟩ := ih
    let r := residual H w ev n
    let w' : ℕ → ι → k := fun j => if j=n+1 then
      (fun i => if i=o then 0 else -(r i)/D i) else w j
    let ev' : ℕ → k := fun j => if j=n+1 then r o else ev j
    have hw' (j : ℕ) (hj : j≤n) : w' j=w j := if_neg (by omega)
    have hl' (j : ℕ) (hj : j≤n) : ev' j=ev j := if_neg (by omega)
    have hzero : ev' 0=0 := (hl' 0 (Nat.zero_le _)).trans hl
    refine ⟨w',ev',(hw' 0 (Nat.zero_le _)).trans hw,?_,hzero,?_⟩
    · intro j hj
      by_cases h : j=n+1 <;> simp [w',h,hn j hj]
    · intro m hm i
      rcases Nat.eq_or_lt_of_le hm with ht | ht
      · subst m
        rw [residual_eq D H h0 w' ev' hzero,update_residual H w w' ev ev' n hw' hl',
          hw' 0 (Nat.zero_le _),hw]
        change D i * w' (n+1) i + r i = ev' (n+1) * (if i=o then 1 else 0)
        by_cases hi : i=o
        · simp [w',ev',hi]
        · simp only [w',ev',if_pos rfl,if_neg hi,mul_zero]
          rw [mul_div_cancel₀ _ (hg i hi),neg_add_cancel]
      · have hmn := Nat.le_of_lt_succ ht
        exact update_preserves H w w' ev ev' m (fun j hj => hw' j (hj.trans hmn))
          (fun j hj => hl' j (hj.trans hmn)) i (he m hmn i)

end Heisenberg.JetEquations
