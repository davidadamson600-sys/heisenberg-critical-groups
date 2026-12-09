import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Heisenberg.TruncatedBCH

open Finset

noncomputable section

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]

/-- Degree-nine truncated exponential; all denominators are actual ring
inverses, and the identities below require them to be units. -/
def exp9 (R : Type*) [CommRing R] {S : Type*} [Ring S] [Algebra R S] (X : S) : S :=
  ∑ i ∈ range 10, Ring.inverse (i.factorial:R) • X^i

private def terms (R : Type*) [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (A : S) (i : ℕ) : S := Ring.inverse (i.factorial:R) • A^i

private def eval9 (h : R) (f : ℕ → S) : S := ∑ i ∈ range 10, h^i • f i
private def conv (f g : ℕ → S) (n : ℕ) : S := ∑ i ∈ range (n+1), f i * g (n-i)
private def deriv (R : Type*) [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (f : ℕ → S) (n : ℕ) : S := ((n+1:ℕ):R) • f (n+1)
private def delay (f : ℕ → S) : ℕ → S
  | 0 => 0
  | i+1 => f i

private def stretch (g : ℕ → S) (i : ℕ) := if i%2=0 then g (i/2) else 0

private theorem unit_step (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (n : ℕ) (hn : n<9) : IsUnit ((n+1:ℕ):R) := by
  have h := hu (n+1) hn
  rw [Nat.factorial_succ,Nat.cast_mul] at h
  exact isUnit_of_mul_isUnit_left h

private theorem deriv_terms (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R)) (A : S)
    (n : ℕ) (hn : n<9) :
    deriv R (terms R A) n = A * terms R A n ∧
    deriv R (terms R A) n = terms R A n * A := by
  have hcoef : ((n+1:ℕ):R) * Ring.inverse ((n+1).factorial:R) =
      Ring.inverse (n.factorial:R) := by
    apply (hu n (by omega)).mul_left_cancel
    rw [←mul_assoc,mul_comm (n.factorial:R),← Nat.cast_mul,← Nat.factorial_succ,
      Ring.mul_inverse_cancel _ (hu _ hn),Ring.mul_inverse_cancel _ (hu _ (by omega))]
  unfold deriv terms
  rw [smul_smul,hcoef]
  constructor
  · rw [mul_smul_comm,pow_succ']
  · rw [smul_mul_assoc,pow_succ]

private theorem terms_zero (A : S) : terms R A 0 = 1 := by simp [terms]

private theorem deriv_conv (f g : ℕ → S) (n : ℕ) :
    deriv R (conv f g) n =
      conv (deriv R f) g n + conv f (deriv R g) n := by
  unfold deriv conv
  rw [Finset.smul_sum]
  have split (i : ℕ) (hi : i ∈ range (n+1+1)) :
      ((n+1:ℕ):R) • (f i * g (n+1-i)) =
      ((i:R) • f i) * g (n+1-i) + f i * (((n+1-i:ℕ):R) • g (n+1-i)) := by
    rw [smul_mul_assoc,mul_smul_comm,←add_smul,←Nat.cast_add,
      Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [sum_congr rfl split,sum_add_distrib]
  congr 1
  · rw [sum_range_succ']
    simp only [show ∀ i : ℕ, n+1-(i+1)=n-i from fun i => by omega,
      Nat.cast_zero,zero_smul,zero_mul,add_zero]
  · rw [sum_range_succ]
    simp only [Nat.sub_self,Nat.cast_zero,zero_smul,mul_zero,add_zero]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [show n+1-i=n-i+1 by omega]

private theorem derivative_product (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (A B : S) (n : ℕ) (hn : n<9) :
    let F := conv (terms R A) (terms R B)
    deriv R F n = A * F n + F n * B := by
  dsimp only
  rw [deriv_conv]
  unfold conv
  rw [mul_sum,sum_mul]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [(deriv_terms hu A i (by omega)).1,mul_assoc]
  · apply sum_congr rfl
    intro i _
    rw [(deriv_terms hu B (n-i) (by omega)).2,mul_assoc]

private theorem conv_zero (f g : ℕ → S) : conv f g 0 = f 0 * g 0 := by simp [conv]

private theorem ordered_commutator (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (A B : S) (c : R) (hc : A*B-B*A=c • (1:S))
    (n : ℕ) (hn : n≤9) :
    let F := conv (terms R A) (terms R B)
    F n*B-B*F n = c • delay F n := by
  let F := conv (terms R A) (terms R B)
  have eq (j : ℕ) (hj : j<9) : ((j+1:ℕ):R) • F (j+1) = A*F j + F j*B :=
    derivative_product hu A B j hj
  change F n*B-B*F n = c • delay F n
  induction n with
  | zero => simp [F,conv_zero,terms_zero,delay]
  | succ n ih =>
    have ih' := ih (by omega)
    have step : A*delay F n + delay F n*B = (n:R) • F n := by
      cases n with
      | zero => simp [delay]
      | succ j => exact (eq j (by omega)).symm
    have comm : (A*F n+F n*B)*B - B*(A*F n + F n*B) =
        A*(F n*B-B*F n) + (F n*B-B*F n)*B + c • F n := by
      have aux : c • F n = (A*B-B*A)*F n := by rw [hc,smul_mul_assoc,one_mul]
      rw [aux]
      simp only [mul_add,add_mul,mul_sub,sub_mul,mul_assoc]
      abel
    apply (unit_step hu n hn).smul_left_cancel.mp
    rw [delay,smul_sub,←smul_mul_assoc,←mul_smul_comm,eq n hn,comm,ih',
      mul_smul_comm,smul_mul_assoc,←smul_add,step,Nat.cast_add,Nat.cast_one]
    rw [add_smul,one_smul,smul_comm c (n:R)]

private theorem derivative_square (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (v : R) (n : ℕ) (hn : n<9) :
    let g := stretch (terms R (v • (1:S)))
    deriv R g n = (2*v) • delay g n := by
  cases n with
  | zero => simp [deriv,stretch,delay]
  | succ j =>
    dsimp only [deriv,delay,stretch]
    by_cases h : j % 2 = 0
    · rw [if_pos h,if_pos (by omega : (j+1+1)%2=0),show (j+1+1)/2=j/2+1 by omega]
      have hd := (deriv_terms hu (v • (1:S)) (j/2) (by omega)).1
      rw [deriv,smul_mul_assoc,one_mul] at hd
      have hm : ((j+1+1:ℕ):R) = 2*((j/2+1:ℕ):R) := by
        rw [show j+1+1=2*(j/2+1) by omega, Nat.cast_mul, Nat.cast_ofNat]
      rw [hm,mul_smul,hd,smul_smul]
    · simp [h,show (j+1+1)%2≠0 by omega]

private theorem conv_delay (f g : ℕ → S) (n : ℕ) :
    conv f (delay g) n = delay (conv f g) n := by
  cases n with
  | zero => simp [delay,conv_zero]
  | succ n =>
    rw [delay]
    unfold conv
    rw [sum_range_succ]
    simp only [Nat.sub_self,delay,mul_zero,add_zero]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [show n+1-i=n-i+1 by omega]

private theorem derivative_shifted (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (X : S) (v : R) (n : ℕ) (hn : n<9) :
    let G := conv (terms R X) (stretch (terms R (v • (1:S))))
    deriv R G n = X * G n + (2*v) • delay G n := by
  dsimp only
  rw [deriv_conv,←conv_delay]
  unfold conv
  rw [mul_sum,Finset.smul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [(deriv_terms hu X i (by omega)).1,mul_assoc]
  · apply sum_congr rfl
    intro i _
    rw [derivative_square hu v (n-i) (by omega),mul_smul_comm]

private theorem ordered_eq_shifted (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (A B : S) (v : R) (hc : A*B-B*A=(2*v) • (1:S)) (n : ℕ) (hn : n≤9) :
    conv (terms R A) (terms R B) n =
      conv (terms R (A+B)) (stretch (terms R (v • (1:S)))) n := by
  let F := conv (terms R A) (terms R B)
  let G := conv (terms R (A+B)) (stretch (terms R (v • (1:S))))
  change F n = G n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [F,G,conv_zero,stretch,terms_zero]
    | succ j =>
      have d : delay F j=delay G j := by
        cases j with
        | zero => rfl
        | succ i => exact ih i (by omega) (by omega)
      have e := ordered_commutator hu A B (2*v) hc j (by omega)
      change F j*B - B*F j=(2*v) • delay F j at e
      apply (unit_step hu j hn).smul_left_cancel.mp
      change deriv R F j = deriv R G j
      have f : deriv R F j = A*F j + F j*B := derivative_product hu A B j hn
      have g : deriv R G j = (A+B)*G j+(2*v) • delay G j :=
        derivative_shifted hu (A+B) v j hn
      rw [f,g,←d,←ih j (by omega) (by omega),←e,add_mul]
      abel

/-- Rearranging a square of coefficients into diagonals when the terms of
total degree ≥ N vanish. -/
theorem triangular {V : Type*} [AddCommMonoid V] (N : ℕ) (f : ℕ → ℕ → V) (hz : ∀ i j, N ≤ i+j → f i j=0) :
    (∑ i ∈ range N, ∑ j ∈ range N, f i j) =
      ∑ n ∈ range N, ∑ i ∈ range (n+1), f i (n-i) := by
  have row (i : ℕ) (hi : i ∈ range N) :
      (∑ j ∈ range N, f i j) = ∑ n ∈ range N, if i≤n then f i (n-i) else 0 := by
    have hlt := mem_range.mp hi
    let g := fun n : ℕ => if i≤n then f i (n-i) else 0
    have hg : (∑ n ∈ range i, g n) = 0 := by
      apply sum_eq_zero
      intro n hn
      exact if_neg (not_le_of_gt (mem_range.mp hn))
    have hs := sum_range_add g i (N-i)
    rw [Nat.add_sub_of_le hlt.le,hg,zero_add] at hs
    change _ = ∑ n ∈ range N, g n
    rw [hs]
    have he : (∑ j ∈ range (N-i), f i j) = ∑ j ∈ range N, f i j := by
      apply sum_subset (range_mono (Nat.sub_le _ _))
      intro j _ hj
      rw [mem_range] at hj
      exact hz _ _ (by omega)
    rw [←he]
    apply sum_congr rfl
    intro j _
    simp [g]
  rw [sum_congr rfl row,sum_comm]
  apply sum_congr rfl
  intro n hn
  have hl := mem_range.mp hn
  let g := fun i : ℕ => if i≤n then f i (n-i) else 0
  have he : (∑ i ∈ range (n+1), g i) = ∑ i ∈ range N, g i := by
    apply sum_subset (range_mono hl)
    intro i _ hi
    rw [mem_range] at hi
    exact if_neg (by omega)
  change (∑ i ∈ range N, g i) = _
  rw [←he]
  apply sum_congr rfl
  intro i hi
  exact if_pos (Nat.le_of_lt_succ (mem_range.mp hi))

private theorem eval_mul (h : R) (hh : h^10=0) (f g : ℕ → S) :
    eval9 h f * eval9 h g = eval9 h (conv f g) := by
  let F := fun i j : ℕ => (h^i • f i)*(h^j • g j)
  have tf (i j : ℕ) : F i j = h^(i+j) • (f i * g j) := by
    unfold F
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,pow_add]
  have hz (i j : ℕ) (hij : 10 ≤ i+j) : F i j = 0 := by
    rw [tf,pow_eq_zero_of_le hij hh,zero_smul]
  rw [eval9,eval9,eval9,sum_mul_sum,triangular 10 F hz]
  apply sum_congr rfl
  intro n _
  rw [conv,Finset.smul_sum]
  apply sum_congr rfl
  intro i hi
  rw [tf,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

private theorem eval_exp (h : R) (A : S) :
    exp9 R (h • A) = eval9 h (terms R A) := by
  unfold exp9 eval9
  apply sum_congr rfl
  intro i _
  rw [terms,smul_pow,smul_smul,smul_smul,mul_comm]

private theorem eval_stretch (h : R) (hh : h^10=0) (f : ℕ → S) :
    eval9 (h^2) f = eval9 h (stretch f) := by
  have z (i : ℕ) (hi : 5 ≤ i) : (h^2)^i = 0 := by
    rw [←pow_mul]
    exact pow_eq_zero_of_le (by omega) hh
  have he : (∑ i ∈ range 5, (h^2)^i • f i) = eval9 (h^2) f := by
    apply sum_subset (range_mono (by decide : 5 ≤ 10))
    intro i _ hi
    rw [mem_range] at hi
    rw [z i (by omega),zero_smul]
  rw [←he,eval9]
  norm_num [sum_range_succ,stretch,←pow_mul]

private theorem product_formula (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hh : h^10=0) (A B : S) (v : R) (hc : A*B-B*A=(2*v) • (1:S)) :
    exp9 R (h • A) * exp9 R (h • B) =
      exp9 R (h • (A+B)) * exp9 R ((h^2*v) • (1:S)) := by
  rw [mul_smul,eval_exp h A,eval_exp h B,eval_exp h (A+B),eval_exp (h^2) (v • (1:S)),
    eval_stretch h hh,eval_mul h hh,eval_mul h hh]
  unfold eval9
  apply sum_congr rfl
  intro n hn
  rw [ordered_eq_shifted hu A B v hc n (Nat.le_of_lt_succ (mem_range.mp hn))]

theorem exp9_zero (R : Type*) [CommRing R] {S : Type*} [Ring S] [Algebra R S] :
    exp9 R (0:S) = 1 := by
  rw [exp9,sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [zero_pow hi,smul_zero]
  · simp

theorem add_commuting (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hh : h^10=0) (A B : S) (hc : Commute A B) :
    exp9 R (h • A) * exp9 R (h • B) = exp9 R (h • (A+B)) := by
  have hcomm : A*B-B*A=(2*(0:R)) • (1:S) := by rw [hc.eq,sub_self,mul_zero,zero_smul]
  simpa only [mul_zero,zero_smul,exp9_zero,mul_one] using product_formula hu h hh A B 0 hcomm

private theorem scalar_commute (A : S) (a : R) : Commute A (a • (1:S)) := by
  show A * (a • (1:S)) = (a • (1:S)) * A
  rw [mul_smul_comm,smul_mul_assoc,mul_one,one_mul]

/-- Baker–Campbell–Hausdorff for a central commutator in any R-algebra,
truncated at degree nine. No characteristic-zero extension is required. -/
theorem bch (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hh : h^10=0) (A B : S) (v : R) (hc : A*B-B*A=(2*v) • (1:S)) :
    exp9 R (h • A) * exp9 R (h • B) = exp9 R (h • (A+B) + (h^2*v) • (1:S)) := by
  have e := add_commuting hu h hh (A+B) ((h*v) • (1:S)) (scalar_commute _ _)
  rw [smul_add h (A+B) ((h*v) • (1:S))] at e
  simp only [smul_smul,←mul_assoc,←pow_two] at e
  exact (product_formula hu h hh A B v hc).trans e

theorem exp9_scalar (a : R) : exp9 R (a • (1:S)) = exp9 R a • (1:S) := by
  unfold exp9
  rw [Finset.sum_smul]
  apply sum_congr rfl
  intro i _
  rw [smul_pow,one_pow,smul_smul,smul_eq_mul]

/-- Weyl commutation for the truncated exponentials of a differential
operator and a multiplication operator with unit commutator. -/
theorem weyl (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hh : h^10=0) (A B : S) (hc : A*B-B*A=1) :
    exp9 R (h • A) * exp9 R (h • B) =
      exp9 R (h^2) • (exp9 R (h • B) * exp9 R (h • A)) := by
  let v := Ring.inverse (2:R)
  have hv : 2*v=1 := Ring.mul_inverse_cancel _ (by simpa using unit_step hu 1 (by decide))
  have hc' : A*B-B*A=(2*v) • (1:S) := by rw [hc,hv,one_smul]
  have hc'' : B*A-A*B=(2*(-v)) • (1:S) := by
    rw [mul_neg,hv,neg_smul,one_smul,←hc,neg_sub]
  rw [bch hu h hh A B v hc',bch hu h hh B A (-v) hc'']
  let X := B+A+(h*(-v)) • (1:S)
  have hx : h • X = h • (B+A) + (h^2*(-v)) • (1:S) := by
    unfold X
    rw [smul_add,smul_smul,←mul_assoc,←pow_two]
  have hy : h • (X+h • (1:S)) = h • (A+B) + (h^2*v) • (1:S) := by
    have e : h*(-v)+h=h*v := by
      calc
        _ = h*(-v+1) := by ring
        _ = _ := by rw [show -v+1=v by rw [←hv];ring]
    unfold X
    rw [add_assoc,←add_smul,e,add_comm B A,smul_add,smul_smul,←mul_assoc,←pow_two]
  have rearrange := add_commuting hu h hh X (h • (1:S)) (scalar_commute _ _)
  rw [hx,hy,smul_smul,←pow_two,exp9_scalar,mul_smul_comm,mul_one] at rearrange
  exact rearrange.symm

theorem exp9_neg_inverse (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hh : h^10=0) (A : S) :
    exp9 R (h • A) * exp9 R (-(h • A)) = 1 := by
  have hc : Commute A (-A) := by show A*(-A)=(-A)*A; rw [mul_neg,neg_mul]
  simpa only [smul_neg,add_neg_cancel,smul_zero,exp9_zero] using add_commuting hu h hh A (-A) hc

def expUnit (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hh : h^10=0) (A : S) : Sˣ where
  val := exp9 R (h • A)
  inv := exp9 R (-(h • A))
  val_inv := exp9_neg_inverse hu h hh A
  inv_val := by simpa only [smul_neg,neg_neg] using exp9_neg_inverse hu h hh (-A)

theorem exp_intertwines (R : Type*) [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (A B Q : S) (he : A*Q=Q*B) : exp9 R A * Q = Q * exp9 R B := by
  have hp (i : ℕ) : A^i * Q = Q * B^i := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,mul_assoc,he,←mul_assoc,ih,mul_assoc,←pow_succ]
  rw [exp9,exp9,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_mul_assoc,mul_smul_comm,hp]

private theorem commutator_power (A B : S) (c : R) (hc : A*B-B*A=c • (1:S)) (n : ℕ) :
    A^(n+1)*B - B*A^(n+1) = (((n+1:ℕ):R)*c) • A^n := by
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    have aux : A^(n+1+1)*B - B*A^(n+1+1) =
        A*(A^(n+1)*B-B*A^(n+1)) + (A*B-B*A)*A^(n+1) := by
      rw [pow_succ' A (n+1)]
      simp only [mul_sub,sub_mul,mul_assoc]
      abel
    rw [aux,ih,hc,mul_smul_comm,smul_mul_assoc,one_mul,←pow_succ',←add_smul,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    congr 1
    push_cast
    ring

private theorem commutator_term (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (A B : S) (c : R) (hc : A*B-B*A=c • (1:S)) (n : ℕ) (hn : n<9) :
    terms R A (n+1)*B-B*terms R A (n+1) = c • terms R A n := by
  have hi : ((n+1:ℕ):R)*Ring.inverse ((n+1).factorial:R) =
      Ring.inverse (n.factorial:R) := by
    apply (hu n (by omega)).mul_left_cancel
    rw [←mul_assoc,mul_comm (n.factorial:R),← Nat.cast_mul,← Nat.factorial_succ,
      Ring.mul_inverse_cancel _ (hu _ hn),Ring.mul_inverse_cancel _ (hu _ (by omega))]
  unfold terms
  rw [smul_mul_assoc,mul_smul_comm,←smul_sub,commutator_power A B c hc,smul_smul,smul_smul,←hi]
  congr 1
  ring

/-- Conjugating a generator by a truncated exponential translates it by
the central commutator. This also holds on nonreduced coefficient rings. -/
theorem shear (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hh : h^10=0) (A B : S) (c : R) (hc : A*B-B*A=c • (1:S)) :
    exp9 R (h • A)*B = (B+(h*c) • (1:S))*exp9 R (h • A) := by
  rw [eval_exp,add_mul,smul_mul_assoc,one_mul,←sub_eq_iff_eq_add']
  unfold eval9
  rw [sum_mul,mul_sum,←sum_sub_distrib,sum_range_succ',sum_range_succ (fun i => h^i • terms R A i) 9]
  have htop : (h*c) • (h^9 • terms R A 9) = 0 := by
    rw [smul_smul,show h*c*h^9=h^10*c by ring,hh,zero_mul,zero_smul]
  rw [smul_add,htop,add_zero,pow_zero,one_smul,terms_zero,one_mul,mul_one,sub_self,add_zero,
    Finset.smul_sum]
  apply sum_congr rfl
  intro i hi
  rw [smul_mul_assoc,mul_smul_comm,←smul_sub,commutator_term hu A B c hc i (mem_range.mp hi),
    smul_smul,smul_smul]
  congr 1
  ring

end

end Heisenberg.TruncatedBCH
