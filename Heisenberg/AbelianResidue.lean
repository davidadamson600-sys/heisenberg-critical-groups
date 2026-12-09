import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Heisenberg.AbelianPairing

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]

/-- The value in a characteristic-zero field is rational and p-integral,
and its image in the residue field is exactly the prescribed element.
This version clears denominators in ℤ and needs no choice of completion. -/
def Reduces (x : K) (a : ZMod p) : Prop :=
  ∃ n c : ℤ, (n : ZMod p) ≠ 0 ∧ (n:K)*x = (c:K) ∧ (n:ZMod p)*a = (c:ZMod p)

theorem Reduces.unique {x : K} {a b : ZMod p} (ha : Reduces x a) (hb : Reduces x b) : a=b := by
  obtain ⟨n,c,hn,hx,ha⟩ := ha
  obtain ⟨m,d,hm,hy,hb⟩ := hb
  have hz : m*c = n*d := by
    apply Int.cast_injective (α := K)
    rw [Int.cast_mul,Int.cast_mul,←hx,←hy]
    ring
  apply mul_left_cancel₀ (mul_ne_zero hm hn)
  calc
    _ = (↑(m*c) : ZMod p) := by rw [Int.cast_mul,←ha,mul_assoc]
    _ = (↑(n*d) : ZMod p) := by rw [hz]
    _ = _ := by rw [Int.cast_mul,←hb]; ring

omit [CharZero K] in
theorem Reduces.int (n : ℤ) : Reduces (n:K) (n:ZMod p) :=
  ⟨1,n,by simp,by simp,by simp⟩

omit [CharZero K] in
theorem Reduces.zero : Reduces (0:K) (0:ZMod p) := by
  simpa using (Reduces.int (K:=K) (p:=p) 0)

omit [CharZero K] in
theorem Reduces.add {x y : K} {a b : ZMod p} (h : Reduces x a) (g : Reduces y b) :
    Reduces (x+y) (a+b) := by
  obtain ⟨n,c,hn,hx,ha⟩ := h
  obtain ⟨m,d,hm,hy,hb⟩ := g
  refine ⟨n*m,m*c+n*d,by simpa using mul_ne_zero hn hm,?_,?_⟩
  · rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_mul,←hx,←hy]; ring
  · rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_mul,←ha,←hb]; ring

omit [CharZero K] in
theorem Reduces.mul {x y : K} {a b : ZMod p} (h : Reduces x a) (g : Reduces y b) :
    Reduces (x*y) (a*b) := by
  obtain ⟨n,c,hn,hx,ha⟩ := h
  obtain ⟨m,d,hm,hy,hb⟩ := g
  refine ⟨n*m,c*d,by simpa using mul_ne_zero hn hm,?_,?_⟩
  · rw [Int.cast_mul,Int.cast_mul,←hx,←hy]; ring
  · rw [Int.cast_mul,Int.cast_mul,←ha,←hb]; ring

omit [CharZero K] in
theorem Reduces.sum {ι : Type*} (s : Finset ι) {f : ι → K} {a : ι → ZMod p}
    (h : ∀ i ∈ s, Reduces (f i) (a i)) : Reduces (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Reduces.zero (p:=p) (K:=K))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [CharZero K] in
theorem Reduces.neg {x : K} {a : ZMod p} (h : Reduces x a) : Reduces (-x) (-a) := by
  obtain ⟨n,c,hn,hx,ha⟩ := h
  exact ⟨n,-c,hn,by rw [mul_neg,hx,Int.cast_neg], by rw [mul_neg,ha,Int.cast_neg]⟩

omit [CharZero K] in
theorem Reduces.unscale {n : ℤ} (hn : (n:ZMod p)≠0) {x : K} {a : ZMod p}
    (h : Reduces ((n:K)*x) a) : Reduces x (a/(n:ZMod p)) := by
  obtain ⟨m,c,hm,hx,ha⟩ := h
  refine ⟨m*n,c,by simpa using mul_ne_zero hm hn,?_,?_⟩
  · rw [Int.cast_mul,mul_assoc,hx]
  · rw [Int.cast_mul,mul_assoc,mul_div_cancel₀ _ hn,ha]

/-- Dividing a quantity with zero residue by p leaves a p-integral value. -/
theorem Reduces.div_prime {x : K} (h : Reduces ((p:K)*x) (0:ZMod p)) :
    ∃ a : ZMod p, Reduces x a := by
  obtain ⟨n,c,hn,hx,hc⟩ := h
  obtain ⟨b,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp (by simpa using hc.symm)
  refine ⟨(b:ZMod p)/n,n,b,hn,?_,mul_div_cancel₀ _ hn⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p:K)≠0)
  rw [Int.cast_mul,Int.cast_natCast] at hx
  rw [←hx]
  ring

omit [CharZero K] in
/-- A single integer prime to p clears a finite family of p-integral values. -/
theorem common_denominator {α : Type*} [Fintype α] (F : α → K)
    (h : ∀ a, ∃ b : ZMod p, Reduces (F a) b) :
    ∃ n : ℤ, (n:ZMod p)≠0 ∧ ∀ a, ∃ c : ℤ, (n:K)*F a=(c:K) := by
  classical
  have hex (a : α) : ∃ n c : ℤ, (n:ZMod p)≠0 ∧ (n:K)*F a=(c:K) := by
    obtain ⟨_,n,c,hn,hc,_⟩ := h a
    exact ⟨n,c,hn,hc⟩
  choose d c hd hc using hex
  refine ⟨∏ a, d a,?_,?_⟩
  · rw [Int.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun a _ => hd a)
  intro a
  let k := ∏ i ∈ Finset.univ.erase a, d i
  have hk : k*d a=∏ i, d i := Finset.prod_erase_mul _ _ (Finset.mem_univ a)
  exact ⟨k*c a,by rw [←hk,Int.cast_mul,Int.cast_mul,mul_assoc,hc]⟩

end Heisenberg.AbelianPairing
