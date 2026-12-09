import Heisenberg.FilteredSymbol

namespace Heisenberg.AbelianPairing

open Symbol

variable {R : Type*} [Ring R] {a b z : Rˣ} {S : Set R}

theorem power_first {u : R} (h : Weight a b z S 1 (u-1)) (n : ℕ) :
    Weight a b z S 1 (u^n-1) := by
  induction n with
  | zero => simpa using (Weight.zero (a:=a) (b:=b) (z:=z) (S:=S) 1)
  | succ n ih =>
    convert Weight.add (Weight.mul ih (Weight.down h)) (Weight.add ih h) using 1
    rw [pow_succ]
    noncomm_ring

theorem power_second {u : R} (h : Weight a b z S 1 (u-1)) (n : ℕ) :
    Weight a b z S 2 (u^n-1 - n • (u-1)) := by
  induction n with
  | zero => simpa using (Weight.zero (a:=a) (b:=b) (z:=z) (S:=S) 2)
  | succ n ih =>
    convert Weight.add ih (Weight.mul (power_first h n) h) using 1
    rw [pow_succ,add_smul,one_smul]
    noncomm_ring

theorem power_central (n : ℕ) : Weight a b z S 2 ((z:R)^n-1) := by
  have h : Weight a b z S 2 ((z:R)-1) := Weight.center
  have hn := (filtered a b z S 2).nsmul_mem h n
  simpa using Weight.add (power_second (Weight.down h) n) hn

theorem inverse_first {u : Rˣ} (h0 : Weight a b z S 0 (↑u⁻¹:R))
    (h : Weight a b z S 1 ((u:R)-1)) : Weight a b z S 1 ((↑u⁻¹:R)-1) := by
  have hm := Weight.neg (Weight.mul h0 h)
  simpa [mul_sub] using hm

theorem inverse_second {u : Rˣ} {L : R} (h0 : Weight a b z S 0 (↑u⁻¹:R))
    (h : Weight a b z S 1 ((u:R)-1)) (hl : Weight a b z S 2 ((u:R)-1-L)) :
    Weight a b z S 2 ((↑u⁻¹:R)-1-(-L)) := by
  have hm := Weight.mul (inverse_first h0 h) h
  convert Weight.neg (Weight.add hm hl) using 1
  rw [sub_mul,mul_sub,Units.inv_mul,one_mul,mul_one]
  abel

theorem linear_word (a b z : Rˣ) (S : Set R) (x y c : ℕ) :
    Weight a b z S 2 ((z:R)^c * (b:R)^y * (a:R)^x - 1 -
      (x • ((a:R)-1) + y • ((b:R)-1))) := by
  let G := Subgroup.closure ({a,b,z} : Set Rˣ)
  have ha : a ∈ G := Subgroup.subset_closure (by simp)
  have hb : b ∈ G := Subgroup.subset_closure (by simp)
  have h₁ : Weight a b z S 1 ((a:R)-1) := Weight.first
  have h₂ : Weight a b z S 1 ((b:R)-1) := Weight.second
  have h₃ : Weight a b z S 0 ((b:R)^y * (a:R)^x) := by
    simpa only [Units.val_mul,Units.val_pow_eq_pow_val] using
      (Weight.group (a:=a) (b:=b) (z:=z) (S:=S) (G.mul_mem (G.pow_mem hb y) (G.pow_mem ha x)))
  have h := Weight.add (Weight.mul (power_central c) h₃)
    (Weight.add (Weight.mul (i:=1) (j:=1) (power_first h₂ y) (power_first h₁ x))
      (Weight.add (power_second h₁ x) (power_second h₂ y)))
  convert h using 1
  noncomm_ring

theorem multiple_second {u : R} {p : ℕ} (hp : u^p=1) (h : Weight a b z S 1 (u-1))
    {n : ℤ} (hn : (p:ℤ) ∣ n) : Weight a b z S 2 (n • (u-1)) := by
  have hm : Weight a b z S 2 ((p:ℤ) • (u-1)) := by
    simpa [hp] using Weight.neg (power_second h p)
  obtain ⟨k,rfl⟩ := hn
  rw [mul_comm,MulAction.mul_smul]
  exact (filtered a b z S 2).zsmul_mem hm k

end Heisenberg.AbelianPairing
