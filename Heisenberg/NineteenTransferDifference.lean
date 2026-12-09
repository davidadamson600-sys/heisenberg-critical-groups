import Heisenberg.NineteenTransferPacking

namespace Heisenberg.NineteenTransfer

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000

private theorem base_pos : 0 < base 19 := by decide

private theorem clip_eq (x : Nat) : x % base 19 = trim x (radix-1) := by
  unfold trim
  rw [show fill (radix-1) 19 = 2^(32*19)-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem clip_digit (x : Nat) (z : K) : digit (x % base 19) z.val = digit x z.val := by
  rw [clip_eq,trim,digit_and,digit_fill _ _ _ (by decide),if_pos z.isLt]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n:=32) (Nat.mod_lt _ (by decide))

private theorem high_small (x : Nat) (h : x < base 19) (k : Nat) (hk : 19 ≤ k) :
    digit x k = 0 := by
  have he : trim x (radix-1) = x := by rw [←clip_eq,Nat.mod_eq_of_lt h]
  exact he ▸ high_trim x (radix-1) k (by decide) hk

def growth (n : Nat) := 38 * 2^n

private theorem growth_le (n : Nat) (hn : n≤19) : growth n ≤ 19922944 := by
  have h : 2^n ≤ 2^19 := Nat.pow_le_pow_right (by decide) hn
  unfold growth
  omega

private def advanced (n x : Nat) : Nat :=
  rotate x 1 + fill (growth n) 19 + base 19 - x

/-- A guard field at position 19 prevents a negative unsigned subtraction.
The positive offset in each of the other fields is a multiple of 19. -/
private theorem advance_digit (n x : Nat) (hn : n < 19) (hx : x < base 19)
    (hb : Bounded x (growth n)) (j : K) :
    digit (advanced n x) j.val + digit x j.val = digit x (j-1).val + growth n := by
  let y := advanced n x
  let r := rotate x 1
  let a := fill (growth n) 19
  let L := fun i => tail y i + tail x i
  let R := fun i => tail r i + tail a i + tail (base 19) i
  have step (i : Nat) (hi : i<19) (hcur : L i = R i) :
      L (i+1) = R (i+1) ∧ digit y i + digit x i = digit r i + growth n := by
    have hlow := growth_le n (Nat.le_of_lt hn)
    have hinc : growth n < radix := by unfold radix; omega
    have ha : digit a i = growth n := by rw [show a = _ from rfl,digit_fill _ _ _ hinc,if_pos hi]
    have htop : digit (base 19) i = 0 := by
      have h := digit_left 1 19 i
      rw [Nat.one_mul,if_neg (Nat.not_le_of_gt hi)] at h
      exact h
    have hx' : digit x i ≤ growth n := hb ⟨i,hi⟩
    have hr' : digit r i ≤ growth n := by
      change digit (rotate x 1) (⟨i,hi⟩ : K).val ≤ growth n
      rw [digit_rotate _ _ _ (high_small x hx)]
      exact hb _
    have hy' : digit y i < 4294967296 := Nat.mod_lt _ (by decide)
    dsimp only [L,R] at hcur ⊢
    rw [digit_step y i,digit_step x i,digit_step r i,digit_step a i,digit_step (base 19) i] at hcur
    unfold radix at hcur
    omega
  have agree (k : Nat) (hk : k ≤ 19) : L k = R k := by
    induction k with
    | zero =>
      have hg : y + x = r + a + base 19 := by
        change r + a + base 19 - x + x = r + a + base 19
        exact Nat.sub_add_cancel (by omega)
      simpa [L,R,tail,base] using hg
    | succ k ih => exact (step k hk (ih (Nat.le_of_succ_le hk))).1
  have hz := (step j.val j.isLt (agree j.val (Nat.le_of_lt j.isLt))).2
  rw [←digit_rotate x 1 j (high_small x hx)]
  exact hz

def differences (x : Nat) : Nat → Nat
  | 0 => x % base 19
  | n+1 => advanced n (differences x n) % base 19

private theorem diff_lt (x n : Nat) : differences x n < base 19 := by
  cases n <;> rw [differences] <;> exact Nat.mod_lt _ base_pos

theorem diff_bound (x : Nat) (hx : Bounded x 31) (n : Nat) (hn : n ≤ 19) :
    Bounded (differences x n) (growth n) := by
  induction n with
  | zero =>
    intro j
    rw [differences,clip_digit]
    exact Nat.le_trans (hx j) (by decide)
  | succ n ih =>
    have hp := ih (Nat.le_of_succ_le hn)
    intro j
    rw [differences,clip_digit]
    have h := advance_digit n (differences x n) hn (diff_lt x n) hp j
    have hg : growth (n+1) = growth n * 2 := by rw [growth,growth,Nat.pow_succ,Nat.mul_assoc]
    have hh := hp (j-1)
    omega

theorem diff_succ (x : Nat) (hx : Bounded x 31) (n : Nat) (hn : n < 19) (j : K) :
    (digit (differences x (n+1)) j.val + digit (differences x n) j.val)%19 =
    digit (differences x n) (j-1).val % 19 := by
  rw [differences,clip_digit,advance_digit n _ hn (diff_lt _ _) (diff_bound x hx n (Nat.le_of_lt hn))]
  unfold growth
  omega

def closeCheck (u v b n : Nat) : Bool :=
  let L := u + fill 39845888 19
  let R := v + differences b n
  L == R + 19 * correction L R 4194303

theorem close_sound (u v b n : Nat) (hu : Bounded u 31) (hv : Bounded v 31)
    (hb : Bounded b 31) (hn : n≤19) (h : closeCheck u v b n = true) (j : K) :
    digit u j.val %19 = (digit v j.val + digit (differences b n) j.val)%19 := by
  let a := fill 39845888 19
  let w := differences b n
  let q := correction (u+a) (v+w) 4194303
  have eq : u+a = v+w+19*q := beq_iff_eq.mp h
  let L := fun i => tail u i + tail a i
  let R := fun i => tail v i + tail w i + 19*tail q i
  have step (i : Nat) (hi : i<19) (hcur : L i = R i) :
      L (i+1) = R (i+1) ∧
      digit u i + 39845888 = digit v i + digit w i + 19*digit q i := by
    have ha : digit a i = 39845888 := by
      unfold a; rw [digit_fill _ _ _ (by decide),if_pos hi]
    have hu' : digit u i ≤ 31 := hu ⟨i,hi⟩
    have hv' : digit v i ≤ 31 := hv ⟨i,hi⟩
    have hw' : digit w i ≤ 19922944 :=
      Nat.le_trans (diff_bound b hb n hn ⟨i,hi⟩) (growth_le n hn)
    have hq' : digit q i ≤ 4194303 := bound_trim _ _ (by decide) ⟨i,hi⟩
    dsimp only [L,R] at hcur ⊢
    rw [digit_step u i,digit_step a i,digit_step v i,digit_step w i,digit_step q i] at hcur
    unfold radix at hcur
    omega
  have agree (k : Nat) (hk : k ≤ 19) : L k = R k := by
    induction k with
    | zero => simpa [L,R,tail,base] using eq
    | succ k ih => exact (step k hk (ih (Nat.le_of_succ_le hk))).1
  have hfinal := (step j.val j.isLt (agree j.val (Nat.le_of_lt j.isLt))).2
  change digit u j.val % 19 = (digit v j.val + digit w j.val)%19
  omega

end Heisenberg.NineteenTransfer
