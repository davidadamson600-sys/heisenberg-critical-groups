import Init

/-! Arithmetic of 19 consecutive coefficients of a central group-algebra
element. Each coefficient is stored in a separate 32-bit field of a natural
number. The following lemmas control every carry and borrow explicitly. -/
namespace Heisenberg.NineteenTransfer

abbrev K := Fin 19
abbrev I := Fin 38
abbrev radix : Nat := 4294967296
def base (i : Nat) := 2^(32*i)
def digit (x i : Nat) := (x / base i) % radix
def tail (x i : Nat) := x / base i

def fill (a : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => a + radix * fill a k

theorem digit_and (a b i : Nat) : digit (a &&& b) i = (digit a i &&& digit b i) := by
  change ((a &&& b) / 2^(32*i)) % 2^32 = _
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow]
  rfl

theorem digit_or (a b i : Nat) : digit (a ||| b) i = (digit a i ||| digit b i) := by
  change ((a ||| b) / 2^(32*i)) % 2^32 = _
  rw [Nat.or_div_two_pow, Nat.or_mod_two_pow]
  rfl

theorem digit_fill (a k i : Nat) (ha : a < radix) :
    digit (fill a k) i = if i < k then a else 0 := by
  induction k generalizing i with
  | zero => simp [fill,digit]
  | succ k ih =>
    cases i with
    | zero =>
      simp only [fill,digit,base,Nat.mul_zero,Nat.pow_zero,Nat.div_one,
        Nat.zero_lt_succ,if_true,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
    | succ i =>
      simp only [Nat.succ_lt_succ_iff]
      rw [← ih]
      unfold digit base
      rw [fill,Nat.mul_succ,Nat.pow_add,Nat.mul_comm (2^(32*i)),←Nat.div_div_eq_div_mul]
      have h : (a+radix*fill a k) / radix = fill a k := by unfold radix at *; omega
      rw [show (2:Nat)^32=radix by decide,h]

theorem digit_right (x k i : Nat) : digit (x / base k) i = digit x (k+i) := by
  unfold digit base
  rw [Nat.div_div_eq_div_mul,Nat.mul_add,Nat.pow_add]

theorem digit_left (x k i : Nat) : digit (x * base k) i =
    if k ≤ i then digit x (i-k) else 0 := by
  have pos (n : Nat) : 0 < base n := Nat.pow_pos (by decide)
  have mul (a b : Nat) : base (a+b) = base a * base b := by
    unfold base; rw [Nat.mul_add,Nat.pow_add]
  by_cases h : k≤i
  · rw [if_pos h]
    unfold digit
    rw [show base i = base k * base (i-k) by rw [←mul,Nat.add_sub_of_le h],
      ←Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (pos k)]
  · rw [if_neg h]
    unfold digit
    have hh : k = (k-i-1+1)+i := by omega
    have hk : base k = (base (k-i-1)*radix)*base i := by
      rw [←show base 1 = radix from rfl,←mul,←mul,←hh]
    rw [hk,←Nat.mul_assoc,Nat.mul_div_cancel _ (pos i),←Nat.mul_assoc,
      Nat.mul_mod_left]

def Bounded (x n : Nat) := ∀ j : K, digit x j.val ≤ n

def trim (x n : Nat) : Nat := x &&& fill n 19

theorem bound_trim (x n : Nat) (h : n < radix) : Bounded (trim x n) n := by
  intro j
  rw [trim,digit_and,digit_fill _ _ _ h,if_pos j.isLt]
  exact Nat.and_le_right

theorem high_trim (x n j : Nat) (h : n < radix) (hj : 19 ≤ j) :
    digit (trim x n) j = 0 := by
  rw [trim,digit_and,digit_fill _ _ _ h,if_neg (Nat.not_lt_of_ge hj),Nat.and_zero]

theorem digit_trim (x n j : Nat) (hn : n ≤ 31) (hj : j < 19)
    (hx : digit x j ≤ n) : digit (trim x 31) j = digit x j := by
  rw [trim,digit_and,digit_fill _ _ _ (by decide),if_pos hj]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n:=5) (by omega)

theorem digit_step (x i : Nat) :
    tail x i = digit x i + radix * tail x (i+1) := by
  unfold tail digit base
  rw [Nat.mul_succ,Nat.pow_add,←Nat.div_div_eq_div_mul]
  exact (Nat.mod_add_div _ _).symm

def rotate (x : Nat) (a : K) := (x * base a.val) ||| (x / base (19-a.val))

theorem digit_rotate (x : Nat) (a j : K) (hx : ∀ k : Nat, 19 ≤ k → digit x k = 0) :
    digit (rotate x a) j.val = digit x (j-a).val := by
  rw [rotate,digit_or,digit_right,digit_left]
  have hj := j.isLt
  have ha := a.isLt
  change _ = digit x ((19-a.val+j.val)%19)
  by_cases h : a.val ≤ j.val
  · have h1 : 19 ≤ 19-a.val+j.val := by omega
    rw [if_pos h,hx _ h1,Nat.or_zero,show (19-a.val+j.val)%19=j.val-a.val by omega]
  · rw [if_neg h,Nat.zero_or,Nat.mod_eq_of_lt (by omega : 19-a.val+j.val<19)]

def Narrow (x : Nat) := Bounded x 31 ∧ ∀ k : Nat, 19 ≤ k → digit x k = 0

theorem narrow_trim (x : Nat) : Narrow (trim x 31) :=
  ⟨bound_trim _ _ (by decide),fun k h => high_trim _ _ _ (by decide) h⟩

theorem bound_rot (x : Nat) (a : K) (hx : Narrow x) : Bounded (rotate x a) 31 := by
  intro j
  rw [digit_rotate _ _ _ hx.2]
  exact hx.1 _

def correction (left right n : Nat) := trim ((left-right)/19) n

set_option maxHeartbeats 1000000 in
theorem recurrence_digits (a b c d e f g q : Nat)
    (ha : Bounded a 31) (hb : Bounded b 31) (hc : Bounded c 31) (hd : Bounded d 31)
    (he : Bounded e 31) (hf : Bounded f 31) (hg : Bounded g 31) (hq : Bounded q 31)
    (h : 6*a + fill 190 19 = b+c+d+e+f+g + 19*q) (j : K) :
    (6*digit a j.val)%19 = (digit b j.val + digit c j.val + digit d j.val +
      digit e j.val + digit f j.val + digit g j.val)%19 := by
  let L := fun i => 6*tail a i + tail (fill 190 19) i
  let R := fun i => tail b i + tail c i + tail d i + tail e i + tail f i + tail g i + 19*tail q i
  have step (i : Nat) (hi : i<19) (hcur : L i = R i) :
      L (i+1) = R (i+1) ∧
      6*digit a i + 190 = digit b i + digit c i + digit d i + digit e i +
        digit f i + digit g i + 19*digit q i := by
    have hoff : digit (fill 190 19) i = 190 := by
      rw [digit_fill _ _ _ (by decide),if_pos hi]
    have ha' : digit a i ≤ 31 := ha ⟨i,hi⟩
    have hb' : digit b i ≤ 31 := hb ⟨i,hi⟩
    have hc' : digit c i ≤ 31 := hc ⟨i,hi⟩
    have hd' : digit d i ≤ 31 := hd ⟨i,hi⟩
    have he' : digit e i ≤ 31 := he ⟨i,hi⟩
    have hf' : digit f i ≤ 31 := hf ⟨i,hi⟩
    have hg' : digit g i ≤ 31 := hg ⟨i,hi⟩
    have hq' : digit q i ≤ 31 := hq ⟨i,hi⟩
    dsimp only [L,R] at hcur ⊢
    rw [digit_step a i,digit_step (fill 190 19) i,digit_step b i,digit_step c i,
      digit_step d i,digit_step e i,digit_step f i,digit_step g i,digit_step q i] at hcur
    unfold radix at hcur
    omega
  have agree (k : Nat) (hk : k ≤ 19) : L k = R k := by
    induction k with
    | zero => simpa [L,R,tail,base] using h
    | succ k ih => exact (step k hk (ih (Nat.le_of_succ_le hk))).1
  have hfinal := (step j.val j.isLt (agree j.val (Nat.le_of_lt j.isLt))).2
  omega

end Heisenberg.NineteenTransfer
