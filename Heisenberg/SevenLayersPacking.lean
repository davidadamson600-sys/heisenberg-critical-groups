import Init

/-!
A nine-bit residue is held in an eighteen-bit field. Integer multiplication
by the small constants in the Laplacian and the certificate stays strictly
below the field width. The lemma `balance_digits` proves this using integer
division, so a single kernel equality certifies an entire row.
-/
namespace Heisenberg.Seven.Layers.Packing

def digit (x i : Nat) : Nat := (x / 2^(18*i)) % 2^18

def fill (a k : Nat) := a * ((2^(18*k)-1)/262143)

private theorem fill_identity (a k : Nat) :
    fill a (k+1) = a + 262144 * fill a k := by
  have step : ∀ n : Nat, 2^(18*n) = 1 + 262143*((2^(18*n)-1)/262143) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.mul_succ,Nat.pow_add,show (2:Nat)^18=262144 by decide]
      omega
  unfold fill
  have hs : (2^(18*(k+1))-1)/262143 = 1 + 262144 * ((2^(18*k)-1)/262143) := by
    rw [Nat.mul_succ,Nat.pow_add,show (2:Nat)^18=262144 by decide]
    have := step k
    omega
  rw [hs,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm a]

def mask (k : Nat) : Nat := fill 511 k

def window (x lo hi : Nat) : Nat := x &&& (mask lo ^^^ mask hi)

def point (i : Nat) : Nat := fill 1 i ^^^ fill 1 (i+1)

theorem digit_and (a b i : Nat) : digit (a &&& b) i = (digit a i &&& digit b i) := by
  unfold digit
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem digit_or (a b i : Nat) : digit (a ||| b) i = (digit a i ||| digit b i) := by
  unfold digit
  rw [Nat.or_div_two_pow, Nat.or_mod_two_pow]

theorem digit_xor (a b i : Nat) : digit (a ^^^ b) i = (digit a i ^^^ digit b i) := by
  unfold digit
  rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow]

theorem digit_fill (a k i : Nat) (ha : a < 262144) :
    digit (fill a k) i = if i < k then a else 0 := by
  induction k generalizing i with
  | zero => simp [fill,digit]
  | succ k ih =>
    cases i with
    | zero =>
      simp only [fill_identity,digit,Nat.mul_zero,Nat.pow_zero,Nat.div_one,
        Nat.zero_lt_succ,if_true]
      change (a+262144*fill a k)%262144=a
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
    | succ i =>
      simp only [Nat.succ_lt_succ_iff]
      rw [← ih]
      unfold digit
      rw [fill_identity,Nat.mul_succ,Nat.pow_add,Nat.mul_comm (2^(18*i)),←Nat.div_div_eq_div_mul]
      have h : (a+262144*fill a k) / 262144 = fill a k := by omega
      rw [show (2:Nat)^18=262144 by decide,h]

theorem digit_window (x lo hi i : Nat) (h : lo ≤ hi) : digit (window x lo hi) i =
    if lo ≤ i ∧ i < hi then (digit x i &&& 511) else 0 := by
  unfold window mask
  rw [digit_and,digit_xor,digit_fill _ _ _ (by decide),digit_fill _ _ _ (by decide)]
  by_cases h1 : i < lo
  · simp [h1,Nat.lt_of_lt_of_le h1 h,Nat.not_le_of_lt h1]
  · simp [h1,Nat.le_of_not_gt h1]
    split <;> simp_all

theorem digit_point (k i : Nat) : digit (point k) i = if k = i then 1 else 0 := by
  unfold point
  rw [digit_xor,digit_fill _ _ _ (by decide),digit_fill _ _ _ (by decide)]
  by_cases h : k = i
  · subst k; simp
  · by_cases h' : i < k
    · simp [h,h',Nat.lt_succ_of_lt h']
    · have hn : ¬i<k+1 := by omega
      simp [h,h',hn]

def Small (x : Nat) : Prop := ∀ j : Nat, digit x j ≤ 511

theorem small_window (x lo hi : Nat) (h : lo ≤ hi) : Small (window x lo hi) := by
  intro j
  rw [digit_window _ _ _ _ h]
  split
  · exact Nat.and_le_right
  · decide

private def tail (x i : Nat) := x / 2^(18*i)

private theorem digit_step (x i : Nat) :
    tail x i = digit x i + 262144 * tail x (i+1) := by
  unfold tail digit
  rw [Nat.mul_succ,Nat.pow_add,←Nat.div_div_eq_div_mul]
  exact (Nat.mod_add_div _ _).symm

def offset := fill 27440 342

def correction (left right : Nat) := window ((left-right)/343) 0 342

set_option maxHeartbeats 1000000 in
theorem balance_digits (a b c d e f g u v w q : Nat)
    (ha : Small a) (hb : Small b) (hc : Small c) (hd : Small d)
    (he : Small e) (hf : Small f) (hg : Small g)
    (hu : Small u) (hv : Small v) (hw : Small w) (hq : Small q)
    (h : 6*a + offset = b+c+d+e+f+g + u + 7*v + 49*w + 343*q)
    (j : Nat) (hj : j < 342) :
    6*digit a j + 27440 = digit b j + digit c j + digit d j + digit e j +
      digit f j + digit g j + digit u j + 7*digit v j + 49*digit w j + 343*digit q j := by
  let L := fun i => 6*tail a i + tail offset i
  let R := fun i => tail b i + tail c i + tail d i + tail e i + tail f i + tail g i +
    tail u i + 7*tail v i + 49*tail w i + 343*tail q i
  have step (i : Nat) (hi : i<342) (hcur : L i = R i) :
      L (i+1) = R (i+1) ∧
      6*digit a i + 27440 = digit b i + digit c i + digit d i + digit e i +
        digit f i + digit g i + digit u i + 7*digit v i + 49*digit w i + 343*digit q i := by
    have hoff : digit offset i = 27440 := by
      rw [offset,digit_fill _ _ _ (by decide),if_pos hi]
    have ha' := ha i
    have hb' := hb i
    have hc' := hc i
    have hd' := hd i
    have he' := he i
    have hf' := hf i
    have hg' := hg i
    have hu' := hu i
    have hv' := hv i
    have hw' := hw i
    have hq' := hq i
    dsimp only [L,R] at hcur ⊢
    rw [digit_step a i,digit_step offset i,digit_step b i,digit_step c i,
      digit_step d i,digit_step e i,digit_step f i,digit_step g i,digit_step u i,
      digit_step v i,digit_step w i,digit_step q i] at hcur
    omega
  have agree (k : Nat) (hk : k ≤ 342) : L k = R k := by
    induction k with
    | zero => simpa [L,R,tail] using h
    | succ k ih => exact (step k hk (ih (Nat.le_of_succ_le hk))).1
  exact (step j hj (agree j (Nat.le_of_lt hj))).2

end Heisenberg.Seven.Layers.Packing
