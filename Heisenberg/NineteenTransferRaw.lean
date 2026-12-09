import Heisenberg.NineteenTransferPacking

namespace Heisenberg.NineteenTransfer

/-- Each of the 38 columns has 19 central entries in consecutive 32-bit fields. -/
def col (row : Nat) (j : I) : Nat := trim (row >>> (608*j.val)) 31

abbrev Table := Array (Array Nat)

def cell (F : Table) (x : Nat) (y : K) (j : I) : Nat :=
  col ((F.getD x #[]).getD y.val 0) j

def translated (x : Nat) (a : K) := trim (rotate x a) 31

theorem translated_digit (x : Nat) (a z : K) (h : Narrow x) :
    digit (translated x a) z.val = digit x (z-a).val := by
  rw [translated,digit_trim _ 31 _ (Nat.le_refl _) z.isLt (bound_rot x a h z),
    digit_rotate _ _ _ h.2]

def scan {n : Nat} [NeZero n] (f : Fin n → Bool) : Nat → Bool
  | 0 => true
  | k+1 => f (Fin.ofNat' n k) && scan f k

theorem scan_sound {n : Nat} [NeZero n] (f : Fin n → Bool) (k : Nat) (h : scan f k = true)
    (j : Fin n) (hj : j.val < k) : f j = true := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ hj)
  | succ k ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with e|lt
    · subst k
      have he : Fin.ofNat' n j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
      exact he ▸ h.1
    · exact ih h.2 lt

private def checkEq (a b c d e f g : Nat) : Bool :=
  let L := 6*a + fill 190 19
  let R := b+c+d+e+f+g
  L == R + 19*correction L R 31

def stencil (F : Table) (x y : K) (j : I) : Bool :=
  checkEq (cell F (x.val+1) y j)
    (cell F (x.val+2) y j)
    (translated (cell F (x.val+2) (y+1) j) (x+4))
    (translated (cell F (x.val+1) (y+1) j) x)
    (translated (cell F (x.val+1) (y-1) j) (0-x))
    (cell F x.val y j)
    (translated (cell F x.val (y-1) j) (0-x+1-4))

def sliceCheck (F : Table) (x : K) : Bool :=
  scan (fun y => scan (stencil F x y) 38) 19

theorem stencil_sound (F : Table) (x : K) (h : sliceCheck F x = true) (y z : K) (j : I) :
    let val := fun i (a b : K) => digit (cell F i a j) b.val
    (6*val (x.val+1) y z)%19 =
      (val (x.val+2) y z + val (x.val+2) (y+1) (z-(x+4)) +
       val (x.val+1) (y+1) (z-x) + val (x.val+1) (y-1) (z-(0-x)) +
       val x.val y z + val x.val (y-1) (z-(0-x+1-4)))%19 := by
  have hy := scan_sound (fun w => scan (stencil F x w) 38) 19 h y y.isLt
  have hj := scan_sound (stencil F x y) 38 hy j j.isLt
  unfold stencil checkEq at hj
  have he := beq_iff_eq.mp hj
  have hc (a b) : Narrow (cell F a b j) := narrow_trim _
  have ht (a b d) : Bounded (translated (cell F a b j) d) 31 := (narrow_trim _).1
  have hs := recurrence_digits _ _ _ _ _ _ _ _
    (hc (x.val+1) y).1 (hc (x.val+2) y).1 (ht (x.val+2) (y+1) (x+4))
    (ht (x.val+1) (y+1) x) (ht (x.val+1) (y-1) (0-x))
    (hc x.val y).1 (ht x.val (y-1) (0-x+1-4))
    (bound_trim _ 31 (by decide)) he z
  simpa only [translated_digit _ _ _ (hc _ _)] using hs

end Heisenberg.NineteenTransfer
