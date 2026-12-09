import Heisenberg.NineteenTransferData
import Heisenberg.NineteenTransferDifference
import Heisenberg.NineteenTransferSlice0
import Heisenberg.NineteenTransferSlice1
import Heisenberg.NineteenTransferSlice2
import Heisenberg.NineteenTransferSlice3
import Heisenberg.NineteenTransferSlice4

namespace Heisenberg.NineteenTransfer
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

def reord (s : Array Nat) (i : I) := Fin.ofNat' 38 (s.getD i.val 0)

def orderOK (r s : Array Nat) : Prop :=
  (∀ i : I, reord s (reord r i) = i) ∧ (∀ i : I, reord r (reord s i) = i)

instance (r s : Array Nat) : Decidable (orderOK r s) := inferInstanceAs (Decidable (_ ∧ _))

theorem row_order : orderOK rowOrder rowOrderInv := by decide
theorem col_order : orderOK colOrder colOrderInv := by decide

def index (s : Fin 2) (y : K) : I := Fin.ofNat' 38 (19*s.val+y.val)
def which (i : I) : K := Fin.ofNat' 19 i.val

theorem index_split : ∀ (s : Fin 2) (y : K),
    (index s y).val / 19 = s.val ∧ which (index s y) = y := by decide

def start (i j : I) := cell samples (i.val/19) (which i) j
def finish (i j : I) := cell samples (19+i.val/19) (which i) j
def lower (i j : I) := col (lowerRows.getD i.val 0) j
def ord (j : I) : Nat := exponents.getD j.val 0

theorem ord_le : ∀ j : I, ord j ≤ 19 := by decide

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumTo f n + f n

theorem sum_ord : sumTo (fun n => ord (Fin.ofNat' 38 n)) 38 = 431 := by decide

theorem lower_units : ∀ i : I, sumTo (digit (lower i i)) 19 %19 ≠ 0 := by decide

private def triangular (i j : I) : Bool :=
  if i<j then lower i j == 0 else
  if i=j then start (reord colOrder i) j == 1 else start (reord colOrder i) j == 0

private theorem triangular_test :
    scan (fun i => scan (triangular i) 38) 38 = true := by decide

theorem triangular_entries (i j : I) :
    (i<j → lower i j = 0) ∧ (i=j → start (reord colOrder i) j = 1) ∧
    (j<i → start (reord colOrder i) j = 0) := by
  have hi := scan_sound _ _ triangular_test i i.isLt
  have h := scan_sound (triangular i) 38 hi j j.isLt
  unfold triangular at h
  split at h
  · rename_i hlt
    exact ⟨fun _ => beq_iff_eq.mp h,fun e => False.elim ((Fin.ne_of_lt hlt) e),
      fun e => False.elim ((Nat.not_lt_of_ge (Nat.le_of_lt (show i.val < j.val from hlt))) e)⟩
  · rename_i hlt
    split at h
    · rename_i he
      exact ⟨fun e => False.elim (hlt e),fun _ => beq_iff_eq.mp h,
        fun e => False.elim ((Fin.ne_of_lt e) he.symm)⟩
    · exact ⟨fun e => False.elim (hlt e),fun e => by contradiction,fun _ => beq_iff_eq.mp h⟩

def closes (i j : I) : Bool :=
  closeCheck (finish (reord rowOrder i) j) (start (reord rowOrder i) j) (lower i j) (ord j)

private theorem closing_test : scan (fun i => scan (closes i) 38) 38 = true := by decide

theorem closing_congruence (i j : I) (z : K) :
    digit (finish (reord rowOrder i) j) z.val % 19 =
    (digit (start (reord rowOrder i) j) z.val + digit (differences (lower i j) (ord j)) z.val)%19 := by
  have hi := scan_sound _ _ closing_test i i.isLt
  have hj := scan_sound (closes i) 38 hi j j.isLt
  exact close_sound _ _ _ _ (narrow_trim _).1 (narrow_trim _).1 (narrow_trim _).1 (ord_le j) hj z

theorem all_slices (x : K) : sliceCheck samples x = true := by
  have h : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨
      x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 :=
    (by decide : ∀ a : K, a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨
      a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18) x
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sliceCheck0
  · exact sliceCheck1
  · exact sliceCheck2
  · exact sliceCheck3
  · exact sliceCheck4
  · exact sliceCheck5
  · exact sliceCheck6
  · exact sliceCheck7
  · exact sliceCheck8
  · exact sliceCheck9
  · exact sliceCheck10
  · exact sliceCheck11
  · exact sliceCheck12
  · exact sliceCheck13
  · exact sliceCheck14
  · exact sliceCheck15
  · exact sliceCheck16
  · exact sliceCheck17
  · exact sliceCheck18

end Heisenberg.NineteenTransfer
