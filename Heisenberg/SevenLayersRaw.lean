import Heisenberg.SevenLayersPacking

/-! Kernels for checking the four finite elimination certificates. This file
uses natural-number arithmetic only. The link to the integer graph operator is
proved in SevenLayersCheck. -/

namespace Heisenberg.Seven.Layers

open Packing

abbrev I := Fin 342
abbrev RawVertex := Fin 7 × Fin 7 × Fin 7

def rawCoord (i : I) : RawVertex :=
  (Fin.ofNat' 7 ((i.val+1)/49), Fin.ofNat' 7 (((i.val+1)/7)%7), Fin.ofNat' 7 ((i.val+1)%7))

def rawNum (v : RawVertex) : I :=
  Fin.ofNat' 342 (v.1.val*49+v.2.1.val*7+v.2.2.val-1)

abbrev Table := Array (Array Nat)

def tableRow (a : Table) (i : I) := (a.getD (i.val/18) #[]).getD (i.val%18) 0

structure Cert where
  row : Nat
  col : Nat
  rowInv : Nat
  colInv : Nat
  upper : Table
  lower : Table
  units : Nat
  sevens : Nat
  squares : Nat

def idx (s : Nat) (i : I) : I := Fin.ofNat' 342 ((s >>> (9*i.val)) &&& 511)

/-- Each row stores 342 residues in eighteen-bit fields, least significant
column first. The verification acts on the extracted entries themselves. -/
def entry (a : Table) (i j : I) : Nat :=
  digit (tableRow a i) j.val &&& 511

def diag (c : Cert) (j : I) : Nat :=
  if j.val < c.units then 1 else if j.val < c.units+c.sevens then 7
  else if j.val < c.units+c.sevens+c.squares then 49 else 0

def Perm (r s : Nat) : Prop :=
  (∀ i : I, idx s (idx r i) = i) ∧ (∀ j : I, idx r (idx s j) = j)

instance (r s : Nat) : Decidable (Perm r s) := inferInstanceAs (Decidable (_ ∧ _))

def value (c : Cert) (j : I) (v : RawVertex) : Nat :=
  if v = (0,0,0) then 0 else
    let i := idx c.colInv (rawNum v)
    if i<j then entry c.upper i j else if i=j then 1 else 0

def lower (c : Cert) (i j : I) : Nat :=
  if i<j then 0 else entry c.lower i j

def test (t : Fin 7) (c : Cert) (i j : I) : Bool :=
  let v := rawCoord (idx c.row i)
  let x := v.1
  let y := v.2.1
  let z := v.2.2
  let f := value c j
  (6*f v)%343 == (f (x+1,y,z) + f (x,y+1,z+x) + f (x+1,y+1,z+x+t) +
    f (x-1,y,z) + f (x,y-1,z-x) + f (x-1,y-1,z-x+1-t) + lower c i j * diag c j)%343

def columns (f : I → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f (Fin.ofNat' 342 n) && columns f n

theorem columns_sound (f : I → Bool) (n : Nat) (h : columns f n = true)
    (j : I) (hj : j.val < n) : f j = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hj)
  | succ n ih =>
    rw [columns,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with e|lt
    · subst n
      have he : Fin.ofNat' 342 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
      exact he ▸ h.1
    · exact ih h.2 lt

def permutationTest (r s : Nat) : Bool :=
  columns (fun i => (idx s (idx r i)).val == i.val) 342 &&
  columns (fun i => (idx r (idx s i)).val == i.val) 342

theorem permutation_ok (r s : Nat) (h : permutationTest r s = true) : Perm r s := by
  rw [permutationTest,Bool.and_eq_true] at h
  constructor
  · intro i
    exact Fin.ext (beq_iff_eq.mp (columns_sound _ _ h.1 i i.isLt))
  · intro i
    exact Fin.ext (beq_iff_eq.mp (columns_sound _ _ h.2 i i.isLt))

def unitTest (c : Cert) := columns (fun i => (entry c.lower i i)%7 != 0) 342

theorem unit_ok (c : Cert) (h : unitTest c = true) (i : I) : (entry c.lower i i)%7 ≠ 0 := by
  exact bne_iff_ne.mp (columns_sound _ _ h i i.isLt)

private def packed (c : Cert) (v : RawVertex) : Nat :=
  if v = (0,0,0) then 0 else
    let i := idx c.colInv (rawNum v)
    window (tableRow c.upper i) (i.val+1) 342 ||| point i.val

private theorem digit_packed (c : Cert) (v : RawVertex) (j : I) :
    digit (packed c v) j.val = value c j v := by
  unfold packed value
  split
  · simp [digit]
  · let i := idx c.colInv (rawNum v)
    change digit (window (tableRow c.upper i) (i.val+1) 342 ||| point i.val) j.val =
      if i<j then entry c.upper i j else if i=j then 1 else 0
    rw [digit_or,digit_window _ _ _ _ i.isLt,digit_point]
    by_cases h : i<j
    · have hi : i.val+1 ≤ j.val := h
      have hn : i.val ≠ j.val := Nat.ne_of_lt h
      simp [h,hi,j.isLt,hn,entry]
    · have hi : ¬i.val+1 ≤ j.val := h
      have he : i.val=j.val ↔ i=j := ⟨Fin.ext,fun eq => congrArg Fin.val eq⟩
      simp [h,hi,he]

private theorem small_packed (c : Cert) (v : RawVertex) : Small (packed c v) := by
  intro j
  by_cases hj : j < 342
  · rw [digit_packed c v ⟨j,hj⟩]
    unfold value
    split
    · decide
    · dsimp only
      split
      · exact Nat.and_le_right
      · split <;> decide
  · unfold packed
    split
    · simp [digit]
    · let i := idx c.colInv (rawNum v)
      change digit (window (tableRow c.upper i) (i.val+1) 342 ||| point i.val) j ≤ 511
      have he : i.val≠j := fun eq => hj (eq ▸ i.isLt)
      rw [digit_or,digit_window _ _ _ _ i.isLt,digit_point]
      simp [hj,he]

private def triangular (c : Cert) (i : I) : Nat :=
  window (tableRow c.lower i) 0 (i.val+1)

private theorem triangular_digit (c : Cert) (i j : I) :
    (digit (triangular c i) j.val &&& 511) = lower c i j := by
  rw [triangular,digit_window _ _ _ _ (Nat.zero_le _)]
  by_cases h : i<j
  · have h' : ¬j.val < i.val+1 := Nat.not_lt_of_ge (show i.val+1 ≤ j.val from h)
    simp [h',lower,h]
  · have h' : j.val < i.val+1 := Nat.lt_succ_of_le (Nat.le_of_not_gt (show ¬i.val < j.val from h))
    simp [h',lower,h,entry,Nat.and_assoc]

private def onePart (c : Cert) (i : I) := window (triangular c i) 0 c.units
private def sevenPart (c : Cert) (i : I) := window (triangular c i) c.units (c.units+c.sevens)
private def squarePart (c : Cert) (i : I) :=
  window (triangular c i) (c.units+c.sevens) (c.units+c.sevens+c.squares)

private theorem weight_digits (c : Cert) (i j : I) :
    digit (onePart c i) j.val + 7*digit (sevenPart c i) j.val +
      49*digit (squarePart c i) j.val = lower c i j * diag c j := by
  rw [onePart,sevenPart,squarePart,digit_window _ _ _ _ (Nat.zero_le _),
    digit_window _ _ _ _ (Nat.le_add_right _ _),digit_window _ _ _ _ (Nat.le_add_right _ _),
    triangular_digit]
  unfold diag
  by_cases h1 : j.val < c.units
  · have hn : ¬c.units ≤ j.val := by omega
    have hn' : ¬c.units+c.sevens ≤ j.val := by omega
    simp [h1,hn,hn']
  · have hy : c.units ≤ j.val := by omega
    by_cases h2 : j.val < c.units+c.sevens
    · have hn : ¬c.units+c.sevens ≤ j.val := by omega
      simp [h1,h2,hy,hn,Nat.mul_comm]
    · have hz : c.units + c.sevens ≤ j.val := by omega
      by_cases h3 : j.val < c.units+c.sevens+c.squares
      · simp [h1,h2,h3,hz,Nat.mul_comm]
      · simp [h1,h2,h3]

private def agrees (c : Cert) (i : I) (a b d e f g h : RawVertex) : Bool :=
  let L := 6*packed c a + offset
  let R := packed c b + packed c d + packed c e + packed c f + packed c g + packed c h +
    onePart c i + 7*sevenPart c i + 49*squarePart c i
  L == R + 343*correction L R

private theorem agrees_sound (c : Cert) (i j : I) (a b d e f g h : RawVertex)
    (hcheck : agrees c i a b d e f g h = true) :
    (6*value c j a)%343 = (value c j b + value c j d + value c j e + value c j f +
      value c j g + value c j h + lower c i j * diag c j)%343 := by
  let L := 6*packed c a + offset
  let R := packed c b + packed c d + packed c e + packed c f + packed c g + packed c h +
    onePart c i + 7*sevenPart c i + 49*squarePart c i
  have heq : L = R + 343*correction L R := beq_iff_eq.mp hcheck
  have hd := balance_digits (packed c a) (packed c b) (packed c d) (packed c e)
    (packed c f) (packed c g) (packed c h) (onePart c i) (sevenPart c i) (squarePart c i)
    (correction L R) (small_packed _ _) (small_packed _ _) (small_packed _ _)
    (small_packed _ _) (small_packed _ _) (small_packed _ _) (small_packed _ _)
    (small_window _ _ _ (Nat.zero_le _)) (small_window _ _ _ (Nat.le_add_right _ _))
    (small_window _ _ _ (Nat.le_add_right _ _)) (small_window _ _ _ (Nat.zero_le _))
    heq j.val j.isLt
  simp only [digit_packed] at hd
  have hw := weight_digits c i j
  omega

private def rowCheck (t : Fin 7) (c : Cert) (i : I) : Bool :=
  let v := rawCoord (idx c.row i)
  let x := v.1
  let y := v.2.1
  let z := v.2.2
  agrees c i v (x+1,y,z) (x,y+1,z+x) (x+1,y+1,z+x+t)
    (x-1,y,z) (x,y-1,z-x) (x-1,y-1,z-x+1-t)

def tableCheck (t : Fin 7) (c : Cert) : Bool := columns (rowCheck t c) 342

theorem test_of_table (t : Fin 7) (c : Cert) (h : tableCheck t c = true) (i j : I) :
    test t c i j = true := by
  have hi := columns_sound (rowCheck t c) 342 h i i.isLt
  unfold rowCheck at hi
  apply beq_iff_eq.mpr
  exact agrees_sound c i j _ _ _ _ _ _ _ hi

end Heisenberg.Seven.Layers
