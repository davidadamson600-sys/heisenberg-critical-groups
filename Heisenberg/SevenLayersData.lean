import Heisenberg.Seven
import Heisenberg.SevenLayersRaw
import Mathlib.Algebra.BigOperators.Fin

namespace Heisenberg.Seven.Layers

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

abbrev S := ZMod 343

def coord (i : I) : Vertex 7 := rawCoord i

private theorem coord_ne (i : I) : coord i ≠ origin 7 := by
  have h : columns (fun j => decide (coord j ≠ origin 7)) 342 = true := by decide
  exact of_decide_eq_true (columns_sound _ _ h i i.isLt)

def num (v : NonRoot 7) : I := rawNum v.val

def vertexEquiv : I ≃ NonRoot 7 where
  toFun i := ⟨coord i,coord_ne i⟩
  invFun := num
  left_inv i := by
    have h : columns (fun j => (rawNum (rawCoord j)).val == j.val) 342 = true := by decide
    exact Fin.ext (beq_iff_eq.mp (columns_sound _ _ h i i.isLt))
  right_inv := by decide

def U (c : Cert) : Matrix I I S := fun i j => if i < j then (entry c.upper i j : S)
  else if i=j then 1 else 0

def V (c : Cert) : Matrix I I S := fun i j => if i < j then 0 else (entry c.lower i j : S)

def potential (c : Cert) (j : I) (v : Vertex 7) : ℤ :=
  if h : v = origin 7 then 0 else
    let i := idx c.colInv (num ⟨v,h⟩)
    if i<j then (entry c.upper i j : ℤ) else if i=j then 1 else 0

def Local (t : ZMod 7) (c : Cert) (i j : I) : Prop :=
  ((sixTerm t (potential c j) (coord (idx c.row i)) : ℤ) : S) = V c i j * (diag c j : S)

instance (t : ZMod 7) (c : Cert) (i j : I) : Decidable (Local t c i j) :=
  inferInstanceAs (Decidable (_ = _))

def permutation (r s : Nat) (h : Perm r s) : I ≃ I where
  toFun := idx r
  invFun := idx s
  left_inv := h.1
  right_inv := h.2

end Heisenberg.Seven.Layers
