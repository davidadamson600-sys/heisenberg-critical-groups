import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic.Ring

namespace Heisenberg.Lattice

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Away (o : V) := {v : V // v ≠ o}

/-- Total coefficient in the integral vertex lattice. -/
def total : (V → ℤ) →ₗ[ℤ] ℤ where
  toFun x := ∑ v, x v
  map_add' x y := Finset.sum_add_distrib
  map_smul' n x := by simp [Finset.mul_sum]

abbrev DivZero (V : Type*) [Fintype V] := LinearMap.ker (total (V := V))

theorem sum_at_root (o : V) (x : V → ℤ) : ∑ v, x v = x o + ∑ i : Away o, x i.val := by
  rw [← (Equiv.optionSubtypeNe o).sum_comp x, Fintype.sum_option]
  simp

def balance (o : V) (x : Away o → ℤ) (v : V) : ℤ :=
  if h : v = o then -(∑ i, x i) else x ⟨v,h⟩

@[simp] theorem balance_root (o : V) (x : Away o → ℤ) : balance o x o = -∑ i, x i :=
  dif_pos rfl

@[simp] theorem balance_other (o : V) (x : Away o → ℤ) (i : Away o) :
    balance o x i.val = x i := dif_neg i.property

/-- The non-root coefficients give integral coordinates on degree-zero divisors. -/
def divisorCoords (o : V) : DivZero V ≃ₗ[ℤ] (Away o → ℤ) where
  toFun x i := x.val i.val
  invFun x := ⟨balance o x, by
    change ∑ v, balance o x v = 0
    rw [sum_at_root o]
    simp⟩
  left_inv x := by
    apply Subtype.ext
    funext v
    by_cases h : v = o
    · subst v
      have ht : ∑ v, x.val v = 0 := x.property
      rw [sum_at_root o] at ht
      change balance o (fun i => x.val i.val) o = x.val o
      rw [balance_root]
      omega
    · simp [balance, h]
  right_inv x := by funext i; simp [balance, i.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pin (o : V) : (V → ℤ) →ₗ[ℤ] (Away o → ℤ) where
  toFun x i := x i.val - x o
  map_add' x y := by ext i; simp; abel
  map_smul' n x := by ext i; simp [mul_sub]

/-- Extends coordinates with coefficient zero at the deleted vertex. -/
def zeroExtend (o : V) (x : Away o → ℤ) (v : V) : ℤ :=
  if h : v = o then 0 else x ⟨v,h⟩

omit [Fintype V] in
theorem pin_onto (o : V) : Function.Surjective (pin o) := by
  intro x
  refine ⟨zeroExtend o x, ?_⟩
  funext i
  simp [pin, zeroExtend, i.property]

omit [Fintype V] in
theorem pin_ker_iff_constant (o : V) (x : V → ℤ) :
    x ∈ LinearMap.ker (pin o) ↔ ∀ v, x v = x o := by
  constructor
  · intro h v
    by_cases hv : v = o
    · rw [hv]
    · exact sub_eq_zero.mp (congrFun (show pin o x = 0 from h) ⟨v,hv⟩)
  · intro h
    change pin o x = 0
    ext i
    simp [pin, h i.val]

omit [Fintype V] in
@[simp] theorem zeroExtend_other (o : V) (x : Away o → ℤ) (i : Away o) :
    zeroExtend o x i.val = x i := dif_neg i.property

omit [Fintype V] in
@[simp] theorem zeroExtend_root (o : V) (x : Away o → ℤ) : zeroExtend o x o = 0 := dif_pos rfl

/-- Integral coordinates on the coefficient lattice modulo constant vectors. -/
noncomputable def potentialCoords (o : V) :
    ((V → ℤ) ⧸ LinearMap.ker (pin o)) ≃ₗ[ℤ] (Away o → ℤ) :=
  (pin o).quotKerEquivOfSurjective (pin_onto o)

/-- The two integral coordinate identifications are dual under the coefficient dot product. -/
theorem integral_duality (o : V) (x : V → ℤ) (d : DivZero V) :
    (∑ v, x v * d.val v) = ∑ i : Away o, pin o x i * divisorCoords o d i := by
  have ht : ∑ v, d.val v = 0 := d.property
  rw [sum_at_root o] at ht
  rw [sum_at_root o]
  change _ = ∑ i : Away o, (x i.val - x o) * d.val i.val
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hd : d.val o = -(∑ i : Away o, d.val i.val) := by omega
  rw [hd]
  ring

/-- On representatives pinned to zero at the root, the original matrix acts
in the non-root coordinates by deleting exactly the root row and column. -/
theorem reduced_action (o : V) (M : Matrix V V ℤ) (x : Away o → ℤ) (i : Away o) :
    M.mulVecLin (zeroExtend o x) i.val =
      (M.submatrix (fun j : Away o => j.val) (fun j : Away o => j.val)).mulVecLin x i := by
  change (∑ v, M i.val v * zeroExtend o x v) = ∑ j : Away o, M i.val j.val * x j
  rw [sum_at_root o]
  simp

end Heisenberg.Lattice
