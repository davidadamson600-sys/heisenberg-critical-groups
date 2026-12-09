import Heisenberg.NineteenTransferEndpoints
import Heisenberg.NineteenTransferRing
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-! Decode the arithmetic certificates in the actual cyclic group algebra.
Every row permutation and every triangular pivot acts over this ring. -/
namespace Heisenberg.NineteenTransfer

noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

def decode (x : ℕ) : D := Finsupp.equivFunOnFinite.symm (fun z => (digit x z.val : ZMod 19))

private def coeff (z : ZMod 19) : D →+ ZMod 19 where
  toFun x := x z
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem coeff_dec (x : ℕ) (z : ZMod 19) : coeff z (decode x) = (digit x z.val : ZMod 19) := rfl

private theorem coeff_rot (a z : ZMod 19) (x : D) :
    coeff z (r^a.val * x) = coeff (z-a) x := coeff_shift x a z

private theorem coeff_one (z : ZMod 19) (x : D) : coeff z (r*x) = coeff (z-1) x := by
  simpa only [show (1:ZMod 19).val = 1 by decide, pow_one] using coeff_rot 1 z x

private theorem coeff_six (z : ZMod 19) (x : D) : coeff z (6*x) = 6*coeff z x := by
  simpa [nsmul_eq_mul] using map_nsmul (coeff z) 6 x

private theorem dec_zero : decode 0 = 0 := by
  apply AddMonoidAlgebra.ext
  intro z
  change (digit 0 z.val : ZMod 19) = 0
  simp [digit]

private theorem dec_one : decode 1 = 1 := by
  have hh : ∀ z : K, digit 1 z.val = if z=0 then 1 else 0 := by decide
  apply AddMonoidAlgebra.ext
  intro z
  rw [AddMonoidAlgebra.one_def,AddMonoidAlgebra.single_apply]
  change (digit 1 z.val : ZMod 19) = _
  have hel : digit 1 z.val = if z=0 then 1 else 0 := hh z
  rw [hel]
  by_cases hz : z=0 <;> simp [hz,Ne.symm]

theorem decode_difference (x : ℕ) (hx : Bounded x 31) (n : ℕ) (hn : n≤19) :
    decode (differences x n) = decode x * (r-1)^n := by
  induction n with
  | zero =>
    rw [pow_zero,mul_one,differences]
    apply AddMonoidAlgebra.ext
    intro z
    exact congrArg (fun a : ℕ => (a:ZMod 19)) (clip_digit x z)
  | succ n ih =>
    rw [pow_succ,←mul_assoc,←ih (Nat.le_of_succ_le hn),mul_sub,mul_one,mul_comm _ r]
    apply AddMonoidAlgebra.ext
    intro z
    change coeff z (decode (differences x (n+1))) =
      coeff z (r * decode (differences x n) - decode (differences x n))
    rw [map_sub,coeff_one,eq_sub_iff_add_eq,coeff_dec,coeff_dec,coeff_dec,←Nat.cast_add]
    exact (ZMod.natCast_eq_natCast_iff' _ _ 19).mpr (diff_succ x hx n hn z)

private theorem sumTo_range (f : ℕ → ℕ) (n : ℕ) : sumTo f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo,Finset.sum_range_succ,ih]

theorem ord_sum : (∑ j : I, ord j) = 431 := by
  have h := sum_ord
  rw [sumTo_range,←Fin.sum_univ_eq_sum_range] at h
  have eq (j : I) : Fin.ofNat' 38 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simpa only [eq] using h

private theorem dec_sum (x : ℕ) : (∑ z : ZMod 19, decode x z) = (sumTo (digit x) 19 : ZMod 19) := by
  rw [sumTo_range,←Fin.sum_univ_eq_sum_range,Nat.cast_sum]
  rfl

theorem lower_unit (i : I) : IsUnit (decode (lower i i)) := by
  apply unit_of_sum
  rw [dec_sum]
  intro h
  exact lower_units i (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h))

def sampleF : ℕ → ZMod 19 → I → D := fun n y j => decode (cell samples n y j)
def initial : Matrix I I D := fun i j => decode (start i j)
def closing : Matrix I I D := fun i j => decode (finish i j) - decode (start i j)

theorem start_rows : ∀ (s : Fin 2) (y : ZMod 19) (j : I),
    initial (Fin.ofNat' 38 (19*s.val+y.val)) j = sampleF s.val y j := by
  intro s y j
  change decode (cell samples ((index s y).val/19) (which (index s y)) j) = _
  rw [(index_split s y).1,(index_split s y).2]
  rfl

theorem closing_rows : ∀ (s : Fin 2) (y : ZMod 19) (j : I),
    closing (Fin.ofNat' 38 (19*s.val+y.val)) j = sampleF (19+s.val) y j - sampleF s.val y j := by
  intro s y j
  change decode (cell samples (19+(index s y).val/19) (which (index s y)) j) -
    decode (cell samples ((index s y).val/19) (which (index s y)) j) = _
  rw [(index_split s y).1,(index_split s y).2]
  rfl

private theorem propagate_at (x y : ZMod 19) (j : I) :
    sampleF (x.val+2) y j + r^(x+4).val * sampleF (x.val+2) (y+1) j =
      6 * sampleF (x.val+1) y j - r^x.val * sampleF (x.val+1) (y+1) j -
      r^(-x).val * sampleF (x.val+1) (y-1) j - sampleF x.val y j -
      r^(-x+1-4).val * sampleF x.val (y-1) j := by
  apply AddMonoidAlgebra.ext
  intro z
  have he := (ZMod.natCast_eq_natCast_iff' _ _ 19).mpr
    (stencil_sound samples x (all_slices x) y z j)
  push_cast at he
  change coeff z (sampleF (x.val+2) y j + r^(x+4).val * sampleF (x.val+2) (y+1) j) =
    coeff z (6 * sampleF (x.val+1) y j - r^x.val * sampleF (x.val+1) (y+1) j -
      r^(-x).val * sampleF (x.val+1) (y-1) j - sampleF x.val y j -
      r^(-x+1-4).val * sampleF x.val (y-1) j)
  simp only [map_add,map_sub,coeff_rot,coeff_six,sampleF,coeff_dec]
  rw [←zero_sub x]
  have rearrange {a b c d e f g : ZMod 19} (eq : 6*a=b+c+d+e+f+g) :
      b+c=6*a-d-e-f-g := by rw [eq]; abel
  exact rearrange he

theorem propagated : ∀ (i : ℕ), i < 19 → ∀ (y : ZMod 19) (j : I),
    sampleF (i+2) y j + r^((i:ZMod 19)+4).val * sampleF (i+2) (y+1) j =
      6 * sampleF (i+1) y j - r^(i:ZMod 19).val * sampleF (i+1) (y+1) j -
      r^(-(i:ZMod 19)).val * sampleF (i+1) (y-1) j - sampleF i y j -
      r^(-(i:ZMod 19)+1-4).val * sampleF i (y-1) j := by
  intro i hi y j
  have h := propagate_at (i : ZMod 19) y j
  rw [ZMod.val_natCast_of_lt hi] at h ⊢
  exact h

private def perm (a b : Array Nat) (h : orderOK a b) : Equiv.Perm I where
  toFun := reord a
  invFun := reord b
  left_inv := h.1
  right_inv := h.2

private def pc := perm _ _ col_order
private def pr := perm _ _ row_order

private theorem unit_of_permuted (M : Matrix I I D) (e : Equiv.Perm I)
    (h : IsUnit (M.submatrix e id).det) : IsUnit M := by
  rw [Matrix.det_permute] at h
  exact M.isUnit_iff_isUnit_det.mpr (isUnit_of_mul_isUnit_right h)

theorem initial_bijective : Function.Bijective initial.mulVec := by
  have hu : IsUnit initial := by
    apply unit_of_permuted initial pc
    have htri : (initial.submatrix pc id).BlockTriangular id := by
      intro i j hij
      change decode (start (reord colOrder i) j) = 0
      rw [(triangular_entries i j).2.2 hij,dec_zero]
    rw [Matrix.det_of_upperTriangular htri]
    have diag (i : I) : initial.submatrix pc id i i = 1 := by
      change decode (start (reord colOrder i) i) = 1
      rw [(triangular_entries i i).2.1 rfl,dec_one]
    simp only [diag, Finset.prod_const_one, isUnit_one]
  exact ⟨Matrix.mulVec_injective_of_isUnit hu,Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩

def lowerMatrix : Matrix I I D := fun i j => decode (lower (pr.symm i) j)

theorem lower_injective : Function.Injective lowerMatrix.mulVec := by
  apply Matrix.mulVec_injective_of_isUnit
  apply unit_of_permuted lowerMatrix pr
  have htri : (lowerMatrix.submatrix pr id).BlockTriangular OrderDual.toDual := by
    intro i j hij
    change decode (lower (pr.symm (pr i)) j) = 0
    rw [pr.symm_apply_apply,(triangular_entries i j).1 hij,dec_zero]
  rw [Matrix.det_of_lowerTriangular _ htri]
  have hunit (i : I) : IsUnit (lowerMatrix.submatrix pr id i i) := by
    change IsUnit (decode (lower (pr.symm (pr i)) i))
    rw [pr.symm_apply_apply]
    exact lower_unit i
  have hprod (s : Finset I) : IsUnit (∏ i ∈ s, lowerMatrix.submatrix pr id i i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi]; exact (hunit i).mul ih
  exact hprod _

theorem closing_factorization :
    closing = lowerMatrix * Matrix.diagonal (fun j => (r-1)^ord j) := by
  apply Matrix.ext
  intro i j
  obtain ⟨k,rfl⟩ := pr.surjective i
  rw [Matrix.mul_diagonal]
  change decode (finish (pr k) j) - decode (start (pr k) j) =
    decode (lower (pr.symm (pr k)) j) * (r-1)^ord j
  have hb : Bounded (lower k j) 31 := (narrow_trim _).1
  rw [pr.symm_apply_apply,←decode_difference _ hb _ (ord_le j),sub_eq_iff_eq_add']
  apply AddMonoidAlgebra.ext
  intro z
  change (digit (finish (pr k) j) z.val : ZMod 19) =
    (digit (start (pr k) j) z.val : ZMod 19) + (digit (differences (lower k j) (ord j)) z.val : ZMod 19)
  rw [←Nat.cast_add]
  exact (ZMod.natCast_eq_natCast_iff' _ _ 19).mpr (closing_congruence k j z)

end
end Heisenberg.NineteenTransfer
