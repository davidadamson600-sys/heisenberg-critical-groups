import Heisenberg.Arithmetic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Notation

/-!
The scalar cyclic second-order recurrence. Cutting the two periodic input
values gives a lower triangular matrix. Its two missing columns form a
rank-two correction, whose determinant is the closing condition for the
initial values. This works even for repeated roots of the transfer product.
-/

namespace Heisenberg.Transfer

open Matrix

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]

/-- The three cyclic diagonals in the original order. -/
def cyclic (a b c : ZMod p → K) : Matrix (ZMod p) (ZMod p) K := fun i j =>
  (if j=i then b i else 0) - (if j=i+1 then a i else 0) - (if j=i-1 then c i else 0)

/-- The unnormalized transfer matrix for a nontrivial central character. -/
def centralStep {R : Type*} [CommRing R] (ζ : R) (t i : ZMod p) : Matrix (Fin 2) (Fin 2) R :=
  !![6 - ζ^i.val - ζ^(-i).val, -(1 + ζ^(-i+1-t).val); 1 + ζ^(i+t).val, 0]

def step (a b c : ZMod p → K) (i : ZMod p) : Matrix (Fin 2) (Fin 2) K :=
  !![b i, -c i; a i, 0]

/-- Descending product T(n−1) ⋯ T(0). -/
def product {R : Type*} [CommRing R] (T : ZMod p → Matrix (Fin 2) (Fin 2) R) : ℕ → Matrix (Fin 2) (Fin 2) R
  | 0 => 1
  | n+1 => T n * product T n

private def evolution (a b c : ZMod p → K) :=
  product (fun i => (a i)⁻¹ • step a b c i)

private theorem advance (a b c : ZMod p → K) (ha : ∀ i, a i ≠ 0) (n : ℕ) (j : Fin 2) :
    a n * evolution a b c (n+1) 0 j =
      b n * evolution a b c n 0 j - c n * evolution a b c n 1 j := by
  unfold evolution
  rw [product, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (ha _)]
  simp [Matrix.mul_apply,Fin.sum_univ_two,step,sub_eq_add_neg]

private theorem carry (a b c : ZMod p → K) (ha : ∀ i, a i ≠ 0) (n : ℕ) (j : Fin 2) :
    evolution a b c (n+1) 1 j = evolution a b c n 0 j := by
  unfold evolution
  rw [product, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  simp [Matrix.mul_apply,Fin.sum_univ_two,step,inv_mul_cancel_left₀ (ha _)]

private def enumerate (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun x := x.val
  invFun z := ⟨z.val,z.val_lt⟩
  left_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)
  right_inv z := ZMod.natCast_zmod_val z

private def cut (a b c : ZMod p → K) : Matrix (ZMod p) (ZMod p) K := fun i j =>
  (if j=i then a i else 0) -
  (if 1 ≤ i.val then if j=i-1 then b i else 0 else 0) +
  (if 2 ≤ i.val then if j=i-2 then c i else 0 else 0)

private theorem prev_val (i : ZMod p) (m : ℕ) (h : m ≤ i.val) :
    (i - m : ZMod p).val = i.val - m := by
  have hs : i - (m:ZMod p) = ((i.val-m:ℕ):ZMod p) := by
    rw [Nat.cast_sub h,ZMod.natCast_zmod_val]
  rw [hs,ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) i.val_lt)]

private theorem cut_above (a b c : ZMod p → K) {i j : ZMod p} (h : i.val ≤ j.val) :
    cut a b c i j = if j=i then a i else 0 := by
  have prv (m : ℕ) (hm : 0<m) (hi : m ≤ i.val) : j ≠ i-m := by
    intro e
    rw [e,prev_val i m hi] at h
    omega
  unfold cut
  have h₁ : 1 ≤ i.val → j≠i-1 := by simpa using prv 1 (by decide)
  have h₂ : 2 ≤ i.val → j≠i-2 := by simpa using prv 2 (by decide)
  split_ifs <;> first | contradiction | simp_all

private theorem cut_det (a b c : ZMod p → K) :
    (cut a b c).det = ∏ i, a i := by
  let e := enumerate p
  have he (i : Fin p) : (e i).val = i.val := ZMod.val_natCast_of_lt i.isLt
  rw [←Matrix.det_submatrix_equiv_self e (cut a b c),←e.prod_comp a]
  have ht : ((cut a b c).submatrix e e).BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    rw [Matrix.submatrix_apply,cut_above a b c (by rw [he,he];exact hij.le)]
    exact if_neg (fun h => hij.ne (e.injective h).symm)
  rw [Matrix.det_of_lowerTriangular _ ht]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Matrix.submatrix_apply,cut_above a b c le_rfl,if_pos rfl]

private def trajectory (a b c : ZMod p → K) : Matrix (ZMod p) (Fin 2) K :=
  fun i j => evolution a b c (i.val+1) 0 j

private def closing (p : ℕ) [NeZero p] (K : Type*) [Field K] : Matrix (Fin 2) (ZMod p) K :=
  fun i j => if j = (if i=0 then -1 else -2) then 1 else 0

private theorem closing_mul (V : Matrix (ZMod p) (Fin 2) K) (j : Fin 2) :
    (closing p K * V) 0 j = V (-1) j ∧ (closing p K * V) 1 j = V (-2) j := by
  simp [closing,Matrix.mul_apply,ite_mul]

private theorem finish (hp : 5 ≤ p) (a b c : ZMod p → K) (ha : ∀ i, a i ≠ 0) :
    closing p K * trajectory a b c = evolution a b c p := by
  have h₁ : (-1 : ZMod p).val = p-1 := by
    have e : (-1 : ZMod p) = ((p-1 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega),ZMod.natCast_self]; simp
    rw [e,ZMod.val_natCast_of_lt (by omega)]
  have h₂ : (-2 : ZMod p).val = p-2 := by
    have e : (-2 : ZMod p) = ((p-2 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega),ZMod.natCast_self]; simp
    rw [e,ZMod.val_natCast_of_lt (by omega)]
  ext i j
  fin_cases i
  · change (closing p K * trajectory a b c) 0 j = evolution a b c p 0 j
    rw [(closing_mul _ j).1]
    simp only [trajectory,h₁,Nat.sub_add_cancel (show 1≤p by omega)]
  · change (closing p K * trajectory a b c) 1 j = evolution a b c p 1 j
    rw [(closing_mul _ j).2]
    have e := carry a b c ha (p-2+1) j
    rw [show p-2+1+1=p by omega] at e
    simpa only [trajectory,h₂] using e.symm

/-- First two rows of the right-hand side for the missing input values. -/
private def inputs (b c : ZMod p → K) : Matrix (ZMod p) (Fin 2) K :=
  fun i j => if i.val = 0 then (if j=0 then b i else -c i)
    else if i.val = 1 then (if j=0 then -c i else 0) else 0

private theorem solves (a b c : ZMod p → K) (ha : ∀ i, a i ≠ 0) :
    cut a b c * trajectory a b c = inputs b c := by
  ext i j
  have h := advance a b c ha i.val j
  rw [ZMod.natCast_zmod_val] at h
  have e : (cut a b c * trajectory a b c) i j =
      a i * evolution a b c (i.val+1) 0 j -
      (if 1 ≤ i.val then b i * trajectory a b c (i-1) j else 0) +
      (if 2 ≤ i.val then c i * trajectory a b c (i-2) j else 0) := by
    by_cases h₁ : 1 ≤ i.val <;> by_cases h₂ : 2 ≤ i.val <;>
      simp [cut,Matrix.mul_apply,add_mul,sub_mul,Finset.sum_add_distrib,
        Finset.sum_sub_distrib,h₁,h₂,ite_mul,trajectory]
  rw [e,h]
  by_cases h₀ : i.val = 0
  · fin_cases j <;> simp [inputs,h₀,evolution,product]
  have hv : (i-1).val = i.val-1 := by
    simpa using prev_val i 1 (by omega)
  have h₁ : 1 ≤ i.val := by omega
  have eq₁ : trajectory a b c (i-1) j = evolution a b c i.val 0 j := by
    simp [trajectory,hv,Nat.sub_add_cancel h₁]
  rw [if_pos h₁,eq₁]
  by_cases hone : i.val = 1
  · have hc := carry a b c ha 0 j
    fin_cases j <;> simp [inputs,hone,hc,evolution,product,step,Matrix.mul_apply,Fin.sum_univ_two,
      inv_mul_cancel₀ (ha 0)]
  have h₂ : 2 ≤ i.val := by omega
  have hw : (i-2).val = i.val-2 := by simpa using prev_val i 2 h₂
  have eq₂ : trajectory a b c (i-2) j = evolution a b c i.val 1 j := by
    have hc := carry a b c ha (i.val-2+1) j
    rw [show i.val-2+1+1=i.val by omega] at hc
    simpa only [trajectory,hw] using hc.symm
  rw [if_pos h₂,eq₂]
  simp only [inputs,if_neg h₀,if_neg hone]
  ring

private theorem repair (a b c : ZMod p → K) :
    cut a b c - inputs b c * closing p K = -((cyclic a b c).submatrix id (Equiv.addRight 1)) := by
  ext i j
  change cut a b c i j - (inputs b c * closing p K) i j = -cyclic a b c i (j+1)
  have e₁ : j+1=i ↔ j=i-1 := eq_sub_iff_add_eq.symm
  have e₂ : j+1=i-1 ↔ j=i-2 := by
    rw [←eq_sub_iff_add_eq,show i-1-1=i-2 by ring]
  simp only [cut,cyclic,Matrix.mul_apply,Fin.sum_univ_two,inputs,closing,
    e₁,e₂,add_left_inj,if_true,show (1:Fin 2) ≠ 0 by decide,if_false]
  by_cases hz : i.val = 0
  · have hi : i=0 := by simpa [hz] using (ZMod.natCast_zmod_val i).symm
    subst i
    by_cases hj : j = -2 <;> simp [mul_ite,hj]
    <;> ring
  by_cases ho : i.val = 1
  · have hi : i=1 := by simpa [ho] using (ZMod.natCast_zmod_val i).symm
    rw [ho]
    by_cases hj : j = -1 <;> simp [hi,mul_ite,show (1:ZMod p)-2 = -1 by ring,hj]
    <;> ring
  have h₁ : 1 ≤ i.val := by omega
  have h₂ : 2 ≤ i.val := by omega
  simp [hz,ho,h₁,h₂]
  <;> ring

private theorem sign_translation (hp : 5 ≤ p) :
    Equiv.Perm.sign (Equiv.addRight (1:ZMod p)) = 1 := by
  let z : ZMod p := 1/2
  have hz : z+z=1 := by
    dsimp [z]
    have hn := two_ne (p:=p) hp
    field_simp
    <;> ring
  have he : (Equiv.addRight (1:ZMod p) : Equiv.Perm (ZMod p)) =
      Equiv.addRight z * Equiv.addRight z := by
    ext x
    change x+1=x+z+z
    rw [add_assoc,hz]
  rw [he,map_mul,Int.units_mul_self]

private theorem enum_prod (a : ZMod p → K) :
    (∏ i ∈ Finset.range p, a i) = ∏ i : ZMod p, a i := by
  rw [←(enumerate p).prod_comp a,←Fin.prod_univ_eq_prod_range]
  rfl

private theorem evol_relation (a b c : ZMod p → K) (ha : ∀ i, a i ≠ 0) (n : ℕ) :
    (∏ i ∈ Finset.range n, a i) • evolution a b c n = product (step a b c) n ∧
    (∏ i ∈ Finset.range n, a i) * (evolution a b c n).det = ∏ i ∈ Finset.range n, c i := by
  unfold evolution
  induction n with
  | zero => simp [product]
  | succ n ih =>
    have d : ((a n)⁻¹ • step a b c n).det = c n / a n := by
      rw [Matrix.det_smul,Matrix.det_fin_two]
      simp [step]
      field_simp [ha n]
      ring
    simp only [product,Finset.prod_range_succ]
    constructor
    · rw [Matrix.smul_mul,smul_smul,mul_inv_cancel_right₀ (ha n),
        ←Matrix.mul_smul,ih.1]
    · rw [Matrix.det_mul,d,←ih.2]
      field_simp [ha n]
      ring

private theorem det_swap {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) (B : Matrix n m K) : (1-A*B).det = (1-B*A).det := by
  have h₁ : fromBlocks 1 A B 1 * fromBlocks 1 0 (-B) 1 = fromBlocks (1-A*B) A 0 1 := by
    rw [fromBlocks_multiply]
    simp [sub_eq_add_neg]
  have h₂ : fromBlocks 1 A B 1 * fromBlocks 1 (-A) 0 1 = fromBlocks 1 0 B (1-B*A) := by
    rw [fromBlocks_multiply]
    simp [sub_eq_add_neg,add_comm]
  have d₁ := congrArg Matrix.det h₁
  have d₂ := congrArg Matrix.det h₂
  rw [Matrix.det_mul,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁,det_one,det_one,
    one_mul,mul_one,mul_one] at d₁
  rw [Matrix.det_mul,det_fromBlocks_zero₂₁,det_fromBlocks_zero₁₂,det_one,det_one,
    one_mul,mul_one,one_mul] at d₂
  exact d₁.symm.trans d₂

/-- The cyclic three-diagonal determinant in any field, including the case
where the two characteristic roots coincide. -/
theorem cyclic_det (hp : 5 ≤ p) (a b c : ZMod p → K) (ha : ∀ i, a i ≠ 0) :
    (cyclic a b c).det = (product (step a b c) p).trace - (∏ i, a i) - (∏ i, c i) := by
  have rel := evol_relation a b c ha p
  rw [enum_prod,enum_prod] at rel
  have hD : cut a b c * (1 - trajectory a b c * closing p K) =
      -((cyclic a b c).submatrix id (Equiv.addRight 1)) := by
    rw [Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc,solves a b c ha,repair]
  have h := congrArg Matrix.det hD
  have odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [Matrix.det_mul,cut_det,det_swap,finish hp a b c ha,
    Matrix.det_neg,Matrix.det_permute',sign_translation hp,ZMod.card,odd.neg_one_pow] at h
  have he (M : Matrix (Fin 2) (Fin 2) K) : (1-M).det = 1-M.trace+M.det := by
    simp [Matrix.det_fin_two,Matrix.trace_fin_two]
    ring
  rw [he] at h
  rw [←rel.1,Matrix.trace_smul,smul_eq_mul,←rel.2]
  simp only [Units.val_one,Int.cast_one,one_mul] at h
  linear_combination h

end Heisenberg.Transfer
