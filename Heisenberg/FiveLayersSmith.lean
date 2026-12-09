import Heisenberg.FiveLayersReduction
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Heisenberg.Five.Layers

set_option maxRecDepth 20000

private def reindex {α β : Type*} (e : α ≃ β) : (α → S) ≃ₗ[S] (β → S) where
  toFun f j := f (e.symm j)
  invFun f i := f (e i)
  left_inv f := by funext i; exact congrArg f (e.symm_apply_apply i)
  right_inv f := by funext j; exact congrArg f (e.apply_symm_apply j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def matrixEquiv (M : Matrix I I S) (h : IsUnit M.det) :
    (I → S) ≃ₗ[S] (I → S) :=
  LinearEquiv.ofLinear M.mulVecLin M⁻¹.mulVecLin
    (by ext x; simp [← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv M h])
    (by ext x; simp [← Matrix.mulVecLin_mul, Matrix.nonsing_inv_mul M h])

private theorem upUnit (c : Cert) : IsUnit (U c).det := by
  have hu : (U c).BlockTriangular id := by
    intro i j h
    have hij : j < i := h
    simp [U,not_lt_of_ge hij.le, hij.ne']
  rw [Matrix.det_of_upperTriangular hu]
  simp [U]

private theorem loUnit (c : Cert) (hu : ∀ i : I, entry c.lower i i % 5 ≠ 0) : IsUnit (V c).det := by
  have hl : (V c).BlockTriangular OrderDual.toDual := by
    intro i j h
    have hij : i < j := h
    simp [V,hij]
  rw [Matrix.det_of_lowerTriangular _ hl]
  have good (i : I) : IsUnit (V c i i) := by
    simp only [V,lt_irrefl,if_false]
    rw [ZMod.isUnit_iff_coprime]
    have hh : ¬5 ∣ entry c.lower i i := fun h => hu i (Nat.mod_eq_zero_of_dvd h)
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hh).symm.pow_right 3
  have goodProd (s : Finset I) : IsUnit (∏ i ∈ s, V c i i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi]; exact (good i).mul ih
  exact goodProd _


def D (c : Cert) : Matrix I I S := Matrix.diagonal (fun j => (diag c j : S))

private theorem potential_at (c : Cert) (hc : Perm c.col c.colInv) (k j : I) :
    (potential c j (coord (idx c.col k)) : S) = U c k j := by
  have hn : num (vertexEquiv (idx c.col k)) = idx c.col k := vertexEquiv.left_inv _
  have hv : coord (idx c.col k) ≠ origin 5 := (vertexEquiv (idx c.col k)).property
  simp only [potential,dif_neg hv]
  change ((if idx c.colInv (num (vertexEquiv (idx c.col k))) < j then
    (entry c.upper (idx c.colInv (num (vertexEquiv (idx c.col k)))) j : ℤ) else
    if idx c.colInv (num (vertexEquiv (idx c.col k))) = j then 1 else 0 : ℤ) : S) = _
  rw [hn, hc.1]
  by_cases hk : k < j <;> by_cases he : k=j <;> simp [U,hk,he]

private theorem modular_product (t : ZMod 5) (c : Cert) (hr : Perm c.row c.rowInv)
    (hc : Perm c.col c.colInv) (hh : ∀ i j, Local t c i j) :
    (modMatrix (reducedLaplacian 5 t)).submatrix
      ((permutation _ _ hr).trans vertexEquiv) ((permutation _ _ hc).trans vertexEquiv)
      * U c = V c * D c := by
  let er := (permutation _ _ hr).trans vertexEquiv
  let ec := (permutation _ _ hc).trans vertexEquiv
  ext i j
  rw [show (V c * D c) i j = V c i j * (diag c j : S) from Matrix.mul_diagonal _ _ _ _]
  have he := hh i j
  change ((sixTerm t (potential c j) (coord (idx c.row i)) : ℤ) : S) = _ at he
  rw [← lapValue_sixTerm, ← lapValue_eq (by decide : 5 ≤ 5)] at he
  have hz : Lattice.zeroExtend (origin 5) (fun v : NonRoot 5 => potential c j v.val) =
      potential c j := by
    funext v
    by_cases h : v = origin 5
    · subst v; simp [potential]
    · simp [Lattice.zeroExtend,h]
  change (((laplacian 5 t).mulVecLin (potential c j) (er i).val : ℤ) : S) = _ at he
  rw [←hz,Lattice.reduced_action] at he
  apply Eq.trans _ he
  change (∑ k : I, (reducedLaplacian 5 t (er i) (ec k) : S) * U c k j) =
      ((∑ w : NonRoot 5, reducedLaplacian 5 t (er i) w * potential c j w.val : ℤ) : S)
  push_cast
  rw [← Equiv.sum_comp ec (fun w : NonRoot 5 => (reducedLaplacian 5 t (er i) w : S) * (potential c j w.val : S))]
  apply Finset.sum_congr rfl
  intro k _
  rw [←potential_at c hc k j]
  rfl

noncomputable def smithEquiv (t : ZMod 5) (c : Cert) (hr : Perm c.row c.rowInv)
    (hc : Perm c.col c.colInv) (hunit : ∀ i : I, entry c.lower i i % 5 ≠ 0)
    (hh : ∀ i j, Local t c i j) : ModCoker (D c) ≃ₗ[S] ModCoker (modMatrix (reducedLaplacian 5 t)) := by
  let er := (permutation _ _ hr).trans vertexEquiv
  let ec := (permutation _ _ hc).trans vertexEquiv
  let A := modMatrix (reducedLaplacian 5 t)
  let Ar := A.submatrix er ec
  let eU := (matrixEquiv (U c) (upUnit c)).trans (reindex ec)
  let eV := (matrixEquiv (V c) (loUnit c hunit)).trans (reindex er)
  have hf : Ar*U c=V c*D c := modular_product t c hr hc hh
  have re (a : I → S) (i : I) :
      A.mulVec (reindex ec a) (er i) = Ar.mulVec a i := by
    change (∑ w, A (er i) w * a (ec.symm w)) = _
    rw [← Equiv.sum_comp ec (fun w => A (er i) w * a (ec.symm w))]
    simp [Ar,Matrix.mulVec,dotProduct]
  have comm (z : I → S) : A.mulVecLin (eU z) = eV ((D c).mulVecLin z) := by
    funext w
    obtain ⟨i,rfl⟩ := er.surjective w
    change A.mulVec (reindex ec ((U c).mulVec z)) (er i) =
      (V c).mulVec ((D c).mulVec z) (er.symm (er i))
    rw [re, er.symm_apply_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hf]
  apply Submodule.Quotient.equiv _ _ eV
  ext y
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨eU x,comm x⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := eU.surjective x
    exact ⟨_,⟨z,rfl⟩,(comm z).symm⟩

end Heisenberg.Five.Layers
