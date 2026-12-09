import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Heisenberg.JetEvaluation

open Matrix

variable {ι k R : Type*} [Fintype ι] [DecidableEq ι] [Field k] [CommRing R]

private theorem columns_det (b : Basis ι k (ι → k)) :
    (of (fun i j => b j i)).det ≠ 0 := by
  let E : Matrix ι ι k := of (fun i j => b j i)
  let L := b.equivFun.toLinearMap
  have h : LinearMap.toMatrix' L * E = 1 := by
    ext i j
    change (LinearMap.toMatrix' L *ᵥ b j) i = (1:Matrix ι ι k) i j
    rw [←Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
    change b.equivFun (b j) i = _
    simp only [Basis.equivFun_self,Matrix.one_apply,eq_comm]
  exact Matrix.det_ne_zero_of_left_inverse h

/-- Replace the distinguished column by an actual eigenvector and all other
columns by arbitrary lifts. Applying A only to the latter columns leaves a
basis modulo the residue map. Thus even over rings with zero divisors the
determinant differs from the distinguished eigenvalue by a unit. -/
theorem det_of_residual_basis (φ : k →+* R) (ρ : R →+* k) (hφ : ∀ x, ρ (φ x)=x)
    (hunit : ∀ x, ρ x ≠ 0 → IsUnit x) (A : Matrix ι ι R)
    (b : Basis ι k (ι → k)) (o : ι) (d : ι → k) (hd : ∀ j, j ≠ o → d j ≠ 0)
    (hb : ∀ j, j ≠ o → A.map ρ *ᵥ b j = d j • b j)
    (x : ι → R) (ev : R) (hx : ∀ i, ρ (x i) = b o i) (he : A *ᵥ x = ev • x) :
    ∃ a : R, IsUnit a ∧ A.det = ev * a := by
  let E : Matrix ι ι k := of (fun i j => b j i)
  let f : ι → ι → R := fun j => if j=o then x else fun i => φ (b j i)
  let U : Matrix ι ι R := of (fun i j => f j i)
  let V : Matrix ι ι R := of (fun i j => if j=o then x i else (A *ᵥ f j) i)
  let δ : ι → k := fun j => if j=o then 1 else d j
  let g : ι → R := fun j => if j=o then ev else 1
  have hE : E.det ≠ 0 := columns_det b
  have hf (j : ι) : ρ ∘ f j = b j := by
    funext i
    by_cases hj : j=o
    · subst j; simp [f,hx]
    · simp [f,hj,hφ]
  have hU : IsUnit U.det := by
    apply hunit
    have eq : U.map ρ = E := Matrix.ext (fun i j => congrFun (hf j) i)
    rw [RingHom.map_det]
    change (U.map ρ).det ≠ 0
    rwa [eq]
  have hV : IsUnit V.det := by
    apply hunit
    have eq : V.map ρ = E * diagonal δ := by
      ext i j
      rw [Matrix.map_apply,Matrix.mul_diagonal]
      by_cases hj : j=o
      · subst j; simp [V,E,δ,hx]
      · simp only [V,E,δ,Matrix.of_apply,if_neg hj,ρ.map_mulVec,hf,hb j hj,Pi.smul_apply,smul_eq_mul]
        rw [mul_comm]
    rw [RingHom.map_det]
    change (V.map ρ).det ≠ 0
    rw [eq,Matrix.det_mul,Matrix.det_diagonal]
    refine mul_ne_zero hE (Finset.prod_ne_zero_iff.mpr ?_)
    intro j _
    by_cases hj : j=o
    · simp [δ,hj]
    · simpa only [δ,if_neg hj] using hd j hj
  have cols : A * U = V * diagonal g := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (A *ᵥ f j) i = _ * g j
    by_cases hj : j=o
    · subst j
      simp [f,g,V,he,mul_comm]
    · simp [V,g,hj]
  have hG : (diagonal g).det = ev := by
    rw [Matrix.det_diagonal]
    simp [g]
  have e := congrArg Matrix.det cols
  rw [Matrix.det_mul,Matrix.det_mul,hG] at e
  refine ⟨V.det * Ring.inverse U.det,hV.mul (isUnit_ringInverse.mpr hU),?_⟩
  rw [←mul_assoc,Ring.eq_mul_inverse_iff_mul_eq _ _ _ hU]
  exact e.trans (mul_comm _ _)

end Heisenberg.JetEvaluation
