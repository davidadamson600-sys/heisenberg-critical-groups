import Heisenberg.CentralLattice
import Heisenberg.GridPrecision

/-!
# Simultaneous integral realization of the two generators

The same evaluation lattice works for every term of the signed Laplacian.
After reduction modulo h^(p−1), the coefficient action is the truncated
multiplication operator and the affine shift on polynomials of degree below p.
-/

namespace Heisenberg.ScaledGrid

open Polynomial SpectralLattice TreeProduct

set_option linter.unusedSectionVars false

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

/-- Coefficient action of multiplication by w in the scaled integral basis. -/
noncomputable def integralW (p : ℕ) [Fact p.Prime] (h : R) : Mat p R :=
  fun i j => (X^(j.val+1) %ₘ nodes p h).coeff i.val

theorem integralW_map [IsDomain R] (h : R) (hz : (1+h^2)^p=1) (hne : 1+h^2≠1)
    (ρ : R →+* S) (hcut : (ρ h)^(p-1)=0) :
    (integralW p h).map ρ = truncW p S := by
  have hnodes := (nodes_truncated h hz hne ρ hcut).1
  ext i j
  rw [Matrix.map_apply,integralW,←coeff_map,Polynomial.map_modByMonic ρ (nodes_monic p h),
    hnodes,Polynomial.map_pow,Polynomial.map_X,modByMonic_eq_sub_mul_div _ (monic_X_pow p)]
  simp [truncW,coeff_X_pow_mul',coeff_X_pow,not_le.mpr i.val_lt]

theorem evaluation_W [IsDomain R] (h : R) (i j : ZMod p) :
    (evaluation p h * integralW p h) i j = grid h i * evaluation p h i j := by
  have ne : nodes p h ≠ 1 := by
    intro h1
    have hd := nodes_degree p h
    rw [h1,natDegree_one] at hd
    exact hp.out.ne_zero hd.symm
  let q := X^(j.val+1) %ₘ nodes p h
  have ht : q.natDegree < p := by
    simpa only [nodes_degree,q] using natDegree_modByMonic_lt (X^(j.val+1)) (nodes_monic p h) ne
  have e := congrFun (evaluation_coeffs h q ht) i
  change ((evaluation p h).mulVec (coeffs q)) i = _
  rw [e]
  simp [values,q,modByMonic_eq_sub_mul_div _ (nodes_monic p h),nodes_eval,evaluation,pow_succ']

theorem evaluation_S (h : R) (hc : ∑ j ∈ Finset.range p, (1+h^2)^j=0) (i j : ZMod p) :
    (evaluation p h * integralS p h) i j = evaluation p h (i+1) j := by
  have e := congrFun (evaluation_coeffs h _ (affine_degree h j)) i
  change ((evaluation p h).mulVec (coeffs (affine h ^ j.val))) i = _
  rw [e]
  simp [values,affine,evaluation,grid_shift h hc]

private theorem op_col (A : Op p R) (V : Mat p R) (i j : ZMod p) :
    (LinearMap.toMatrixAlgEquiv' A * V) i j = A (fun l => V l j) i := by
  have e := congrArg (fun L : Op p R => L (fun l => V l j) i)
    (Matrix.toLin'_toMatrix' A)
  exact e

theorem phase_intertwine [IsDomain R] (h : R) (ψ : AddChar (ZMod p) R)
    (hψ : ψ 1 = 1+h^2) :
    SemiconjBy (evaluation p h) (1+h • integralW p h) (LinearMap.toMatrixAlgEquiv' (phase ψ)) := by
  unfold SemiconjBy
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul]
  ext i j
  rw [op_col,Matrix.add_apply,Matrix.smul_apply,evaluation_W]
  change evaluation p h i j + h * (grid h i * evaluation p h i j) = ψ i * evaluation p h i j
  rw [phase_value ψ hψ]
  ring

theorem shift_intertwine (h : R) (hc : ∑ j ∈ Finset.range p, (1+h^2)^j=0) :
    SemiconjBy (evaluation p h) (integralS p h)
      (LinearMap.toMatrixAlgEquiv' (shift : Op p R)) := by
  unfold SemiconjBy
  ext i j
  rw [op_col,evaluation_S h hc]
  rfl

theorem recipe_action (ψ : AddChar (ZMod p) R) (t : ZMod p) (f : ZMod p → R) :
    recipe p (ψ t) (ψ (-t)) (phase ψ) shift f = signed ψ t f := by
  funext i
  simp only [recipe,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Module.End.mul_apply,Module.End.one_apply,shift_back,phase_back]
  change ψ i * f i + ψ (-i)*f i + f (i+1) + f (i-1) + ψ t * (ψ i * f (i+1)) +
    ψ (-t) * (ψ (-(i-1)) * f (i-1)) - 6*f i = signed ψ t f i
  rw [signed,show -i+1-t= -(i-1)+(-t) by ring,ψ.map_add_eq_mul,ψ.map_add_eq_mul]
  ring

theorem recipe_matrix (ψ : AddChar (ZMod p) R) (t : ZMod p) :
    recipe p (ψ t) (ψ (-t)) (LinearMap.toMatrixAlgEquiv' (phase ψ))
      (LinearMap.toMatrixAlgEquiv' (shift : Op p R)) = -centralMatrix (ψ 1) t 1 := by
  have h : recipe p (ψ t) (ψ (-t)) (phase ψ) shift =
      Matrix.toLinAlgEquiv' (-centralMatrix (ψ 1) t 1) := by
    apply LinearMap.ext
    intro f
    exact (recipe_action ψ t f).trans (signed_mulVec ψ t f)
  have he := congrArg (LinearMap.toMatrixAlgEquiv' (R:=R) (n:=ZMod p)) h
  rw [LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv'] at he
  simpa only [recipe,map_add,map_mul,map_pow,map_smul,map_sub,map_one] using he

theorem cancel_left [IsDomain R] {V M N : Mat p R} (hv : V.det ≠ 0) (h : V*M = V*N) :
    M=N := by
  have e := congrArg (fun X => V.adjugate*X) h
  dsimp only at e
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.one_mul] at e
  ext i j
  exact mul_left_cancel₀ hv (congrArg (fun X : Mat p R => X i j) e)

/-- Any normalized coefficient matrix obtained by integral intertwining is
the signed six-term operator on these very same two integral generators. -/
theorem exact_action [IsDomain R] (h : R) (ψ : AddChar (ZMod p) R) (hψ : ψ 1=1+h^2)
    (hne : ψ 1 ≠ 1) (hc : ∑ j ∈ Finset.range p, (1+h^2)^j=0)
    (t : ZMod p) (A : Mat p R)
    (hA : (-centralMatrix (ψ 1) t 1) * evaluation p h = evaluation p h * (h^2 • A)) :
    h^2 • A = recipe p (ψ t) (ψ (-t)) (1+h • integralW p h) (integralS p h) := by
  have e := (recipe_intertwine p (ψ t) (ψ (-t)) (phase_intertwine h ψ hψ)
    (shift_intertwine h hc)).eq
  rw [recipe_matrix,hA] at e
  exact cancel_left (evaluation_det_ne h ψ hψ hne) e.symm

/-- The reduction on all finite jet rings through degree p−2. -/
theorem specialized_action [IsDomain R] (h : R) (hz : (1+h^2)^p=1) (hne : 1+h^2≠1)
    (t : ZMod p) (A : Mat p R)
    (hA : (-centralMatrix (1+h^2) t 1) * evaluation p h = evaluation p h * (h^2 • A))
    (ρ : R →+* S) (hcut : (ρ h)^(p-1)=0) :
    (ρ h)^2 • A.map ρ = recipe p ((1+(ρ h)^2)^t.val) ((1+(ρ h)^2)^(-t).val)
      (1+ρ h • truncW p S) (integralS p (ρ h)) := by
  let ψ := integralCharacter (1+h^2) hz
  have hψ : ψ 1=1+h^2 := integralCharacter_one _ _
  have hc : ∑ j ∈ Finset.range p, (1+h^2)^j=0 := by
    have hm := mul_geom_sum (1+h^2) p
    rw [hz,sub_self] at hm
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hne)
  have e := exact_action h ψ hψ (hψ ▸ hne) hc t A (by rw [hψ]; exact hA)
  let F := RingHom.mapMatrix (m:=ZMod p) ρ
  have sm (a : R) (M : Mat p R) : F (a • M) = ρ a • F M := by
    ext i j
    exact map_mul ρ a (M i j)
  have ew : F (integralW p h) = truncW p S := integralW_map h hz hne ρ hcut
  have es : F (integralS p h) = integralS p (ρ h) := integralS_map p h ρ
  have ch (i : ZMod p) : ρ (ψ i) = (1+(ρ h)^2)^i.val := by
    change ρ ((1+h^2)^i.val) = _
    simp
  simpa only [recipe,map_add,map_mul,map_pow,map_sub,map_one,sm,ew,es,ch,map_ofNat]
    using congrArg F e

end Heisenberg.ScaledGrid
