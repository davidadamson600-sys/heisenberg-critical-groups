import Heisenberg.LadderPairing
import Heisenberg.GridNodes
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Integral coefficient matrix of the normalized block

The monic nodal relation, rather than interpolation over the fraction field,
keeps every normalized coefficient integral. It reduces to X^p, and so
multiplication and differentiation give exactly the two truncated ladders.
-/

namespace Heisenberg.ScaledGrid

open Polynomial SpectralLattice LadderPairing

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {R k : Type*} [CommRing R] [Field k]

theorem evaluation_det_ne [IsDomain R] (h : R) (ψ : AddChar (ZMod p) R)
    (hψ : ψ 1 = 1+h^2) (hne : ψ 1 ≠ 1) : (evaluation p h).det ≠ 0 := by
  let x : Fin p → R := grid h ∘ exponents p
  have e : (evaluation p h).submatrix (exponents p) (exponents p) = Matrix.vandermonde x := by
    ext i j
    simp [evaluation,Matrix.vandermonde_apply,x,exponents_val]
  rw [←Matrix.det_submatrix_equiv_self (exponents p) (evaluation p h),e]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr
    ((grid_injective h ψ hψ hne).comp (exponents p).injective)

variable [Algebra (ZMod p) k]

theorem coeffs_X (f : k[X]) : coeffs (X*f) = raise (p:=p) (coeffs f) := by
  funext i
  change (X*f).coeff i.val = if i=0 then 0 else f.coeff (i-1).val
  by_cases hi : i=0
  · subst i
    simp
  · have ha : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_eq_zero i).not.mpr hi)
    have hb : i.val-1 < p := lt_of_le_of_lt (Nat.sub_le _ _) i.val_lt
    have he : (i-1).val = i.val-1 := by
      have hval := ZMod.val_natCast_of_lt hb
      rw [Nat.cast_sub ha,Nat.cast_one,ZMod.natCast_zmod_val] at hval
      exact hval
    rw [if_neg hi,he,←pow_one (X : k[X]),coeff_X_pow_mul',if_pos ha]

theorem coeffs_derivative (f : k[X]) :
    coeffs (derivative f) = lower (p:=p) (1:k) (coeffs f) := by
  funext i
  change (derivative f).coeff i.val =
    1 * algebraMap (ZMod p) k (i+1) * f.coeff (i+1).val
  have hz : (i+1 : ZMod p) = ((i.val+1 : ℕ) : ZMod p) := by simp
  rw [coeff_derivative,one_mul]
  by_cases he : i.val+1 < p
  · rw [hz,ZMod.val_natCast_of_lt he,map_natCast,Nat.cast_add,Nat.cast_one,mul_comm]
  · have hi := i.val_lt
    have hp : i.val+1=p := by omega
    have h0 := map_natCast (algebraMap (ZMod p) k) p
    rw [ZMod.natCast_self,map_zero] at h0
    have h1 : (i.val:k)+1=0 := by
      rw [←Nat.cast_succ,show i.val.succ=p from hp,←h0]
    rw [h1,mul_zero,hz,hp,ZMod.natCast_self,map_zero,zero_mul]

theorem coeffs_add (f g : k[X]) :
    (coeffs (f+g) : ZMod p → k) = coeffs f + coeffs g := by
  funext i
  exact coeff_add _ _ _

/-- The second-order polynomial obtained from the actual graph acts on residues
by the coefficient-space Hamiltonian, including both endpoints of the ladder. -/
theorem coeffs_principal (f : k[X]) :
    coeffs (principal f) = hamiltonian (p:=p) (coeffs f) := by
  simp only [principal,coeffs_add,coeffs_X,coeffs_derivative,hamiltonian,pow_two,
    LinearMap.add_apply,Module.End.mul_apply]

theorem coeffs_monomial (j : ZMod p) : coeffs (X^j.val : k[X]) = (fun i => if i=j then 1 else 0) := by
  funext i
  simp [coeffs,coeff_X_pow,(ZMod.val_injective p).eq_iff]

/-- The full integral action and the full oscillator reduction are simultaneous.
A is the normalized coefficient matrix, not the character-coordinate matrix. -/
theorem normalized_columns [Nontrivial R] {h : R} {ρ : R →+* k} (hρ : ρ h = 0)
    (ψ : AddChar (ZMod p) R) (hψ : ψ 1 = 1+h^2)
    (hc : ∑ j ∈ Finset.range p, (1+h^2)^j = 0) (t : ZMod p) :
    ∃ A : Matrix (ZMod p) (ZMod p) R,
      (∀ j : ZMod p, signed ψ t (fun i => evaluation p h i j) =
        h^2 • (fun i => (evaluation p h * A) i j)) ∧
      A.map ρ = LinearMap.toMatrix' (hamiltonian (p:=p) (k:=k)) := by
  choose f hf cf using fun j : ZMod p => signed_normalization hρ ψ hψ hc t (X^j.val)
  choose g dg eg cg using fun j : ZMod p => condense p hρ (f j)
  let A : Matrix (ZMod p) (ZMod p) R := fun i j => coeffs (g j) i
  refine ⟨A,?_,?_⟩
  · intro j
    have e : (fun i => (evaluation p h * A) i j) = values h (f j) :=
      (evaluation_coeffs h (g j) (dg j)).trans (eg j)
    rw [e]
    have he : (fun i => evaluation p h i j) = values h (X ^ j.val) := by
      funext i
      simp only [values,eval_pow,eval_X,evaluation]
    rw [he]
    exact hf j
  · ext i j
    change ρ ((g j).coeff i.val) = _
    rw [←coeff_map]
    change coeffs ((g j).map ρ) i = _
    rw [cg,cf,coeffs_principal,Polynomial.map_pow,Polynomial.map_X,coeffs_monomial,
      LinearMap.toMatrix'_apply]

end Heisenberg.ScaledGrid
