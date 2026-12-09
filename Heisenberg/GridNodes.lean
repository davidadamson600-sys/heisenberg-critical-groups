import Heisenberg.GridAlgebra
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div
import Heisenberg.ScaledGrid
import Mathlib.Algebra.Field.ZMod

namespace Heisenberg.ScaledGrid

open Polynomial SpectralLattice

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {R k : Type*} [CommRing R] [Field k]

/-- Integral character attached to a root, before passing to the fraction field. -/
def integralCharacter (ζ : R) (hz : ζ^p = 1) : AddChar (ZMod p) R where
  toFun x := ζ^x.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    have hmod (n : ℕ) : ζ^(n%p) = ζ^n := by
      calc
        ζ^(n%p) = ζ^(n%p + p*(n/p)) := by simp [pow_add,pow_mul,hz]
        _ = ζ^n := by rw [Nat.mod_add_div]
    rw [ZMod.val_add,hmod,pow_add]

theorem integralCharacter_one (ζ : R) (hz : ζ^p=1) :
    integralCharacter ζ hz 1 = ζ := by
  change ζ^(1:ZMod p).val = ζ
  rw [ZMod.val_one'' (Fact.out : p.Prime).ne_one,pow_one]

/-- Vandermonde matrix taking the coefficients in the scaled basis to grid values. -/
def evaluation (p : ℕ) [Fact p.Prime] (h : R) : Matrix (ZMod p) (ZMod p) R :=
  fun i j => grid h i ^ j.val

theorem grid_injective (h : R) (ψ : AddChar (ZMod p) R) (hψ : ψ 1 = 1+h^2)
    (hne : ψ 1 ≠ 1) : Function.Injective (grid (p:=p) h) := by
  intro a b hab
  by_contra h
  have e : ψ a = ψ b := by rw [phase_value ψ hψ a,phase_value ψ hψ b,hab]
  have d : ψ (a-b) = 1 := by
    rw [sub_eq_add_neg,ψ.map_add_eq_mul,e,←ψ.map_add_eq_mul,add_neg_cancel,ψ.map_zero_eq_one]
  let x := (a-b)⁻¹
  have f := ψ.map_nsmul_eq_pow x.val (a-b)
  rw [nsmul_eq_mul,ZMod.natCast_zmod_val,show x*(a-b)=1 from inv_mul_cancel₀ (sub_ne_zero.mpr h),
    d,one_pow] at f
  exact hne f

/-- The polynomial vanishing on the entire grid. -/
noncomputable def nodes (p : ℕ) [Fact p.Prime] (h : R) : R[X] :=
  ∏ i : ZMod p, (X-C (grid h i))

theorem nodes_monic (p : ℕ) [Fact p.Prime] (h : R) : (nodes p h).Monic :=
  monic_prod_X_sub_C _ _

theorem nodes_degree [Nontrivial R] (p : ℕ) [Fact p.Prime] (h : R) :
    (nodes p h).natDegree = p := by
  simp [nodes]

theorem nodes_eval (h : R) (i : ZMod p) : (nodes p h).eval (grid h i) = 0 := by
  rw [nodes,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem nodes_reduce (p : ℕ) [Fact p.Prime] {h : R} {ρ : R →+* k} (hρ : ρ h = 0) :
    (nodes p h).map ρ = X^p := by
  simp [nodes,Polynomial.map_prod,grid,hρ]

def coeffs (f : R[X]) (i : ZMod p) : R := f.coeff i.val

/-- Reducing a polynomial to p coefficients preserves all values on the scaled
grid and preserves all coefficients of degree less than p after reduction. -/
theorem condense [Nontrivial R] (p : ℕ) [Fact p.Prime] {h : R} {ρ : R →+* k}
    (hρ : ρ h = 0) (f : R[X]) :
    ∃ g : R[X], g.natDegree < p ∧ (values h g : ZMod p → R) = values h f ∧
        (coeffs (g.map ρ) : ZMod p → k) = coeffs (f.map ρ) := by
  have ne : nodes p h ≠ 1 := by
    intro he
    have hh := nodes_degree p h
    rw [he,natDegree_one] at hh
    exact (Fact.out : p.Prime).ne_zero hh.symm
  have hm := nodes_monic p h
  refine ⟨f %ₘ nodes p h,?_,?_,?_⟩
  · simpa only [nodes_degree] using natDegree_modByMonic_lt f hm ne
  · funext i
    simp [values,modByMonic_eq_sub_mul_div f hm,nodes_eval]
  · funext i
    rw [modByMonic_eq_sub_mul_div f hm,Polynomial.map_sub,Polynomial.map_mul,nodes_reduce p hρ]
    simp [coeffs,coeff_X_pow_mul',not_le.mpr i.val_lt]

/-- Reconstruction in the integral basis, with no division by grid differences. -/
theorem evaluation_coeffs (h : R) (f : R[X]) (hf : f.natDegree < p) :
    (evaluation p h).mulVec (coeffs f) = values h f := by
  funext i
  change (∑ j : ZMod p, grid h i ^ j.val * f.coeff j.val) = f.eval (grid h i)
  rw [←(exponents p).sum_comp (fun j => grid h i ^ j.val * f.coeff j.val),
    eval_eq_sum_range' hf,←Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => by rw [exponents_val,mul_comm]

end Heisenberg.ScaledGrid
