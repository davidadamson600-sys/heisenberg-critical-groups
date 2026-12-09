import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GeomSum
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Heisenberg.SpectralLattice

open Polynomial

variable {R : Type*} [CommRing R]

/-- In the scaled coordinate w = (z-1)/h with h² = ζ-1, the Schrödinger
translation sends w to (1+h²)w+h. Its first-order part on every polynomial
is differentiation, integrally and before reduction to the p-dimensional lattice. -/
theorem scaled_shift (h : R) (f : R[X]) :
    ∃ g : R[X], f.comp (X + C h + (C h)^2*X) =
      f+C h*f.derivative+(C h)^2*g := by
  let s : R[X] := X+C h+(C h)^2*X
  change ∃ g, f.comp s = f+C h*f.derivative+(C h)^2*g
  induction f using Polynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add f g hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    exact ⟨a+b, by rw [add_comp,ha,hb,derivative_add]; ring⟩
  | monomial n a ih =>
    let f : R[X] := C a * X^n
    change ∃ g, f.comp s = f+C h*f.derivative+(C h)^2*g at ih
    obtain ⟨g,hg⟩ := ih
    rw [pow_succ,←mul_assoc]
    change ∃ b, (f*X).comp s = f*X + C h*(f*X).derivative+(C h)^2*b
    refine ⟨f*X+f.derivative+C h*f.derivative*X+g*s,?_⟩
    rw [mul_comp, X_comp, hg, derivative_mul (f:=f) (g:=X), derivative_X]
    dsimp only [s]
    ring

/-- A unit infinitesimally congruent to 1 contributes to the signed Laplacian
at second order; the exact factorization works on the integral lattice. -/
theorem symmetric_difference {S : Type*} [Ring S] [Algebra R S]
    (h : R) (U : Sˣ) (D : S) (hu : (↑U:S)-1=h • D) :
    (↑U:S)+(↑U⁻¹:S)-2 = h^2 • (D*D*(↑U⁻¹:S)) := by
  calc
    (↑U:S)+(↑U⁻¹:S)-2 = ((↑U:S)-1)*((↑U:S)-1)*(↑U⁻¹:S) := by
      simp only [sub_mul,mul_sub,mul_one,one_mul,mul_assoc,Units.mul_inv,sub_add_cancel]
      rw [show (2:S)=1+1 by norm_num]
      abel
    _ = _ := by simp only [hu,smul_mul_assoc,mul_smul_comm,smul_smul,pow_two]

/-- The integral values of w=(z-1)/h on the p character points, written
without division so that the construction works over an arbitrary ring. -/
def grid {p : ℕ} (h : R) (i : ZMod p) : R := h*∑ n ∈ Finset.range i.val, (1+h^2)^n

theorem grid_phase {p : ℕ} (h : R) (i : ZMod p) :
    (1+h^2)^i.val = 1+h*grid h i := by
  have e := mul_geom_sum (1+h^2) i.val
  simp only [add_sub_cancel_left] at e
  dsimp [grid]
  linear_combination -e

theorem grid_shift {p : ℕ} [Fact p.Prime] (h : R)
    (hcycl : ∑ n ∈ Finset.range p, (1+h^2)^n = 0) (i : ZMod p) :
    grid h (i+1) = (1+h^2)*grid h i+h := by
  let ζ := 1+h^2
  have step : h*(∑ n ∈ Finset.range (i.val+1), ζ^n) =
      ζ*(h*∑ n ∈ Finset.range i.val, ζ^n)+h := by rw [geom_sum_succ]; ring
  have hval : (i+1).val=(i.val+1)%p := by
    rw [ZMod.val_add,ZMod.val_one'' (Fact.out (p:=p.Prime)).ne_one]
  dsimp only [grid]
  change h*(∑ n ∈ Finset.range (i+1).val, ζ^n) = _
  rw [hval]
  by_cases hi : i.val+1<p
  · rw [Nat.mod_eq_of_lt hi]
    exact step
  · have hv := ZMod.val_lt i
    have he : i.val+1=p := by omega
    rw [he] at step ⊢
    simpa [hcycl,ζ] using step

/-- The lifted cyclic shift acts on evaluations on the actual p-point grid
as 1+h·d/dw modulo h², with an integral polynomial remainder. -/
theorem grid_shift_action {p : ℕ} [Fact p.Prime] (h : R)
    (hcycl : ∑ n ∈ Finset.range p, (1+h^2)^n = 0) (f : R[X]) :
    ∃ g : R[X], ∀ i : ZMod p, f.eval (grid h (i+1)) =
      f.eval (grid h i)+h*f.derivative.eval (grid h i)+h^2*g.eval (grid h i) := by
  obtain ⟨g,hg⟩ := scaled_shift h f
  refine ⟨g,fun i => ?_⟩
  have e := congrArg (Polynomial.eval (grid h i)) hg
  simp only [eval_comp,eval_add,eval_mul,eval_X,eval_C,eval_pow] at e
  rw [grid_shift h hcycl]
  convert e using 2
  ring

/-- The genuine diagonal phase generator acts as 1+h·w on the same evaluations. -/
theorem grid_phase_action {p : ℕ} (h : R) (f : R[X]) (i : ZMod p) :
    (1+h^2)^i.val*f.eval (grid h i) = f.eval (grid h i)+h*(X*f).eval (grid h i) := by
  rw [grid_phase,eval_mul,eval_X]; ring

end Heisenberg.SpectralLattice
