import Heisenberg.GridNodes
import Heisenberg.CyclotomicTrace
import Mathlib.LinearAlgebra.Lagrange

/-!
# The higher-order relation of the scaled grid

For h² = ζ−1 the exact grid polynomial is congruent to X^p modulo h^(p−1).
This gives the truncation used in the central-eigenvalue computation with no
division by h in any coefficient ring where h has become nilpotent.
-/

namespace Heisenberg.ScaledGrid

open Polynomial SpectralLattice

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]

/-- In a domain with a nontrivial root 1+h², the integer p is a multiple of
h^(2(p−1)). The witness is obtained in the integral ring. -/
theorem ramification (h : R) (hz : (1+h^2)^p=1) (hne : 1+h^2≠1) :
    ∃ u : R, (p:R) = u * (h^(p-1))^2 := by
  have hc : ∑ j ∈ Finset.range p, (1+h^2)^j = 0 := by
    have hm := mul_geom_sum (1+h^2) p
    rw [hz,sub_self] at hm
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hne)
  obtain ⟨U,hU⟩ := CyclotomicTrace.ramification_witness p (RingHom.id R)
  refine ⟨U.eval₂ (RingHom.id R) (1+h^2),?_⟩
  rw [hU _ hc,add_sub_cancel_left,←pow_mul,←pow_mul,Nat.mul_comm 2]

/-- The p-th power of the grid coordinate is divisible by h^(p−1) as a
polynomial function, with one integral polynomial witness on the whole grid. -/
theorem top_power (h : R) (hz : (1+h^2)^p=1) (hne : 1+h^2≠1) :
    ∃ G : R[X], ∀ i : ZMod p, (grid h i)^p + h^(p-1)*G.eval (grid h i) = 0 := by
  obtain ⟨u,hu⟩ := ramification h hz hne
  obtain ⟨B,hB⟩ := CyclotomicTrace.eisenstein_shape p
  let b := B.map (Int.castRingHom R)
  let G := C u * X * (1+C h*X*b.comp (1+C h*X))
  have hb : (∑ i ∈ Finset.range p, X^i : R[X]) =
      (X-1)^(p-1)+C (p:R)*(1+(X-1)*b) := by
    simpa [b,Polynomial.map_sum] using congrArg (Polynomial.map (Int.castRingHom R)) hB
  have hh : h ≠ 0 := by rintro rfl; simp at hne
  have hpw : h^(p-1)*h = h^p := by rw [←pow_succ,Nat.sub_add_cancel hp.out.one_le]
  have hpz : h*(p:R) = h^p*h^(p-1)*u := by
    rw [hu]
    calc
      _ = h^(p-1)*h*h^(p-1)*u := by ring
      _ = _ := by rw [hpw]
  refine ⟨G,fun i => ?_⟩
  let x := grid h i
  have hr : (1+h*x)^p = 1 := by
    dsimp only [x]
    rw [←grid_phase,←pow_mul,Nat.mul_comm,pow_mul,hz,one_pow]
  have he := congrArg (Polynomial.eval (1+h*x)) hb
  simp only [Polynomial.eval_finset_sum,eval_pow,eval_X,eval_add,eval_mul,eval_sub,
    eval_one,eval_C,add_sub_cancel_left] at he
  have e := mul_geom_sum (1+h*x) p
  rw [he,hr,sub_self,add_sub_cancel_left,mul_add,←pow_succ',Nat.sub_add_cancel hp.out.one_le,
    mul_pow] at e
  apply mul_left_cancel₀ (pow_ne_zero p hh)
  change h^p*(x^p+h^(p-1)*G.eval x) = h^p*0
  rw [mul_zero]
  calc
    _ = h^p*x^p + h^p*h^(p-1)*u*x*(1+h*x*b.eval (1+h*x)) := by
      simp only [G,eval_mul,eval_add,eval_one,eval_C,eval_X,eval_comp]
      ring
    _ = 0 := by rw [←hpz]; linear_combination e

/-- The monic relation is X^p up to an integral correction divisible by h^(p−1). -/
theorem nodes_precision (h : R) (hz : (1+h^2)^p=1) (hne : 1+h^2≠1) :
    ∃ g : R[X], g.natDegree < p ∧ nodes p h = X^p+C (h^(p-1))*g := by
  let ψ := integralCharacter (1+h^2) hz
  have hψ : ψ 1 = 1+h^2 := integralCharacter_one _ _
  have inj := grid_injective h ψ hψ (by rw [hψ]; exact hne)
  obtain ⟨G,hG⟩ := top_power h hz hne
  let g := G %ₘ nodes p h
  have hm := nodes_monic p h
  have hg : g.natDegree < p := by
    have ne : nodes p h ≠ 1 := by
      intro he
      have hh := nodes_degree p h
      rw [he,natDegree_one] at hh
      exact hp.out.ne_zero hh.symm
    simpa only [nodes_degree,g] using natDegree_modByMonic_lt G hm ne
  have dn : (nodes p h).degree = (p:WithBot ℕ) := by
    rw [degree_eq_natDegree hm.ne_zero,nodes_degree]
  refine ⟨g,hg,eq_add_of_sub_eq' ?_⟩
  apply eq_of_degrees_lt_of_eval_index_eq Finset.univ inj.injOn
  · rw [Finset.card_univ,ZMod.card,←dn]
    exact degree_sub_lt (by rw [dn,degree_X_pow]) hm.ne_zero
      (by rw [hm.leadingCoeff,leadingCoeff_X_pow])
  · rw [Finset.card_univ,ZMod.card,←dn]
    apply degree_lt_degree
    rw [nodes_degree]
    exact (natDegree_C_mul_le _ _).trans_lt hg
  · intro i _
    have heg : g.eval (grid h i) = G.eval (grid h i) := by
      simp only [g,modByMonic_eq_sub_mul_div G hm,eval_sub,eval_mul,nodes_eval,zero_mul,sub_zero]
    rw [eval_sub,nodes_eval,eval_pow,eval_X,eval_mul,eval_C,heg]
    linear_combination -(hG i)

/-- Every coefficient specialization killing h^(p−1) sees the exact truncated
polynomial algebra, independently of the chosen residual characteristic field. -/
theorem nodes_truncated (h : R) (hz : (1+h^2)^p=1) (hne : 1+h^2≠1)
    (ρ : R →+* S) (hcut : (ρ h)^(p-1)=0) :
    (nodes p h).map ρ = X^p ∧ (p:S)=0 := by
  obtain ⟨g,_,hg⟩ := nodes_precision h hz hne
  obtain ⟨u,hu⟩ := ramification h hz hne
  constructor
  · rw [hg,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
      Polynomial.map_X,map_pow,hcut,map_zero,zero_mul,add_zero]
  · simpa [hcut] using congrArg ρ hu

theorem nodes_tenth (hp11 : 11 ≤ p) (h : R) (hz : (1+h^2)^p=1) (hne : 1+h^2≠1)
    (ρ : R →+* S) (hcut : (ρ h)^10=0) :
    (nodes p h).map ρ = X^p ∧ (p:S)=0 := by
  apply nodes_truncated h hz hne ρ
  rw [show p-1=10+(p-11) by omega,pow_add,hcut,zero_mul]

end Heisenberg.ScaledGrid
