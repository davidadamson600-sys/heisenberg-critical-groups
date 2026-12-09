import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace Heisenberg

universe u

open Polynomial in
/-- A coefficient field in which the two conjugate graph directions split.
No algebraic closure is required. -/
theorem splitting_field (k : Type u) [Field k] :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K), ∃ ω : K, ω^2+ω+1=0 := by
  let r : Polynomial k := Polynomial.X^2+Polynomial.X+1
  have hr : r.natDegree=2 := by
    unfold r
    rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_add_eq_left_of_natDegree_lt,
      natDegree_X_pow]
    · simp
    · rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hunit : ¬ IsUnit r := by
    intro h
    have hh := natDegree_eq_zero_of_isUnit h
    omega
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal (Ideal.span {r})
    (mt Ideal.span_singleton_eq_top.mp hunit)
  letI : M.IsMaximal := hM
  let K := Polynomial k ⧸ M
  letI : Field K := Ideal.Quotient.field M
  let ω : K := Ideal.Quotient.mk M Polynomial.X
  have hω : ω^2+ω+1=0 := by
    have h : Ideal.Quotient.mk M r=0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (Set.mem_singleton _)))
    simpa [r,ω] using h
  exact ⟨K,inferInstance,inferInstance,ω,hω⟩

end Heisenberg
