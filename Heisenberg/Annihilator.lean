import Heisenberg.Primary
import Mathlib.Data.Nat.Factorization.Basic

namespace Heisenberg

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev MatrixCoker (A : Matrix ι ι ℤ) := (ι → ℤ) ⧸ LinearMap.range A.mulVecLin

/-- An integer scalar annihilates an integral cokernel exactly when its scalar
matrix factors through the presentation over the integers. -/
theorem coker_annihilator_iff (A : Matrix ι ι ℤ) (n : ℕ) :
    (∀ z : MatrixCoker A, n • z = 0) ↔
      ∃ B : Matrix ι ι ℤ, A*B = n • (1 : Matrix ι ι ℤ) := by
  classical
  constructor
  · intro hall
    let col (j : ι) : ι → ℤ := Pi.single j 1
    have cols (j : ι) : n • col j ∈ LinearMap.range A.mulVecLin := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      exact hall (Submodule.Quotient.mk (col j))
    choose b hb using cols
    refine ⟨fun i j => b j i, ?_⟩
    ext i j
    have h := congrFun (hb j) i
    change (∑ k, A i k * b j k) = _
    change (∑ k, A i k * b j k) = n • col j i at h
    rw [h]
    by_cases hij : i=j <;> simp [col, Matrix.one_apply, Pi.single_apply, hij, Ne.symm]
  · rintro ⟨B,hB⟩ z
    refine Submodule.Quotient.induction_on _ z ?_
    intro x
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨B.mulVecLin x, ?_⟩
    change A.mulVec (B.mulVec x) = n • x
    rw [Matrix.mulVec_mulVec, hB, Matrix.smul_mulVec_assoc, Matrix.one_mulVec]

/-- Clearing only denominators prime to p gives an exact integral test for the
annihilator of the p-primary subgroup. -/
theorem primary_annihilator_iff_matrix {p : ℕ} [hp : Fact p.Prime] (A : Matrix ι ι ℤ)
    [Finite (MatrixCoker A)] (n : ℕ) :
    (∀ z : pPrimary p (MatrixCoker A), n • z = 0) ↔
      ∃ b : ℕ, ¬p ∣ b ∧ ∃ B : Matrix ι ι ℤ, A*B = (n*b) • (1 : Matrix ι ι ℤ) := by
  constructor
  · intro hann
    let N := Nat.card (MatrixCoker A)
    let b := N / p^(N.factorization p)
    have hN : N ≠ 0 := Nat.card_pos.ne'
    have hb : ¬ p ∣ b := Nat.not_dvd_ordCompl hp.out hN
    have hprod : p^(N.factorization p)*b = N := Nat.ordProj_mul_ordCompl_eq_self N p
    refine ⟨b,hb,(coker_annihilator_iff A (n*b)).mp ?_⟩
    intro x
    have hx : b • x ∈ pPrimary p (MatrixCoker A) := by
      refine ⟨N.factorization p,?_⟩
      rw [← mul_smul,hprod]
      exact card_nsmul_eq_zero'
    rw [mul_smul]
    exact congrArg Subtype.val (hann ⟨b • x,hx⟩)
  · rintro ⟨b,hb,B,hB⟩ z
    have hall := (coker_annihilator_iff A (n*b)).mpr ⟨B,hB⟩
    obtain ⟨i,hi⟩ := (mem_primary_iff_order z.val).mp z.property
    have hd := addOrderOf_dvd_of_nsmul_eq_zero (hall z.val)
    rw [hi] at hd
    have hc : (p^i).Coprime b := (hp.out.coprime_iff_not_dvd.mpr hb).pow_left i
    have hn : p^i ∣ n := hc.dvd_of_dvd_mul_right hd
    apply Subtype.ext
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (hi ▸ hn)

end Matrix
end Heisenberg
