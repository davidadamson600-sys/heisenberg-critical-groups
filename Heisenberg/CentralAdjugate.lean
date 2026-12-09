import Heisenberg.CentralLattice

/-!
# Integral adjugates of the normalized central blocks

Intertwining by the evaluation matrix requires cancellation of its nonzero
determinant only in the original domain. Reduction is applied to the normalized
adjugate, without ever requiring the evaluation matrix to invert modulo h.
-/

namespace Heisenberg.ScaledGrid

open Matrix LadderPairing TreeProduct

variable {ι R k : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Field k]

/-- Intertwining over a domain, with no unimodularity assumption on V. -/
theorem adjugate_intertwine [IsDomain R] {A B V : Matrix ι ι R} (hV : V.det ≠ 0)
    (e : A * V = V * B) : adjugate A * V = V * adjugate B := by
  have he := congrArg Matrix.adjugate e
  rw [adjugate_mul_distrib,adjugate_mul_distrib] at he
  have eq := congrArg (fun M => V * M * V) he
  dsimp only at eq
  rw [←Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,
    Matrix.mul_assoc,Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.mul_smul] at eq
  ext i j
  exact mul_left_cancel₀ hV (congrArg (fun M : Matrix ι ι R => M i j) eq)

private theorem diagonal_adjugate_symbol (d : ι → k) (o : ι) (hz : ∀ i, d i=0 ↔ i=o) :
    ∃ c : k, c ≠ 0 ∧ ∃ P T : Matrix ι ι k,
      diagonal d * P = 0 ∧ diagonal d * T = 1-P ∧ adjugate (diagonal d) = c • P := by
  let c := ∏ j ∈ Finset.univ.erase o, d j
  let e := fun i : ι => if i=o then (1:k) else 0
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    mt (hz j).mp (Finset.mem_erase.mp hj).1
  refine ⟨c,hc,diagonal e,diagonal (fun i => (d i)⁻¹),?_,?_,?_⟩
  · rw [diagonal_mul_diagonal]
    ext i j
    by_cases hi : i=o
    · subst i; simp [diagonal_apply,(hz o).mpr rfl]
    · simp [diagonal_apply,e,hi]
  · rw [diagonal_mul_diagonal]
    ext i j
    by_cases hi : i=o
    · subst i; simp [diagonal_apply,e,Matrix.one_apply,(hz o).mpr rfl]
    · simp [diagonal_apply,e,hi,Matrix.one_apply,mul_inv_cancel₀ (mt (hz i).mp hi)]
  · rw [adjugate_diagonal]
    ext i j
    by_cases hi : i=o
    · subst i; simp [diagonal_apply,e,c]
    · have h0 : (∏ j ∈ Finset.univ.erase i, d j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi,Finset.mem_univ o⟩) ((hz o).mpr rfl)
      simp [diagonal_apply,e,hi,h0]

/-- The same statement in any coordinates related by an invertible
change of basis. The scalar is the product of the nonzero diagonal entries. -/
theorem adjugate_simple_kernel (A V : Matrix ι ι k) (d : ι → k) (o : ι)
    (hV : V.det ≠ 0) (h : A * V = V * diagonal d) (hz : ∀ i, d i=0 ↔ i=o) :
    ∃ c : k, c ≠ 0 ∧ ∃ P T : Matrix ι ι k,
      A * P = 0 ∧ A * T = 1-P ∧ adjugate A = c • P := by
  obtain ⟨c,hc,P,T,hP,hT,hcP⟩ := diagonal_adjugate_symbol d o hz
  have hU := isUnit_iff_ne_zero.mpr hV
  refine ⟨c,hc,V * P * V⁻¹,V * T * V⁻¹,?_,?_,?_⟩
  · rw [←Matrix.mul_assoc,←Matrix.mul_assoc,h,Matrix.mul_assoc V,hP,Matrix.mul_zero,Matrix.zero_mul]
  · rw [←Matrix.mul_assoc,←Matrix.mul_assoc,h,Matrix.mul_assoc V,hT,Matrix.mul_sub,Matrix.mul_one,
      Matrix.sub_mul,Matrix.mul_nonsing_inv V hU]
  · have e := adjugate_intertwine hV h
    rw [hcP,Matrix.mul_smul] at e
    rw [←Matrix.mul_nonsing_inv_cancel_right V (adjugate A) hU,e,Matrix.smul_mul]

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k]

/-- The residue of the integral adjugate is a nonzero scalar multiple of
the stationary projector in the original monomial coordinates. -/
theorem adjugate_symbol (hp : 5 ≤ p) (ω κ : k) (hω : ω^2+ω+1=0) (hnorm : κ*(ω^2-ω)=1)
    (ρ : R →+* k) (A : Matrix (ZMod p) (ZMod p) R)
    (hA : A.map ρ = LinearMap.toMatrix' hamiltonian) :
    ∃ c : k, c ≠ 0 ∧ ∃ E T : Module.End k (ZMod p → k),
      hamiltonian * E = 0 ∧ hamiltonian * T = 1 - E ∧
        (adjugate A).map ρ = c • LinearMap.toMatrix' E := by
  have hκ : κ ≠ 0 := by rintro rfl; simp at hnorm
  obtain ⟨V,hV,h⟩ := oscillator_change hp ω κ hω hnorm
  obtain ⟨c,hc,P,T,hP,hT,he⟩ := adjugate_simple_kernel _ _ _ (middle p) hV h
    (oscillator_zero_iff hp hκ)
  refine ⟨c,hc,Matrix.toLin' P,Matrix.toLin' T,?_,?_,?_⟩
  · apply LinearMap.toMatrix'.injective
    rw [LinearMap.toMatrix'_mul,LinearMap.toMatrix'_toLin',map_zero,hP]
  · apply LinearMap.toMatrix'.injective
    rw [LinearMap.toMatrix'_mul,LinearMap.toMatrix'_toLin',map_sub,LinearMap.toMatrix'_one,
      LinearMap.toMatrix'_toLin',hT]
  · change ρ.mapMatrix (adjugate A) = _
    rw [RingHom.map_adjugate,RingHom.mapMatrix_apply,hA,he,LinearMap.toMatrix'_toLin']

/-- Both integral identities and the leading projector hold for one and
the same normalized matrix of the actual central Fourier block. -/
theorem normalized_adjugate [IsDomain R] (hp : 5 ≤ p) (ω κ : k)
    (hω : ω^2+ω+1=0) (hnorm : κ*(ω^2-ω)=1) (ρ : R →+* k) (h : R) (hρ : ρ h=0)
    (hz : (1+h^2)^p=1) (hne : 1+h^2 ≠ 1) (t : ZMod p) :
    ∃ A : Matrix (ZMod p) (ZMod p) R, (evaluation p h).det ≠ 0 ∧
      (-centralMatrix (1+h^2) t 1) * evaluation p h = evaluation p h * (h^2 • A) ∧
      adjugate (-centralMatrix (1+h^2) t 1) * evaluation p h =
        evaluation p h * ((h^2)^(p-1) • adjugate A) ∧
      A.map ρ = LinearMap.toMatrix' hamiltonian ∧
      ∃ c : k, c ≠ 0 ∧ ∃ E T : Module.End k (ZMod p → k),
        hamiltonian * E = 0 ∧ hamiltonian * T = 1 - E ∧
          (adjugate A).map ρ = c • LinearMap.toMatrix' E := by
  obtain ⟨A,hV,he,hA⟩ := normalized_matrix hρ hz hne t
  refine ⟨A,hV,he,?_,hA,adjugate_symbol hp ω κ hω hnorm ρ A hA⟩
  rw [adjugate_intertwine hV he,adjugate_smul,ZMod.card]

end Heisenberg.ScaledGrid
