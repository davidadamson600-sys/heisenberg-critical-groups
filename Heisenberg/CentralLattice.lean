import Heisenberg.ScaledCoefficients
import Heisenberg.TreeProduct
import Heisenberg.SpectralLattice
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The small eigenline on the actual integral lattice

The scaled evaluation matrix has nonzero determinant. The second matrix used
below is unimodular over the integral coefficient ring and lifts the oscillator
basis in the residue field. These two properties are kept separate throughout.
-/

namespace Heisenberg.ScaledGrid

open SpectralLattice LadderPairing TreeProduct

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {R k : Type*} [CommRing R] [Field k]

theorem signed_mulVec (ψ : AddChar (ZMod p) R) (t : ZMod p) (f : ZMod p → R) :
    signed ψ t f = (-centralMatrix (ψ 1) t 1).mulVec f := by
  have e (z : ZMod p) : ψ 1 ^ z.val = ψ z := by
    rw [←ψ.map_nsmul_eq_pow]
    simp [nsmul_eq_mul]
  funext i
  rw [Matrix.neg_mulVec]
  simp [signed,centralMatrix,Matrix.mulVec,dotProduct,Finset.sum_sub_distrib,
    sub_mul,ite_mul,e]
  ring

/-- The exact integral intertwining identity for the graph's Fourier block. -/
theorem normalized_matrix [IsDomain R] [Algebra (ZMod p) k]
    {h : R} {ρ : R →+* k} (hρ : ρ h = 0)
    (hz : (1+h^2)^p=1) (hne : 1+h^2 ≠ 1) (t : ZMod p) :
    ∃ A : Matrix (ZMod p) (ZMod p) R, (evaluation p h).det ≠ 0 ∧
      (-centralMatrix (1+h^2) t 1) * evaluation p h = evaluation p h * (h^2 • A) ∧
      A.map ρ = LinearMap.toMatrix' (hamiltonian (p:=p) (k:=k)) := by
  let ψ := integralCharacter (1+h^2) hz
  have hψ : ψ 1 = 1+h^2 := integralCharacter_one _ _
  have hc : ∑ j ∈ Finset.range p, (1+h^2)^j = 0 := by
    have hm := mul_geom_sum (1+h^2) p
    rw [hz,sub_self] at hm
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hne)
  obtain ⟨A,hA,hr⟩ := normalized_columns hρ ψ hψ hc t
  refine ⟨A,evaluation_det_ne h ψ hψ (by rw [hψ]; exact hne),?_,hr⟩
  rw [Matrix.mul_smul]
  ext i j
  have he := congrFun (hA j) i
  rw [signed_mulVec,hψ] at he
  exact he

/-- The residual polynomial matrix is similar to the diagonal oscillator, via
the explicit eigenbasis of finite Gaussian states. -/
theorem oscillator_change [Algebra (ZMod p) k] (hp : 5≤p) (ω κ : k)
    (hω : ω^2+ω+1=0) (hnorm : κ*(ω^2-ω)=1) :
    ∃ E : Matrix (ZMod p) (ZMod p) k, E.det ≠ 0 ∧
      LinearMap.toMatrix' (hamiltonian (p:=p) (k:=k)) * E =
        E * Matrix.diagonal (oscillatorValue (p:=p) κ) := by
  let e := (stateBasis hp ω κ hω hnorm).equivFun
  let F := e.toLinearMap
  let G := e.symm.toLinearMap
  have hg : F.comp G = LinearMap.id := by
    apply LinearMap.ext
    intro f
    exact e.apply_symm_apply f
  have he : hamiltonian.comp G = G.comp (oscillator κ) := by
    apply LinearMap.ext
    intro f
    apply e.injective
    change e (hamiltonian (e.symm f)) = e (e.symm (oscillator κ f))
    have hc := state_coordinates hp ω κ hω hnorm (e.symm f)
    change e (hamiltonian (e.symm f)) = oscillator κ (e (e.symm f)) at hc
    rw [e.apply_symm_apply] at hc ⊢
    exact hc
  have hd : LinearMap.toMatrix' (oscillator (p:=p) κ) =
      Matrix.diagonal (oscillatorValue (p:=p) κ) := by
    ext i j
    by_cases hij : i=j <;> simp [oscillator,Matrix.diagonal_apply,hij]
  refine ⟨LinearMap.toMatrix' G,?_,?_⟩
  · exact Matrix.det_ne_zero_of_left_inverse
      (show LinearMap.toMatrix' F * LinearMap.toMatrix' G = 1 by
        rw [←LinearMap.toMatrix'_comp,hg,LinearMap.toMatrix'_id])
  · rw [←LinearMap.toMatrix'_comp,he,LinearMap.toMatrix'_comp,hd]

/-- A residual eigenbasis can be lifted to a unimodular integral basis. -/
theorem lift_residual_basis [IsLocalRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (E D : Matrix ι ι (IsLocalRing.ResidueField R)) (hE : E.det ≠ 0)
    (h : A.map (IsLocalRing.residue R) * E = E * D) :
    ∃ U : Matrix ι ι R, IsUnit U.det ∧ U.map (IsLocalRing.residue R) = E ∧
      (U⁻¹ * A * U).map (IsLocalRing.residue R) = D := by
  let ρ := IsLocalRing.residue R
  choose L hL using fun i j => IsLocalRing.residue_surjective (E i j)
  let U : Matrix ι ι R := L
  have he : U.map ρ = E := Matrix.ext hL
  have hu : IsUnit U.det := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [RingHom.map_det]
    change (U.map ρ).det ≠ 0
    rwa [he]
  have hi : (U⁻¹).map ρ * E = 1 := by
    rw [←he,←Matrix.map_mul,Matrix.nonsing_inv_mul _ hu]
    exact Matrix.map_one ρ (map_zero _) (map_one _)
  refine ⟨U,hu,he,?_⟩
  change (U⁻¹ * A * U).map ρ = D
  rw [Matrix.mul_assoc,Matrix.map_mul,Matrix.map_mul,he,h,←Matrix.mul_assoc,hi,Matrix.one_mul]

/-- The normalized integral central block has one distinguished residual
eigenline and a complementary inverse over the same lattice. The valuation
of its original determinant is reduced to the single scalar r. -/
theorem central_lift_in_basis [IsDomain R] [HenselianLocalRing R]
    [Algebra (ZMod p) (IsLocalRing.ResidueField R)] (hp : 5 ≤ p) (t : ZMod p)
    (h : R) (hρ : IsLocalRing.residue R h = 0) (hz : (1+h^2)^p=1) (hne : 1+h^2 ≠ 1)
    (ω κ : IsLocalRing.ResidueField R) (hω : ω^2+ω+1=0) (hnorm : κ*(ω^2-ω)=1) :
    ∃ (C U A P T : Matrix (ZMod p) (ZMod p) R) (r u : R),
      (-centralMatrix (1+h^2) t 1) * evaluation p h = evaluation p h * (h^2 • C) ∧
      C * U = U * A ∧
      IsUnit U.det ∧ IsUnit u ∧ IsLocalRing.residue R r = 0 ∧
      (evaluation p h * U).det ≠ 0 ∧
      (-centralMatrix (1+h^2) t 1) * (evaluation p h * U) = (evaluation p h * U) * (h^2 • A) ∧
      A.map (IsLocalRing.residue R) = Matrix.diagonal (oscillatorValue (p:=p) κ) ∧
      Split A (algebraMap R _ r) P T ∧
      P.map (IsLocalRing.residue R) = Matrix.diagonal (fun i => if i=middle p then 1 else 0) ∧
      (-centralMatrix (1+h^2) t 1).det = (h^2)^p * r * u := by
  obtain ⟨C,hV,hC,hbar⟩ := normalized_matrix hρ hz hne t
  obtain ⟨E,hE,hdiag⟩ := oscillator_change hp ω κ hω hnorm
  rw [←hbar] at hdiag
  obtain ⟨U,hU,_,hA⟩ := lift_residual_basis C E _ hE hdiag
  let A := U⁻¹ * C * U
  have hκ : κ ≠ 0 := by rintro rfl; simp at hnorm
  obtain ⟨r,P,T,hr,hS,hP,u,hu,hdet⟩ := oscillator_lift_det hp κ hκ A hA
  let V := evaluation p h * U
  let J := -centralMatrix (1+h^2) t 1
  have hv : V.det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hV hU.ne_zero
  have he : J * V = V * (h^2 • A) := by
    dsimp only [J,V,A]
    rw [←Matrix.mul_assoc,hC,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_assoc,Matrix.mul_assoc,←Matrix.mul_assoc U,←Matrix.mul_assoc U,
      Matrix.mul_nonsing_inv U hU,Matrix.one_mul]
  have hconj : C * U = U * A := by
    dsimp only [A]
    rw [←Matrix.mul_assoc U,←Matrix.mul_assoc U,Matrix.mul_nonsing_inv U hU,Matrix.one_mul]
  refine ⟨C,U,A,P,T,r,u,hC,hconj,hU,hu,hr,hv,he,hA,hS,hP,?_⟩
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul J V,Matrix.det_mul V (h^2 • A),Matrix.det_smul,ZMod.card,hdet,mul_comm J.det] at hd
  exact (mul_left_cancel₀ hv hd).trans (mul_assoc _ _ _).symm

theorem central_lift [IsDomain R] [HenselianLocalRing R]
    [Algebra (ZMod p) (IsLocalRing.ResidueField R)] (hp : 5 ≤ p) (t : ZMod p)
    (h : R) (hρ : IsLocalRing.residue R h = 0) (hz : (1+h^2)^p=1) (hne : 1+h^2 ≠ 1)
    (ω κ : IsLocalRing.ResidueField R) (hω : ω^2+ω+1=0) (hnorm : κ*(ω^2-ω)=1) :
    ∃ (U A P T : Matrix (ZMod p) (ZMod p) R) (r u : R),
      IsUnit U.det ∧ IsUnit u ∧ IsLocalRing.residue R r = 0 ∧
      (evaluation p h * U).det ≠ 0 ∧
      (-centralMatrix (1+h^2) t 1) * (evaluation p h * U) = (evaluation p h * U) * (h^2 • A) ∧
      A.map (IsLocalRing.residue R) = Matrix.diagonal (oscillatorValue (p:=p) κ) ∧
      Split A (algebraMap R _ r) P T ∧
      P.map (IsLocalRing.residue R) = Matrix.diagonal (fun i => if i=middle p then 1 else 0) ∧
      (-centralMatrix (1+h^2) t 1).det = (h^2)^p * r * u := by
  obtain ⟨_,U,A,P,T,r,u,_,_,hs⟩ := central_lift_in_basis hp t h hρ hz hne ω κ hω hnorm
  exact ⟨U,A,P,T,r,u,hs⟩

end Heisenberg.ScaledGrid
