import Heisenberg.GraphMiddle

namespace Heisenberg.GraphRows

open AbelianPairing GraphPairings InversePairing Fourier

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K] {t : ZMod p}
  {C : (Vertex p → ℤ) → (Vertex p → ℤ) → ZMod p}

private theorem pairing_symmetric (hp : 5≤p) (t : ZMod p) (x y : Source p) :
    pairing t (castDiv K x) (castDiv K y) = pairing t (castDiv K y) (castDiv K x) := by
  let a := potential t (castDiv K x)
  let b := potential t (castDiv K y)
  have ha : (scalarLap t).mulVec a=castDiv K x := solve_lap hp t _ (cast_sum x)
  have hb : (scalarLap t).mulVec b=castDiv K y := solve_lap hp t _ (cast_sum y)
  change (∑ i, castDiv K x i*b i) = ∑ i, castDiv K y i*a i
  rw [←ha,←hb]
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [scalar_symm t j i]
  ring

private theorem central_pair (hp : 5≤p) (t : ZMod p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0)
    (x y : Vertex p → ℤ) :
    (p:K)^2 * pairing t (castDiv K (central x)) (castDiv K (central y)) =
      centralTerm hp t ψ hψ (central x) (central y) := by
  rw [inverse_formula hp t ψ hψ _ _ (cast_sum _) (cast_sum _),cast_project,project_central]
  have h0 : basePairing (values (K:=K) (0 : Div p))
      (project (castDiv K (central y)))=0 := by simp [basePairing,values]
  rw [h0,mul_zero,zero_add]
  rfl

/-- Every reduction of the explicitly defined central term on central
differences is a symmetric additive pairing. No choice of denominator
or cleared inverse is needed to establish these identities. -/
theorem central_additive (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0)
    (hc : CentralResidue hp t ψ hψ C) :
    (∀ x y, C x y=C y x) ∧ (∀ x y z, C (x+y) z = C x z + C y z) := by
  have h (x y : Vertex p → ℤ) :
      Reduces ((p:K)^2 * pairing t (castDiv K (central x)) (castDiv K (central y))) (C x y) := by
    rw [central_pair hp t ψ hψ]
    exact hc x y
  constructor
  · intro x y
    apply (h x y).unique
    rw [pairing_symmetric hp]
    exact h y x
  · intro x y z
    have he (i : Vertex p) : castDiv K (central (x+y)) i =
        castDiv K (central x) i + castDiv K (central y) i := by
      simp [castDiv,spread_central]
    apply (h (x+y) z).unique
    simp only [pairing,he,add_mul,Finset.sum_add_distrib,mul_add]
    exact (h x z).add (h y z)

end Heisenberg.GraphRows
