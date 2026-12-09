import Heisenberg.AbelianWeights
import Heisenberg.GraphMiddle
import Heisenberg.CentralCharacter

namespace Heisenberg.GraphRows

open AbelianPairing CentralCharacter GraphPairings GraphPresentation

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]

/-- The second factor in a mixed pair has at least weight two on the
integral graph lattice. The first moments are consequences of the quotient
description of the actual inverse radical. -/
theorem weak_weight_two (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0)
    (y : Source p) (hy : integral p (projectIntegral p y) ∈ Weak p)
    {O : Type*} [CommRing O] (φ : AddChar (ZMod p) O) (s : Bool) :
    CentralRank.W φ 2 (represented φ s y) := by
  have ht := (weak_iff hp ψ hψ _).mpr hy
  obtain ⟨_,N,hN,hxy,_⟩ := base_top_quotient hp ψ hψ
  obtain ⟨hx,hy'⟩ := hxy _ ((hN _).mpr ht)
  exact represented_two φ y s hx hy'

/-- The weight bound on the central contribution implies exactly the
mixed vanishing needed by the integral second-layer argument. -/
theorem mixed_of_weights (hp : 5≤p) (t : ZMod p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0)
    (h : ∀ (x y : Source p) (i j : ℕ),
      CentralRank.W (χ p) i (represented (χ p) false x) →
      CentralRank.W (χ p) j (represented (χ p) true y) →
      2*depth t < i+j → Reduces (centralTerm hp t ψ hψ x y) (0:ZMod p)) :
    MixedVanish hp t ψ hψ := by
  intro v y hy
  refine h _ _ _ _ (graphLift_weight (χ p) v (liftDegree t-1) false)
    (weak_weight_two hp ψ hψ y hy (χ p) true) ?_
  have hl : 2*depth t - 1 ≤ liftDegree t := le_max_right _ _
  omega

end Heisenberg.GraphRows
