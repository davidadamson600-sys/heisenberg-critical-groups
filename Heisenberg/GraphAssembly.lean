import Heisenberg.GraphMiddle
import Heisenberg.UniformTree
import Heisenberg.PrimaryOrder

namespace Heisenberg.GraphAssembly

open GraphPairings GraphRows

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]

/-- Assemble the actual top and middle images and the independently
computed tree valuation into a cyclic decomposition. The residue hypotheses
refer to the explicit graph Fourier term on the original integral lattice. -/
theorem classification_of_middle_data (hp : 5≤p) (t : ZMod p)
    (ψ : AddChar (ZMod p) K) (hψ : ψ≠0) (hcase : ¬(p=5 ∧ Exceptional t))
    (hi : GraphPairings.CentralIntegral hp t ψ hψ) (hm : MixedVanish hp t ψ hψ)
    (C : (Vertex p → ℤ) → (Vertex p → ℤ) → ZMod p) (hc : CentralResidue hp t ψ hψ C)
    (hcard : Nat.card (Set.range C)=p^((depth t-1)^2)) :
    Nonempty (Primary p t ≃+ Layers p (m₁ t) (m₂ t) (m₃ p)) := by
  letI := critical_finite hp t
  have hint (x y : Source p) : ∃ r : ZMod p, AbelianPairing.Reduces (top K t x y) r := by
    obtain ⟨r,hr⟩ := (AbelianPairing.base_top_quotient hp ψ hψ).1
      (projectIntegral p x) (projectIntegral p y)
    exact ⟨r,(top_reduction hp t ψ hψ hi x y r).mpr hr⟩
  obtain ⟨d,B,hd,hAB,hB⟩ := clear_inverse hp t hint
  have htop := top_image hp t ψ hψ hi B hd hB
  have hmiddle := middle_multiplicity hp ψ hψ hcase hi hm C hc hcard hd hAB hB
  have hsize : Nat.card (Primary p t) = p^(m₁ t+2*m₂ t+3*m₃ p) := by
    rw [←spanning_tree_valuation hp t,Kirchhoff.undirected_matrix_tree hp t]
    exact primary_card p (CriticalGroup p t)
  exact IntegralLayers.classify_by_pairings (reducedLaplacian p t) B hd
    (reduced_injective hp t) hAB (inverse_symmetric hp t B _ hAB)
    _ _ _ htop hmiddle hsize

end Heisenberg.GraphAssembly
