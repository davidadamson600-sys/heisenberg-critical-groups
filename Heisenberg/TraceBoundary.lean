import Heisenberg.WeightedResidue
import Heisenberg.ConcreteBoundary
import Heisenberg.GraphAssembly
import Heisenberg.CentralAdditive

/-!
The restriction to central differences is read on the two complementary
filtered degrees. All lower-order terms die above this boundary. For the
mixed pairing, the chosen lift and the moment conditions force the same
strict inequality even before taking central differences.
-/

namespace Heisenberg.CentralCharacter.Comparison

open AbelianValuation AbelianPairing TreeProduct Symbol GraphPairings GraphRows LadderPairing
open CentralRank

variable {p : ℕ} [hp' : Fact p.Prime] {K R k : Type*} [Field K] [CharZero K]
  [CommRing R] [IsDomain R] [Field k] [Algebra (ZMod p) k] {t : ZMod p}
  (D : Comparison t K R k)

theorem nontrivial_root : 1+D.h^2≠1 := by
  intro he
  exact pow_ne_zero 2 D.hn (add_left_cancel (he.trans (add_zero _).symm))

theorem integrality (hp : 5≤p) (hp7 : 7≤p) :
    GraphPairings.CentralIntegral hp t D.ψ D.hψ := by
  intro x y
  exact CentralIntegral.integral hp t D.j D.hj D.ψ D.hψ D.h₁ D.hd
    (CentralIntegral.depth_bound hp7 t) _ _ (spread_sum x) (spread_sum y)

theorem boundary (hp : 5≤p) (ω κ : k) (hω : ω^2+ω+1=0) (hnorm : κ*(ω^2-ω)=1)
    (hi : GraphPairings.CentralIntegral hp t D.ψ D.hψ)
    (C : (Vertex p → ℤ) → (Vertex p → ℤ) → ZMod p)
    (hc : CentralResidue hp t D.ψ D.hψ C) :
    MixedVanish hp t D.ψ D.hψ ∧ Nonempty (TraceData p t C R k D.ι D.h D.ρ) := by
  have hχ : D.ι (χ p 1) = 1+D.h^2 := by rw [χ_one,D.hroot]
  have rules := GridSymbols.rules D.ι D.h D.ρ (χ p) D.hρ hχ D.nontrivial_root
  obtain ⟨c,hc',E,T,hE,hT,hw⟩ := GridSymbols.trace_numerator hp t ω κ hω hnorm
    D.ι D.h D.ρ (χ p) D.hρ hχ D.nontrivial_root rules
  have estimates {i j : ℕ} {u v : BlockOp p (Order p)}
      (hu : W (χ p) i u) (hv : W (χ p) j v) :
      ∃ w : R, D.ι (numerator t u v) = D.h^(i+j+2*(p-1))*w ∧
        D.ρ w = c*Matrix.trace (LinearMap.toMatrix' (GridSymbols.initial D.ι D.h D.ρ j v *
          GridSymbols.initial D.ι D.h D.ρ i u * E)) := by
    simpa only [numerator,χ_one] using hw hu hv
  have hd : 2 ≤ depth t := by unfold depth; split_ifs <;> decide
  constructor
  · apply mixed_of_weights hp t D.ψ D.hψ
    intro x y i j hx hy hgt
    obtain ⟨w,hval,_⟩ := estimates hx hy
    obtain ⟨r,hr⟩ := hi x y
    have hz := D.above hp x y r hr (n:=i+j+2*(p-1)) (by omega) w hval
    exact hz ▸ hr
  · refine ⟨⟨E,T,c/D.ρ D.u,hE,hT,div_ne_zero hc' D.hu,?_,?_⟩⟩
    · intro i j x y hx hy hgt
      obtain ⟨w,hval,_⟩ := estimates hx hy
      exact D.above hp _ _ _ (hc x y) (n:=4+(i+j+2*(p-1))) (by omega) _
        (D.central_weight x y w hval)
    · intro i j x y hx hy he
      obtain ⟨w,hval,hw⟩ := estimates hx hy
      rw [D.central_leading hp _ _ _ (hc x y) (n:=i+j+2*(p-1)) (by omega) w hval,hw]
      ring

theorem classification_of_rows (hp : 5≤p) (hp7 : 7≤p) (ω κ : k) (hω : ω^2+ω+1=0)
    (hnorm : κ*(ω^2-ω)=1)
    (realize : ∀ C : (Vertex p → ℤ) → (Vertex p → ℤ) → ZMod p,
      (∀ x y, C x y=C y x) → (∀ x y z, C (x+y) z=C x z+C y z) →
      (∀ x r, W (χ p) 0 r → full (χ p) false x = r * relation (χ p) t 0 → ∀ y, C x y=0) →
      HasRows t C) (D : Comparison t K R k) :
    Nonempty (Primary p t ≃+ Layers p (m₁ t) (m₂ t) (m₃ p)) := by
  have hi := D.integrality hp hp7
  choose C hc using fun a b => hi (central a) (central b)
  obtain ⟨hm,⟨data⟩⟩ := D.boundary hp ω κ hω hnorm hi C hc
  obtain ⟨hs,ha⟩ := central_additive hp D.ψ D.hψ (C:=C) hc
  have rows := realize C hs ha (D.annihilation hp C hc)
  have hcard := central_card hp ω κ hω hnorm D.hρ D.hroot D.nontrivial_root data rows
  exact GraphAssembly.classification_of_middle_data hp t D.ψ D.hψ (by omega) hi hm C hc hcard

end Heisenberg.CentralCharacter.Comparison
