import Heisenberg.FiveLayersDiagonal
import Heisenberg.FiveLayersVerified
import Heisenberg.Arithmetic

namespace Heisenberg.Five.Layers

/-- Compose a verified Green certificate and a modular triangular decomposition
to obtain the cyclic factors of the integer primary group. -/
private noncomputable def classify (t : ZMod 5) (f : Vertex 5 → ℤ) (d r : ℕ)
    (hgreen : ∀ v, lapValue t f v = (if v=origin 5 then (125*d:ℕ) else 0) - (d:ℤ))
    (hr : d*r = 1+(d*r/125)*125)
    (c : Cert) (hsize : c.units+c.fives+c.quarters+2=124)
    (hrp : Perm c.row c.rowInv) (hcp : Perm c.col c.colInv)
    (hunit : ∀ i : I, entry c.lower i i % 5 ≠ 0) (hloc : ∀ i j, Local t c i j) :
    Primary 5 t ≃+ Heisenberg.Layers 5 c.fives c.quarters 2 := by
  have hd : ∀ x : CriticalGroup 5 t, (125*d) • x = 0 :=
    (coker_annihilator_iff (reducedLaplacian 5 t) _).mpr
      ⟨greenMatrix f,green_identity (by decide : 5 ≤ 5) t f d 125 hgreen⟩
  let e := primaryModEquiv t d r hd hr
  let s := smithEquiv t c hrp hcp hunit hloc
  exact (e.trans s.symm.toAddEquiv).trans (diagonalEquiv c hsize)

noncomputable def classification0 :
    Primary 5 (0 : ZMod 5) ≃+ Heisenberg.Layers 5 19 7 2 :=
  classify 0 f0 11946 81 Heisenberg.Five.cert0 (by decide)
    cert0 (by decide) rowPerm0 colPerm0 diagUnit0 verified0

noncomputable def classification2 :
    Primary 5 (2 : ZMod 5) ≃+ Heisenberg.Layers 5 13 15 2 :=
  classify 2 f2 283074 49 Heisenberg.Five.cert2 (by decide)
    cert2 (by decide) rowPerm2 colPerm2 diagUnit2 verified2

noncomputable def classification3 :
    Primary 5 (3 : ZMod 5) ≃+ Heisenberg.Layers 5 19 7 2 :=
  classify 3 f3 358314 84 Heisenberg.Five.cert3 (by decide)
    cert3 (by decide) rowPerm3 colPerm3 diagUnit3 verified3

end Heisenberg.Five.Layers

namespace Heisenberg.Five

/-- The full classification at p = 5. The twists 2 and 4 have profile
(13,15,2), and the other three have profile (19,7,2). -/
theorem classification (t : ZMod 5) :
    Nonempty (Primary 5 t ≃+ Heisenberg.Layers 5 (m₁ t) (m₂ t) (m₃ 5)) := by
  have h : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 :=
    (by decide : ∀ x : ZMod 5, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4) t
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨Layers.classification0⟩
  · exact ⟨(primaryTwistEquiv 5 1).trans Layers.classification0⟩
  · exact ⟨Layers.classification2⟩
  · exact ⟨Layers.classification3⟩
  · exact ⟨(primaryTwistEquiv 5 4).trans Layers.classification2⟩

/-- An additive equivalence for every twist, with the three multiplicities
specified by the same arithmetic functions as in the general conjecture. -/
noncomputable def classificationEquiv (t : ZMod 5) :
    Primary 5 t ≃+ Heisenberg.Layers 5 (m₁ t) (m₂ t) (m₃ 5) :=
  Classical.choice (classification t)

end Heisenberg.Five
