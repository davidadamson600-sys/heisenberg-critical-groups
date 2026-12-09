import Heisenberg.SevenLayersDiagonal
import Heisenberg.SevenLayersVerified
import Heisenberg.Arithmetic

namespace Heisenberg.Seven.Layers

/-- Compose a verified Green certificate and a modular triangular decomposition
to obtain the cyclic factors of the integer primary group. -/
private noncomputable def classify (t : ZMod 7) (f : Vertex 7 → ℤ) (d r : ℕ)
    (hgreen : ∀ v, lapValue t f v = (if v=origin 7 then (343*d:ℕ) else 0) - (d:ℤ))
    (hr : d*r = 1+(d*r/343)*343)
    (c : Cert) (hsize : c.units+c.sevens+c.squares+10=342)
    (hrp : Perm c.row c.rowInv) (hcp : Perm c.col c.colInv)
    (hunit : ∀ i : I, entry c.lower i i % 7 ≠ 0) (hloc : ∀ i j, Local t c i j) :
    Primary 7 t ≃+ Heisenberg.Layers 7 c.sevens c.squares 10 := by
  have hd : ∀ x : CriticalGroup 7 t, (343*d) • x = 0 :=
    (coker_annihilator_iff (reducedLaplacian 7 t) _).mpr
      ⟨greenMatrix f,green_identity (by decide : 5 ≤ 7) t f d 343 hgreen⟩
  let e := primaryModEquiv t d r hd hr
  let s := smithEquiv t c hrp hcp hunit hloc
  exact (e.trans s.symm.toAddEquiv).trans (diagonalEquiv c hsize)

noncomputable def classification0 :
    Primary 7 (0 : ZMod 7) ≃+ Heisenberg.Layers 7 41 3 10 :=
  classify 0 f0 866672513262 250 Heisenberg.Seven.cert0 (by decide)
    cert0 (by decide) rowPerm0 colPerm0 diagUnit0 verified0

noncomputable def classification2 :
    Primary 7 (2 : ZMod 7) ≃+ Heisenberg.Layers 7 41 3 10 :=
  classify 2 f2 273355049694 20 Heisenberg.Seven.cert2 (by decide)
    cert2 (by decide) rowPerm2 colPerm2 diagUnit2 verified2

noncomputable def classification3 :
    Primary 7 (3 : ZMod 7) ≃+ Heisenberg.Layers 7 41 3 10 :=
  classify 3 f3 17306477610 18 Heisenberg.Seven.cert3 (by decide)
    cert3 (by decide) rowPerm3 colPerm3 diagUnit3 verified3

noncomputable def classification4 :
    Primary 7 (4 : ZMod 7) ≃+ Heisenberg.Layers 7 41 3 10 :=
  classify 4 f4 35345930178 251 Heisenberg.Seven.cert4 (by decide)
    cert4 (by decide) rowPerm4 colPerm4 diagUnit4 verified4

end Heisenberg.Seven.Layers

namespace Heisenberg.Seven

/-- All seven twists have the same profile (41,3,10). -/
theorem classification (t : ZMod 7) :
    Nonempty (Primary 7 t ≃+ Heisenberg.Layers 7 (m₁ t) (m₂ t) (m₃ 7)) := by
  have h : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 :=
    (by decide : ∀ x : ZMod 7, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6) t
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨Layers.classification0⟩
  · exact ⟨(primaryTwistEquiv 7 1).trans Layers.classification0⟩
  · exact ⟨Layers.classification2⟩
  · exact ⟨Layers.classification3⟩
  · exact ⟨Layers.classification4⟩
  · exact ⟨(primaryTwistEquiv 7 5).trans Layers.classification3⟩
  · exact ⟨(primaryTwistEquiv 7 6).trans Layers.classification2⟩

noncomputable def classificationEquiv (t : ZMod 7) :
    Primary 7 t ≃+ Heisenberg.Layers 7 (m₁ t) (m₂ t) (m₃ 7) :=
  Classical.choice (classification t)

end Heisenberg.Seven
