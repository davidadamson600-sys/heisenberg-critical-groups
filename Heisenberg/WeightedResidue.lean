import Heisenberg.OrbitDescent
import Heisenberg.RelationDivides
import Heisenberg.GridTrace
import Heisenberg.GridInitial
import Heisenberg.MixedWeights

/-!
A field computation supplies the rational pairing, and a separate local
ring computation supplies the leading term of its numerator. Both receive
maps from the same integral order. No splitting-field vector is lifted to
the integral group algebra.
-/

namespace Heisenberg.CentralCharacter

open AbelianValuation AbelianPairing TreeProduct Symbol GraphPairings GraphRows LadderPairing

variable {p : ℕ} [hp' : Fact p.Prime] {K R k : Type*} [Field K] [CharZero K]
  [CommRing R] [IsDomain R] [Field k] [Algebra (ZMod p) k] {t : ZMod p}

structure Comparison (t : ZMod p) (K R k : Type*) [Field K] [CommRing R] [Field k] where
  j : Order p →+* K
  hj : Function.Injective j
  ψ : AddChar (ZMod p) K
  hψ : ψ ≠ 0
  h₁ : ψ 1 = j (root p)
  ι : Order p →+* R
  ρ : R →+* k
  h : R
  hn : h ≠ 0
  hρ : ρ h=0
  hroot : ι (root p)=1+h^2
  hd : ExactPower (root p-1) (δ t) (p-1+depth t)
  u : R
  hδ : ι (δ t) = h^(2*(p-1+depth t))*u
  hu : ρ u ≠ 0

namespace Comparison

variable (D : Comparison t K R k)

theorem read_residue (hp : 5 ≤ p) (x y : Source p) (r : ZMod p)
    (hr : Reduces (centralTerm hp t D.ψ D.hψ x y) r) (w : R)
    (hw : D.ι (rawN t x y) = D.h^(2*(p-1+depth t))*w) :
    algebraMap (ZMod p) k r = -(D.ρ w / D.ρ D.u) := by
  rw [orbit hp t D.hψ D.h₁] at hr
  exact TraceDescent.trace_residue D.j D.hj D.ι D.ρ D.h D.hn D.hρ D.hroot
    (TraceDescent.residue_compatibility D.ι D.ρ D.h D.hρ D.hroot)
    (rawN t x y) (δ t) _ D.hd w D.u hw D.hδ D.hu r hr

theorem above (hp : 5 ≤ p) (x y : Source p) (r : ZMod p)
    (hr : Reduces (centralTerm hp t D.ψ D.hψ x y) r) {n : ℕ} (hn : 2*(p-1+depth t) < n)
    (w : R) (hw : D.ι (rawN t x y) = D.h^n*w) : r=0 := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hn.le
  have ha' : a≠0 := by omega
  rw [ha,pow_add,mul_assoc] at hw
  have e := D.read_residue hp x y r hr _ hw
  apply (algebraMap (ZMod p) k).injective
  simpa only [map_mul,map_pow,D.hρ,zero_pow ha',zero_mul,zero_div,neg_zero,map_zero] using e

theorem annihilation (hp : 5 ≤ p) (C : (Vertex p → ℤ) → (Vertex p → ℤ) → ZMod p)
    (hc : CentralResidue hp t D.ψ D.hψ C) (x : Vertex p → ℤ) (r : BlockOp p (Order p))
    (_ : CentralRank.W (χ p) 0 r)
    (hx : full (χ p) false x = r * CentralRank.relation (χ p) t 0) (y : Vertex p → ℤ) :
    C x y=0 := by
  obtain ⟨a,ha⟩ : δ t ∣ numerator t (r * CentralRank.relation (χ p) t 0) (full (χ p) true y) :=
    relation_dvd t r _
  apply D.above hp _ _ _ (hc x y) (n:=4+2*(p-1+depth t)) (by omega)
    (-D.ι (χ p (-1))*(D.u*D.ι a))
  rw [central_numerator,hx,ha,map_mul,diff_factor D.ι D.h D.hroot,map_mul,D.hδ,pow_add]
  ring

/-- The two central differences contribute a factor of h^4 with leading
coefficient −1. This sign cancels the residue of the field trace. -/
theorem central_weight (x y : Vertex p → ℤ) {n : ℕ} (w : R)
    (hw : D.ι (numerator t (full (χ p) false x) (full (χ p) true y)) = D.h^n*w) :
    D.ι (rawN t (central x) (central y)) =
      D.h^(4+n)*(-D.ι (χ p (-1))*w) := by
  rw [central_numerator,map_mul,diff_factor D.ι D.h D.hroot,hw,pow_add]
  ring

theorem central_leading (hp : 5 ≤ p) (x y : Vertex p → ℤ) (r : ZMod p)
    (hr : Reduces (centralTerm hp t D.ψ D.hψ (central x) (central y)) r)
    {n : ℕ} (hn : 4+n = 2*(p-1+depth t)) (w : R)
    (hw : D.ι (numerator t (full (χ p) false x) (full (χ p) true y)) = D.h^n*w) :
    algebraMap (ZMod p) k r = D.ρ w / D.ρ D.u := by
  have h := D.central_weight x y w hw
  rw [hn] at h
  have hs : D.ρ (D.ι (χ p (-1))) = 1 := by
    rw [TraceDescent.residue_compatibility D.ι D.ρ D.h D.hρ D.hroot,χ_apply,
      map_pow,residue_root,one_pow,map_one]
  rw [D.read_residue hp _ _ _ hr _ h,map_mul,map_neg,hs,neg_one_mul,neg_div,neg_neg]

end Comparison
end Heisenberg.CentralCharacter
