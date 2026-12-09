import Heisenberg.AbelianIntegral
import Heisenberg.GraphPresentation

namespace Heisenberg.AbelianPairing

open GreenLayer InversePairing

variable {p : ℕ} [Fact p.Prime]

private theorem sum_lap_plane (q : Plane p → ZMod p) :
    (∑ z, GraphPresentation.lap (ZMod p) p q z)=0 := by
  have add (a b : ZMod p) :
      (∑ z : Plane p, q (z.1+a,z.2+b))=∑ z, q z :=
    Equiv.sum_comp (Equiv.addRight ((a,b):Plane p)) q
  have sub (a b : ZMod p) :
      (∑ z : Plane p, q (z.1-a,z.2-b))=∑ z, q z := by
    simpa [sub_eq_add_neg] using add (-a) (-b)
  have A := add 1 0
  have B := add 0 1
  have C := sub 1 0
  have D := sub 0 1
  simp only [add_zero,sub_zero] at A B C D
  simp only [GraphPresentation.lap,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,←Finset.mul_sum,A,B,C,D,add 1 1,sub 1 1]
  ring

private theorem eq_of_pinned {a b : Plane p → ZMod p}
    (ha : ∑ z, a z=0) (hb : ∑ z, b z=0)
    (h : ∀ i : Pinned p, a i.val=b i.val) : a=b := by
  funext z
  by_cases hz : z=0
  · subst z
    rw [←(Equiv.optionSubtypeNe (0:Plane p)).sum_comp, Fintype.sum_option] at ha hb
    simp only [Equiv.optionSubtypeNe_none,Equiv.optionSubtypeNe_some,h] at ha hb
    exact add_right_cancel (ha.trans hb.symm)
  · exact h ⟨z,hz⟩

/-- The full six-direction relation over the prime field coincides exactly
with the pinned integral relations after adding p times the divisor lattice. -/
theorem plane_relation_iff (w : Div p) :
    (∃ q : Plane p → ZMod p, GraphPresentation.lap (ZMod p) p q =
        (fun z => (w.val z:ZMod p))) ↔
    ∃ u t : Pinned p → ℤ, planeCoord w=(planeMatrix p).mulVecLin u + (p:ℤ) • t := by
  rw [←matrix_range_lift (p:=p)]
  constructor
  · rintro ⟨q,hq⟩
    let r := fun x y => q (x,y)-q 0
    refine ⟨restrictPlane r,?_⟩
    change ((planeMatrix p).map (Int.castRingHom (ZMod p))).mulVec (restrictPlane r) = _
    rw [plane_action r (by simp [r])]
    funext i
    change baseLap r i.val.1 i.val.2 = (w.val i.val:ZMod p)
    rw [←show GraphPresentation.lap (ZMod p) p q i.val = (w.val i.val:ZMod p) from congrFun hq _]
    simp [baseLap,r,GraphPresentation.lap]
    ring
  · rintro ⟨q,hq⟩
    let f (z : Plane p) := if h : z=0 then (0:ZMod p) else q ⟨z,h⟩
    let r (x y : ZMod p) := f (x,y)
    have h0 : r 0 0=0 := by simp [r,f]
    have hq' : restrictPlane r=q := by
      funext i
      exact dif_neg i.property
    change ((planeMatrix p).map (Int.castRingHom (ZMod p))).mulVec q = _ at hq
    rw [←hq',plane_action r h0] at hq
    refine ⟨f,eq_of_pinned (sum_lap_plane f) ?_ (fun i => congrFun hq i)⟩
    have h : (∑ z, w.val z)=0 := w.property
    simpa using congrArg (Int.castRingHom (ZMod p)) h

end Heisenberg.AbelianPairing
