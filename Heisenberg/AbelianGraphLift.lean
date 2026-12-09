import Heisenberg.GraphPairings

namespace Heisenberg.AbelianPairing

open GraphPairings

variable {p : ℕ} [Fact p.Prime]

/-- Include the integral plane lattice in the graph on the slice z=0.
Each horizontal difference on this slice is a genuine generator difference. -/
def includePlane (v : Div p) : Lattice.DivZero (Vertex p) :=
  ⟨fun i => if i.2.2=0 then v.val (i.1,i.2.1) else 0, by
    have h : (∑ z, v.val z)=0 := v.property
    rw [Fintype.sum_prod_type] at h
    change (∑ i : Vertex p, if i.2.2=0 then v.val (i.1,i.2.1) else 0)=0
    simpa [Fintype.sum_prod_type] using h⟩

def graphLift (p : ℕ) [Fact p.Prime] (d : ℕ) (v : Div p) : Source p :=
  Lattice.divisorCoords (origin p) (includePlane ((difference p ^ d) v))

theorem graphLift_spread (d : ℕ) (v : Div p) (i : Vertex p) :
    spread (graphLift p d v) i =
      if i.2.2=0 then ((difference p ^ d) v).val (i.1,i.2.1) else 0 := by
  have h : spread (graphLift p d v) = (includePlane ((difference p ^ d) v)).val :=
    congrArg Subtype.val ((Lattice.divisorCoords (origin p)).symm_apply_apply _)
  rw [h]
  rfl

theorem project_graphLift (p : ℕ) [Fact p.Prime] (d : ℕ) (v : Div p) :
    projectIntegral p (graphLift p d v)=(difference p ^ d) v := by
  apply Subtype.ext
  funext i
  change (∑ z, spread (graphLift p d v) (i.1,i.2,z)) = _
  simp [graphLift_spread]

/-- The recursive lift is an integral difference along the first graph edge. -/
theorem graphLift_step (d : ℕ) (v : Div p) (i : Vertex p) :
    spread (graphLift p (d+1) v) i =
      spread (graphLift p d v) (backA i)-spread (graphLift p d v) i := by
  obtain ⟨x,y,z⟩ := i
  rw [graphLift_spread,graphLift_spread,graphLift_spread,pow_succ']
  let w := (difference p ^ d) v
  by_cases h : z=0
  · simp only [backA,h,if_true]
    change w.val ((x,y)-(1,0))-w.val (x,y)=_
    simp [w]
  · simp [backA,h]

end Heisenberg.AbelianPairing
