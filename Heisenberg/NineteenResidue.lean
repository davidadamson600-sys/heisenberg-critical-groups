import Heisenberg.NineteenData

namespace Heisenberg.Nineteen

/-- The two isotropic coordinates at 19. -/
def leftCoord (v : Vertex 19) : ZMod 19 := v.1 + 7*v.2.1
def rightCoord (v : Vertex 19) : ZMod 19 := v.1 + 11*v.2.1

def profile (v : Vertex 19) : ZMod 19 :=
  8*((leftCoord v)^6 + (rightCoord v)^6) + 11*leftCoord v*rightCoord v

private def Residue (x y z : ZMod 19) : Prop :=
  ((f (x,y,z) : ℤ) : ZMod 19) = profile (x,y,z)

private instance (x y z : ZMod 19) : Decidable (Residue x y z) := inferInstanceAs (Decidable (_=_))

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem residue_0 : ∀ y z : ZMod 19, Residue 0 y z := by decide

private theorem residue_1 : ∀ y z : ZMod 19, Residue 1 y z := by decide

private theorem residue_2 : ∀ y z : ZMod 19, Residue 2 y z := by decide

private theorem residue_3 : ∀ y z : ZMod 19, Residue 3 y z := by decide

private theorem residue_4 : ∀ y z : ZMod 19, Residue 4 y z := by decide

private theorem residue_5 : ∀ y z : ZMod 19, Residue 5 y z := by decide

private theorem residue_6 : ∀ y z : ZMod 19, Residue 6 y z := by decide

private theorem residue_7 : ∀ y z : ZMod 19, Residue 7 y z := by decide

private theorem residue_8 : ∀ y z : ZMod 19, Residue 8 y z := by decide

private theorem residue_9 : ∀ y z : ZMod 19, Residue 9 y z := by decide

private theorem residue_10 : ∀ y z : ZMod 19, Residue 10 y z := by decide

private theorem residue_11 : ∀ y z : ZMod 19, Residue 11 y z := by decide

private theorem residue_12 : ∀ y z : ZMod 19, Residue 12 y z := by decide

private theorem residue_13 : ∀ y z : ZMod 19, Residue 13 y z := by decide

private theorem residue_14 : ∀ y z : ZMod 19, Residue 14 y z := by decide

private theorem residue_15 : ∀ y z : ZMod 19, Residue 15 y z := by decide

private theorem residue_16 : ∀ y z : ZMod 19, Residue 16 y z := by decide

private theorem residue_17 : ∀ y z : ZMod 19, Residue 17 y z := by decide

private theorem residue_18 : ∀ y z : ZMod 19, Residue 18 y z := by decide

/-- The evaluated residue holds on all central fibers of the integer Green certificate. -/
theorem green_residue (v : Vertex 19) : ((f v : ℤ) : ZMod 19) = profile v := by
  obtain ⟨x,y,z⟩ := v
  change Residue x y z
  fin_cases x
  · exact residue_0 y z
  · exact residue_1 y z
  · exact residue_2 y z
  · exact residue_3 y z
  · exact residue_4 y z
  · exact residue_5 y z
  · exact residue_6 y z
  · exact residue_7 y z
  · exact residue_8 y z
  · exact residue_9 y z
  · exact residue_10 y z
  · exact residue_11 y z
  · exact residue_12 y z
  · exact residue_13 y z
  · exact residue_14 y z
  · exact residue_15 y z
  · exact residue_16 y z
  · exact residue_17 y z
  · exact residue_18 y z

end Heisenberg.Nineteen
