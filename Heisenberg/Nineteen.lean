import Heisenberg.NineteenSlice0
import Heisenberg.NineteenSlice1
import Heisenberg.NineteenSlice2
import Heisenberg.NineteenSlice3
import Heisenberg.Twist
import Heisenberg.Arithmetic

namespace Heisenberg.Nineteen

theorem green_equation (v : Vertex 19) : lapValue 4 f v =
    (if v=origin 19 then (19^3*denominator : ℕ) else 0) - (denominator : ℤ) := by
  rw [lapValue_sixTerm]
  obtain ⟨x,y,z⟩ := v
  change Check x y z
  fin_cases x
  · exact slice_0 y z
  · exact slice_1 y z
  · exact slice_2 y z
  · exact slice_3 y z
  · exact slice_4 y z
  · exact slice_5 y z
  · exact slice_6 y z
  · exact slice_7 y z
  · exact slice_8 y z
  · exact slice_9 y z
  · exact slice_10 y z
  · exact slice_11 y z
  · exact slice_12 y z
  · exact slice_13 y z
  · exact slice_14 y z
  · exact slice_15 y z
  · exact slice_16 y z
  · exact slice_17 y z
  · exact slice_18 y z

private def i : NonRoot 19 := ⟨(0,1,0), by decide⟩
private def j : NonRoot 19 := ⟨(0,1,0), by decide⟩
theorem exponent_four : AddMonoid.exponent (Primary 19 (4 : ZMod 19)) = 19^3 := by
  exact exponent_from_green (by decide) _ f 3 denominator (by decide) (by decide)
    green_equation i j (by decide)

theorem exceptional_exponent (t : ZMod 19) (h : Exceptional t) :
    AddMonoid.exponent (Primary 19 t) = 19^3 := by
  rcases (exceptional_19 t).mp h with rfl|rfl
  · exact exponent_four
  · exact (AddMonoid.exponent_eq_of_addEquiv (primaryTwistEquiv 19 16)).trans exponent_four

end Heisenberg.Nineteen
