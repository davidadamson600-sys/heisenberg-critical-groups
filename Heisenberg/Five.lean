import Heisenberg.FiveData
import Heisenberg.Twist

namespace Heisenberg.Five

private theorem transfer (t : ZMod 5) :
    AddMonoid.exponent (Primary 5 t) = AddMonoid.exponent (Primary 5 (1-t)) :=
  AddMonoid.exponent_eq_of_addEquiv (primaryTwistEquiv 5 t)

theorem exponent_0 : AddMonoid.exponent (Primary 5 (0 : ZMod 5)) = 125 := by
  exact exponent_from_green (by decide) _ f0 3 11946 (by decide) (by decide) cert0 i0 j0 unit0

theorem exponent_2 : AddMonoid.exponent (Primary 5 (2 : ZMod 5)) = 125 := by
  exact exponent_from_green (by decide) _ f2 3 283074 (by decide) (by decide) cert2 i2 j2 unit2

theorem exponent_3 : AddMonoid.exponent (Primary 5 (3 : ZMod 5)) = 125 := by
  exact exponent_from_green (by decide) _ f3 3 358314 (by decide) (by decide) cert3 i3 j3 unit3

theorem all_exponents (t : ZMod 5) : AddMonoid.exponent (Primary 5 t) = 5^3 := by
  have h : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 := (by decide : ∀ x : ZMod 5, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4) t
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact exponent_0
  · exact (transfer 1).trans exponent_0
  · exact exponent_2
  · exact exponent_3
  · exact (transfer 4).trans exponent_2

end Heisenberg.Five
