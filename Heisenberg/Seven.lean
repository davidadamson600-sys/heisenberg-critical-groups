import Heisenberg.SevenData
import Heisenberg.Twist

namespace Heisenberg.Seven

private theorem transfer (t : ZMod 7) :
    AddMonoid.exponent (Primary 7 t) = AddMonoid.exponent (Primary 7 (1-t)) :=
  AddMonoid.exponent_eq_of_addEquiv (primaryTwistEquiv 7 t)

theorem exponent_0 : AddMonoid.exponent (Primary 7 (0 : ZMod 7)) = 343 := by
  exact exponent_from_green (by decide) _ f0 3 866672513262 (by decide) (by decide) cert0 i0 j0 unit0

theorem exponent_2 : AddMonoid.exponent (Primary 7 (2 : ZMod 7)) = 343 := by
  exact exponent_from_green (by decide) _ f2 3 273355049694 (by decide) (by decide) cert2 i2 j2 unit2

theorem exponent_3 : AddMonoid.exponent (Primary 7 (3 : ZMod 7)) = 343 := by
  exact exponent_from_green (by decide) _ f3 3 17306477610 (by decide) (by decide) cert3 i3 j3 unit3

theorem exponent_4 : AddMonoid.exponent (Primary 7 (4 : ZMod 7)) = 343 := by
  exact exponent_from_green (by decide) _ f4 3 35345930178 (by decide) (by decide) cert4 i4 j4 unit4

theorem all_exponents (t : ZMod 7) : AddMonoid.exponent (Primary 7 t) = 7^3 := by
  have h : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 :=
    (by decide : ∀ x : ZMod 7, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6) t
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exponent_0
  · exact (transfer 1).trans exponent_0
  · exact exponent_2
  · exact exponent_3
  · exact exponent_4
  · exact (transfer 5).trans exponent_3
  · exact (transfer 6).trans exponent_2

end Heisenberg.Seven
