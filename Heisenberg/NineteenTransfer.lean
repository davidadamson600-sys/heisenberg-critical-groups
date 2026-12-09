import Heisenberg.NineteenTransferBridge
import Heisenberg.ResidueDiagonal
import Heisenberg.Twist
import Heisenberg.Arithmetic

namespace Heisenberg.NineteenTransfer

open ResidueTransfer

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

set_option exponentiation.threshold 1024

/-- The 38 cyclic primary lengths of the periodicity obstruction add to 431.
Pinning the potential removes the one-dimensional constant summand. -/
theorem first_card_four : Nat.card (Killed 19 (Primary 19 (4 : ZMod 19))) = 19^430 := by
  have h := transfer_card 4 r θ shift sampleF initial closing initial_bijective
    start_rows closing_rows propagated
  rw [closing_factorization, mul_diagonal_card r θ shift nilpotent ord ord_le lowerMatrix
    lower_injective, ord_sum] at h
  apply Nat.mul_right_cancel (by decide : 0 < 19)
  exact h.trans (pow_succ 19 430)

/-- The two exceptional twists at 19 have actual 19-rank 430. -/
theorem exceptional_first_card (t : ZMod 19) (h : Exceptional t) :
    Nat.card (Killed 19 (Primary 19 t)) = 19^430 := by
  rcases (exceptional_19 t).mp h with rfl|rfl
  · exact first_card_four
  · exact (Nat.card_congr (killedCongr 19 (primaryTwistEquiv 19 16))).trans first_card_four

end Heisenberg.NineteenTransfer
