import Heisenberg.NineteenData

namespace Heisenberg.Nineteen

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem slice_10 : ∀ y z : ZMod 19, Check 10 y z := by decide

theorem slice_11 : ∀ y z : ZMod 19, Check 11 y z := by decide

theorem slice_12 : ∀ y z : ZMod 19, Check 12 y z := by decide

theorem slice_13 : ∀ y z : ZMod 19, Check 13 y z := by decide

theorem slice_14 : ∀ y z : ZMod 19, Check 14 y z := by decide

end Heisenberg.Nineteen
