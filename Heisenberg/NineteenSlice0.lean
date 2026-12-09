import Heisenberg.NineteenData

namespace Heisenberg.Nineteen

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem slice_0 : ∀ y z : ZMod 19, Check 0 y z := by decide

theorem slice_1 : ∀ y z : ZMod 19, Check 1 y z := by decide

theorem slice_2 : ∀ y z : ZMod 19, Check 2 y z := by decide

theorem slice_3 : ∀ y z : ZMod 19, Check 3 y z := by decide

theorem slice_4 : ∀ y z : ZMod 19, Check 4 y z := by decide

end Heisenberg.Nineteen
