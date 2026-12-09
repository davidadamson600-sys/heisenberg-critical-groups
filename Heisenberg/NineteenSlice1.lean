import Heisenberg.NineteenData

namespace Heisenberg.Nineteen

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem slice_5 : ∀ y z : ZMod 19, Check 5 y z := by decide

theorem slice_6 : ∀ y z : ZMod 19, Check 6 y z := by decide

theorem slice_7 : ∀ y z : ZMod 19, Check 7 y z := by decide

theorem slice_8 : ∀ y z : ZMod 19, Check 8 y z := by decide

theorem slice_9 : ∀ y z : ZMod 19, Check 9 y z := by decide

end Heisenberg.Nineteen
