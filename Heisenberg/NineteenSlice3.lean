import Heisenberg.NineteenData

namespace Heisenberg.Nineteen

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem slice_15 : ∀ y z : ZMod 19, Check 15 y z := by decide

theorem slice_16 : ∀ y z : ZMod 19, Check 16 y z := by decide

theorem slice_17 : ∀ y z : ZMod 19, Check 17 y z := by decide

theorem slice_18 : ∀ y z : ZMod 19, Check 18 y z := by decide

end Heisenberg.Nineteen
