import Heisenberg.NineteenTransferData

namespace Heisenberg.NineteenTransfer

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

theorem sliceCheck12 : sliceCheck samples 12 = true := by decide
theorem sliceCheck13 : sliceCheck samples 13 = true := by decide
theorem sliceCheck14 : sliceCheck samples 14 = true := by decide
theorem sliceCheck15 : sliceCheck samples 15 = true := by decide

end Heisenberg.NineteenTransfer
