import Heisenberg.NineteenTransferData

namespace Heisenberg.NineteenTransfer

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

theorem sliceCheck8 : sliceCheck samples 8 = true := by decide
theorem sliceCheck9 : sliceCheck samples 9 = true := by decide
theorem sliceCheck10 : sliceCheck samples 10 = true := by decide
theorem sliceCheck11 : sliceCheck samples 11 = true := by decide

end Heisenberg.NineteenTransfer
