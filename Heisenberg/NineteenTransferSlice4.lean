import Heisenberg.NineteenTransferData

namespace Heisenberg.NineteenTransfer

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

theorem sliceCheck16 : sliceCheck samples 16 = true := by decide
theorem sliceCheck17 : sliceCheck samples 17 = true := by decide
theorem sliceCheck18 : sliceCheck samples 18 = true := by decide

end Heisenberg.NineteenTransfer
