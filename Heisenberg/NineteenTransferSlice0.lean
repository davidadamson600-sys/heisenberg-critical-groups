import Heisenberg.NineteenTransferData

namespace Heisenberg.NineteenTransfer

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

theorem sliceCheck0 : sliceCheck samples 0 = true := by decide
theorem sliceCheck1 : sliceCheck samples 1 = true := by decide
theorem sliceCheck2 : sliceCheck samples 2 = true := by decide
theorem sliceCheck3 : sliceCheck samples 3 = true := by decide

end Heisenberg.NineteenTransfer
