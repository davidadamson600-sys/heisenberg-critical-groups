import Heisenberg.NineteenTransferData

namespace Heisenberg.NineteenTransfer

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

theorem sliceCheck4 : sliceCheck samples 4 = true := by decide
theorem sliceCheck5 : sliceCheck samples 5 = true := by decide
theorem sliceCheck6 : sliceCheck samples 6 = true := by decide
theorem sliceCheck7 : sliceCheck samples 7 = true := by decide

end Heisenberg.NineteenTransfer
