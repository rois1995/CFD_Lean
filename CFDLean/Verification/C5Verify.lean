import CFDLean.Verification.C5Challenge
import CFDLean.Exec.FV.Contracts.Entropy.FirstOrder

namespace CFDLean.Verification.C5Verify

open C5Challenge
open CFDLean.Exec.FV.Contracts.Entropy

theorem first_order_cell_entropy : FirstOrderCellEntropy := firstOrder_cell_entropy

theorem first_order_total_entropy : FirstOrderTotalEntropy := firstOrder_total_entropy

end CFDLean.Verification.C5Verify
