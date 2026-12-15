import CFDLean.Verification.C5Challenge
import CFDLean.Exec.FV.Contracts.Entropy.SSP

namespace CFDLean.Verification.C5Verify

open C5Challenge
open CFDLean.Exec.FV.Contracts.Entropy

theorem first_order_cell_entropy : FirstOrderCellEntropy := firstOrder_cell_entropy

theorem first_order_total_entropy : FirstOrderTotalEntropy := firstOrder_total_entropy

theorem ssprk2_cell_balance : SSPCellEntropy .ssprk2 := ssprk2_cell_entropy

theorem ssprk3_cell_balance : SSPCellEntropy .ssprk3 := ssprk3_cell_entropy

theorem ssprk_total_balance : SSPTotalEntropy := ssprk_total_entropy

end CFDLean.Verification.C5Verify
