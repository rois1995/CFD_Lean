import CFDLean.Verification.C5Challenge

/-! Statement-only challenge for `lake comparator`. No library module imports this file. -/
set_option warningAsError false

namespace CFDLean.Verification.C5Verify

open C5Challenge

theorem first_order_cell_entropy : FirstOrderCellEntropy := sorry

theorem first_order_total_entropy : FirstOrderTotalEntropy := sorry

theorem ssprk2_cell_balance : SSPCellEntropy .ssprk2 := sorry

theorem ssprk3_cell_balance : SSPCellEntropy .ssprk3 := sorry

theorem ssprk_total_balance : SSPTotalEntropy := sorry

end CFDLean.Verification.C5Verify
