import Kernels.MegaMoe.OwnShut

/-! # The lines that use the tasks' words and their barriers -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- `n` bytes from `v` are clear of the tasks and of the task ring's barriers. -/
def clearN (n v : Nat) : Bool := Nat.ble (v % 2 ^ 24) (2 ^ 20) && outside 205568 205632 n v && outside 205904 205936 n v
theorem clearN_ok {n v : Nat} (h : clearN n v = true) : clearB 205568 205632 n v = true ∧ clearB 205904 205936 n v = true := by
  simp only [clearN, clearB, Bool.and_eq_true] at h ⊢; tauto
def taskUse : List Nat := [231, 234, 236, 238, 1270, 1377, 1379, 1380, 1383, 1388, 1686, 1688, 1689, 1696, 2066, 2068, 2075, 2076, 2081, 2444, 2446, 2453, 2458, 2684, 2689, 2691, 2705, 2711, 2713, 2725, 2918, 2920, 2921, 2928, 2929, 2946]
end Lachesis.MegaMoe
