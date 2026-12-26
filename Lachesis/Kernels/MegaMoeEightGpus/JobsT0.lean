import Kernels.MegaMoeEightGpus.OwnShutDefs

/-! # The lines that use the tasks' words and their barriers -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- `n` bytes from `v` are clear of the tasks and of the task ring's barriers. -/
def clearN (n v : Nat) : Bool := Nat.ble (v % 2 ^ 24) (2 ^ 20) && outside 229376 229440 n v && outside 229728 229760 n v
theorem clearN_ok {n v : Nat} (h : clearN n v = true) : clearB 229376 229440 n v = true ∧ clearB 229728 229760 n v = true := by
  simp only [clearN, clearB, Bool.and_eq_true] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2, h.1.1⟩
def taskUse : List Nat := [268, 271, 273, 275, 1137, 1192, 1199, 1203, 1221, 1223, 1224, 1288, 1293, 1636, 1638, 1639, 1646, 2099, 2101, 2108, 2109, 2114, 2490, 2492, 2499, 2504, 2639, 2696, 2703, 2707, 2791, 3102, 3107, 3109, 3132, 3196, 3203, 3207, 3223, 3229, 3231, 3243, 3436, 3438, 3439, 3446, 3447, 3464]
end Lachesis.MegaMoeEightGpus
