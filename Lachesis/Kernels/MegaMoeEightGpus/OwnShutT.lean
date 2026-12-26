import Kernels.MegaMoeEightGpus.OwnShutDefs

/-! # Which lines use the warps' own places for rows, their barriers, and the last part's -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The lines that use the places for rows: the copy in and the copy out; and the last part's copies and loads. -/
def rowUse : List Nat := [680, 757]
def lastUse : List Nat := 5892 :: 6047 :: (List.range 14).map (6066 + 21 * ·)
/-- The lines at the barriers of the first warps' places, and of the last part's; line 135 is tried for all lanes, though only four come to it. -/
def mbA : List Nat := [135, 680, 681, 753]
def mbB : List Nat := 135 :: (List.range 16).map (236 + 2 * ·) ++ [5892, 5893, 6047, 6048, 6060]

/-- `n` bytes from `v` are clear of the rows' places, from the experts' counters on, and of the barriers. -/
def clear3 (n v : Nat) : Bool := Nat.ble 1024 (v % 2 ^ 24) && Nat.ble (v % 2 ^ 24) (2 ^ 20) && (Nat.ble (v % 2 ^ 24 + n) 2560 || Nat.ble 31744 (v % 2 ^ 24) && (Nat.ble (v % 2 ^ 24 + n) 230464 || Nat.ble 230496 (v % 2 ^ 24) && Nat.ble (v % 2 ^ 24 + n) 230624 || Nat.ble 230752 (v % 2 ^ 24)))
def allUse : List Nat := rowUse ++ lastUse ++ mbA ++ mbB
theorem clear3_ok {n v : Nat} (h : clear3 n v = true) : clearB 1536 30720 n v = true ∧ clearB 229440 229472 n v = true ∧ clearB 229600 229728 n v = true := by
  simp only [clear3, clearB, outside, Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq] at h ⊢
  omega

end Lachesis.MegaMoeEightGpus
