import Kernels.MegaMoe.OwnShutDefs

/-! # The warps' own places for rows, and their barriers: which lines use them -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The lines that use the places for rows: the first warps' copies, and the last copy. -/
def rowUse : List Nat := [438, 700, 716, 537, 804, 823]
def lastUse : List Nat := [5507, 5613, 5632, 5653, 5674, 5695, 5716, 5737, 5758, 5779]
/-- The lines at the barriers of the first warps' places, and of the last copy's. -/
def mbA : List Nat := [135, 438, 457, 533, 551, 700, 716, 727, 800, 819]
def mbB : List Nat := 135 :: (List.range 16).map (199 + 2 * ·) ++ [5507, 5508, 5613, 5614, 5626]

/-- `n` bytes from `v` are clear of the rows' places and of the barriers. -/
def clear3 (n v : Nat) : Bool := Nat.ble 1024 (v % 2 ^ 24) && Nat.ble (v % 2 ^ 24) (2 ^ 20) && (Nat.ble (v % 2 ^ 24 + n) 2048 || Nat.ble 18432 (v % 2 ^ 24) && (Nat.ble (v % 2 ^ 24 + n) 206656 || Nat.ble 206688 (v % 2 ^ 24) && Nat.ble (v % 2 ^ 24 + n) 206800 || Nat.ble 206928 (v % 2 ^ 24)))
def allUse : List Nat := rowUse ++ lastUse ++ mbA ++ mbB
theorem clear3_ok {n v : Nat} (h : clear3 n v = true) : clearB 1024 17408 n v = true ∧ clearB 205632 205664 n v = true ∧ clearB 205776 205904 n v = true := by
  simp only [clear3, clearB, outside, Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq] at h ⊢
  omega
end Lachesis.MegaMoe
