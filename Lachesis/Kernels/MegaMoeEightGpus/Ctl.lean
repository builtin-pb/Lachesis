import Kernels.MegaMoeEightGpus.Tap

/-!
# The control words of shared memory

Bytes 229376 to 229764 of the shared array hold the task slots, the barriers and the address of Tensor Memory. Only the lines `ctl` reach them. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec

set_option maxRecDepth 100000

/-- Lines that only read data. -/
def datum : Instr Nat → Bool | .ld .. | .spin .. => true | _ => false

/-- Whether an access of `n` bytes at the value lies outside places `lo` to `hi` of its block. -/
def outside (lo hi n v : Nat) : Bool := Nat.ble 1024 (v % 2 ^ 24) && (Nat.ble (v % 2 ^ 24 + n) (1024 + lo) || Nat.ble (1024 + hi) (v % 2 ^ 24))
def awayFrom (lo hi : Nat) (p : Nat) (x : Tp) : Bool := match rd (bankAt p) x.src with
  | some t => tryAt p t fun _ _ _ _ v => outside lo hi x.n v
  | none => false

def ctl : List Nat := [135, 201, 203, 205, 207, 209, 211, 213, 215, 217, 219, 221, 223, 226, 229, 231, 233, 236, 238, 240, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 268, 271, 273, 275, 681, 753, 1137, 1192, 1199, 1203, 1221, 1233, 1243, 1253, 1263, 1273, 1283, 1293, 1395, 1418, 1442, 1459, 1486, 1503, 1520, 1548, 1567, 1585, 1609, 1622, 1636, 1646, 1711, 1738, 1756, 1770, 1798, 1817, 1831, 1859, 1878, 1892, 1920, 1939, 1984, 2099, 2114, 2138, 2181, 2280, 2389, 2402, 2414, 2416, 2432, 2444, 2446, 2462, 2474, 2476, 2490, 2504, 2519, 2531, 2533, 2546, 2558, 2560, 2573, 2585, 2587, 2600, 2612, 2614, 2639, 2696, 2703, 2707, 2791, 3102, 3107, 3109, 3132, 3196, 3203, 3207, 3223, 3229, 3231, 3243, 3436, 3458, 3464, 4911, 5685, 5893, 6048, 6060, 6495, 6500]

def awayOk (p : Nat) : Bool := datum (line p).2 || (taps (line p).2).isEmpty || Nat.beq (roleAt p) 0 || Nat.blt p 24 || Nat.beq p 312 || Nat.beq p 460 || ctl.any (Nat.beq p) || (taps (line p).2).all (awayFrom 229376 229764 p)

theorem away0 : ((List.range 1627).all fun j => Nat.ble len (0 + j) || awayOk (0 + j)) = true := by decide +kernel
theorem away1 : ((List.range 1627).all fun j => Nat.ble len (1627 + j) || awayOk (1627 + j)) = true := by decide +kernel
theorem away2 : ((List.range 1627).all fun j => Nat.ble len (3254 + j) || awayOk (3254 + j)) = true := by decide +kernel
theorem away3 : ((List.range 1627).all fun j => Nat.ble len (4881 + j) || awayOk (4881 + j)) = true := by decide +kernel
theorem away_ok {p : Nat} (hp : p < len) : awayOk p = true := by
  have hp : p < 6505 := hp
  have key : ∀ {q}, p / 1627 = q → ((List.range 1627).all fun j => Nat.ble len (1627 * q + j) || awayOk (1627 * q + j)) = true → awayOk p = true := fun {q} hq h => by
    have := List.all_eq_true.1 h (p % 1627) (List.mem_range.2 (Nat.mod_lt _ (by decide)))
    rw [show 1627 * q + p % 1627 = p by omega, Bool.or_eq_true, ble_dec, decide_eq_true_eq] at this
    exact this.resolve_left (by unfold len; omega)
  obtain h | h | h | h : p / 1627 = 0 ∨ p / 1627 = 1 ∨ p / 1627 = 2 ∨ p / 1627 = 3 := by omega
  exacts [key h away0, key h away1, key h away2, key h away3]
end Lachesis.MegaMoeEightGpus
