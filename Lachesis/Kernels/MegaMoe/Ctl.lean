import Kernels.MegaMoe.Tap

/-!
# The control words of shared memory

Bytes 205568 to 205940 of the shared array hold the task slots, the barriers and the address of Tensor Memory. Only the lines `ctl` reach them. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec

set_option maxRecDepth 100000

/-- Lines that only read data. -/
def datum : Instr Nat → Bool | .ld .. | .spin .. => true | _ => false

/-- Whether an access of `n` bytes at the value lies outside places `lo` to `hi` of its block. -/
def outside (lo hi n v : Nat) : Bool := Nat.ble 1024 (v % 2 ^ 24) && (Nat.ble (v % 2 ^ 24 + n) (1024 + lo) || Nat.ble (1024 + hi) (v % 2 ^ 24))
def awayFrom (lo hi : Nat) (p : Nat) (x : Tp) : Bool := match rd (bankAt p) x.src with
  | some t => tryAt p t fun _ _ _ _ v => outside lo hi x.n v
  | none => false

def ctl : List Nat := [135, 168, 170, 172, 174, 176, 178, 180, 182, 184, 186, 189, 192, 194, 196, 199, 201, 203, 205, 207, 209, 211, 213, 215, 217, 219, 221, 223, 225, 227, 229, 231, 234, 236, 238, 457, 533, 551, 727, 800, 819, 1270, 1377, 1388, 1500, 1523, 1547, 1564, 1589, 1606, 1632, 1649, 1672, 1686, 1696, 1759, 1784, 1798, 1824, 1838, 1864, 1878, 1904, 1951, 2066, 2081, 2096, 2135, 2234, 2343, 2356, 2368, 2370, 2386, 2398, 2400, 2416, 2428, 2430, 2444, 2458, 2473, 2485, 2487, 2500, 2512, 2514, 2527, 2539, 2541, 2554, 2566, 2568, 2684, 2689, 2691, 2705, 2711, 2713, 2725, 2918, 2940, 2946, 2983, 4623, 4950, 5340, 5508, 5614, 5626, 5879, 5889, 5899, 5909, 5919]

def awayOk (p : Nat) : Bool := datum (line p).2 || (taps (line p).2).isEmpty || Nat.beq (roleAt p) 0 || Nat.blt p 24 || Nat.beq p 273 || Nat.beq p 326 || ctl.any (Nat.beq p) || (taps (line p).2).all (awayFrom 205568 205940 p)

theorem away0 : ((List.range 3000).all awayOk) = true := by decide +kernel
theorem away1 : ((List.range 2930).all fun j => awayOk (3000 + j)) = true := by decide +kernel
theorem away_ok {p : Nat} (hp : p < len) : awayOk p = true := by
  by_cases h : p < 3000
  · exact List.all_eq_true.1 away0 p (List.mem_range.2 h)
  · have := List.all_eq_true.1 away1 (p - 3000) (List.mem_range.2 (by unfold len at hp; omega))
    rwa [show 3000 + (p - 3000) = p by omega] at this
end Lachesis.MegaMoe
