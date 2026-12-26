import Kernels.MegaMoe.Reach
import Kernels.MegaMoe.Unit
import Kernels.MegaMoe.Epi

/-! # The epilogue's shared memory: whose lines come there -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The bytes of a copy of bytes. -/
def bulkSz (p : Nat) : Nat := bif Nat.blt p 900 then 2048 else 4096
theorem bulkSz_ok : ((List.range len).all fun p => match (line p).2 with | .cpBulk _ _ _ _ (.bytes x) _ _ _ => (rd (bankAt p) x).any fun t => tryAt p t fun _ _ _ _ v => Nat.ble (v % 2 ^ 32) (bulkSz p) | _ => true) = true := by decide +kernel
/-- The addresses of shared memory that a line itself has, each with its bytes; a copy's where it lies there, a signal's barrier. -/
def spans (p : Nat) : List (Src Nat × Nat) := (taps (line p).2).map (fun x => (x.src, x.n)) ++ match (line p).2 with
  | .cpBulk .cluster _ dst _ (.bytes _) mb _ _ => (dst, bulkSz p) :: mb.toList.map (·, 8)
  | .cpBulk .cluster _ dst _ _ mb _ _ => (dst, bif big p then 16384 else bif Nat.beq p 1522 then 1024 else 512) :: mb.toList.map (·, 8)
  | .cpBulk _ _ _ src (.bytes _) _ _ _ => [(src, bulkSz p)]
  | .cpBulk _ _ _ src _ _ _ _ => [(src, 2560)]
  | .commit a _ => [(a, 8)]
  | .alloc a _ => [(a, 4)]
  | _ => []
def away (lo hi p : Nat) : Bool := (spans p).all fun x => awayFrom lo hi p ⟨x.1, x.2, true, true⟩

/-- Lines that find their address by a count or through a mapped one. -/
def byHandE : List Nat := [273, 326, 2983, 4623, 4950, 5340]
/-- The lines on the epilogue's largest magnitudes: lanes 0 to 3 store their own, all load their neighbour warp's. -/
def ampSt : List (Nat × Nat) := [(3081, 0), (3160, 1), (3252, 2), (3331, 3), (3423, 4), (3717, 0), (3796, 1), (3888, 2), (3973, 3), (4059, 4), (4352, 0), (4431, 1), (4529, 2), (4608, 3), (4698, 4)]
def ampLd : List (Nat × Nat) := [(3428, 0), (3459, 1), (3489, 2), (3519, 3), (3549, 4), (4064, 0), (4094, 1), (4124, 2), (4154, 3), (4184, 4), (4703, 0), (4733, 1), (4763, 2), (4793, 3), (4823, 4)]
/-- The loads of what the epilogue has put for its stores to the device's memory: scales, and rows of the second matrix. -/
def scaLd : List Nat := [3598, 4234, 4873]
def outLd : List (Nat × Nat) := [(5056, 0), (5065, 1), (5074, 2), (5083, 3), (5091, 4), (5201, 0), (5210, 1), (5219, 2), (5228, 3), (5237, 4), (5351, 0), (5360, 1), (5369, 2), (5378, 3), (5387, 4)]
/-- The stores of scales, by the line of ten and the copy's round. -/
def scaSt : List (Nat × Nat) := [(3456, 0), (3457, 1), (3486, 2), (3487, 3), (3516, 4), (3517, 5), (3546, 6), (3547, 7), (3576, 8), (3577, 9), (4091, 0), (4092, 1), (4121, 2), (4122, 3), (4151, 4), (4152, 5), (4181, 6), (4182, 7), (4211, 8), (4212, 9), (4730, 0), (4731, 1), (4760, 2), (4761, 3), (4790, 4), (4791, 5), (4820, 6), (4821, 7), (4850, 8), (4851, 9)]
/-- The copies to the device's memory. -/
def rowCp : List Nat := [3622, 4257, 4896]
def has (l : List (Nat × Nat)) (p : Nat) : Bool := l.any fun x => Nat.beq x.1 p
/-- The lines after the epilogue's last task, which copy the output through the bytes below 65,536. -/
def lateL : List (Nat × Nat) := [(5431, 5873)]
def awayB (p : Nat) : Bool := (spans p).all fun x => match rd (bankAt p) x.1 with
  | some t => tryAt p t fun _ _ _ _ v => outside 17408 37888 x.2 v && outside 204288 205568 x.2 v
  | none => false
/-- The lines on one of the epilogue's two regions. -/
def onAmp (p : Nat) : Bool := has ampSt p || has ampLd p
def onBuf (p : Nat) : Bool := has scaSt p || inB scaLd p || has outLd p || inB rowCp p
def bothOk (p : Nat) : Bool := onAmp p || onBuf p || inB byHandE p || within lateL p || awayB p
/-- Lines 125 together. -/
def some125 (f : Nat → Bool) (n : Nat) : Bool := (List.range 125).all fun j => Nat.ble len (125 * n + j) || f (125 * n + j)
theorem all125 {f : Nat → Bool} (h : ∀ n < 48, some125 f n = true) {p : Nat} (hp : p < len) : f p = true := by
  have h1 := List.all_eq_true.1 (h (p / 125) (by unfold len at hp; omega)) (p % 125) (List.mem_range.2 (by omega))
  rw [show 125 * (p / 125) + p % 125 = p by omega, Bool.or_eq_true, ble_dec, decide_eq_true_eq] at h1
  rcases h1 with h1 | h1
  · omega
  · exact h1
theorem late_dom : domOk 5430 lateL = true := by decide +kernel
end Lachesis.MegaMoe.Epi
