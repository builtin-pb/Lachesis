import Kernels.MegaMoeEightGpus.EpiA
import Kernels.MegaMoeEightGpus.EpiL
import Kernels.MegaMoeEightGpus.Spots
import Kernels.MegaMoeEightGpus.Ctl
import Kernels.MegaMoeEightGpus.Site

/-! # The epilogue's shared memory: whose lines come there -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The bytes of a copy of bytes. -/
def bulkSz (_ : Nat) : Nat := 7168
theorem bulkSz_ok : ((List.range len).all fun p => match (line p).2 with | .cpBulk _ _ _ _ (.bytes x) _ _ _ => (rd (bankAt p) x).any fun t => tryAt p t fun _ _ _ _ v => Nat.ble (v % 2 ^ 32) (bulkSz p) | _ => true) = true := by decide +kernel
/-- The addresses of shared memory that a line itself has, each with its bytes; a copy's where it lies there, a signal's barrier. -/
def spans (p : Nat) : List (Src Nat × Nat) := (taps (line p).2).map (fun x => (x.src, x.n)) ++ match (line p).2 with
  | .cpBulk .cluster _ dst _ (.bytes _) mb _ _ => (dst, bulkSz p) :: mb.toList.map (·, 8)
  | .cpBulk .cluster _ dst _ _ mb _ _ => (dst, bif big p then 16384 else bif Nat.beq p 1417 then 1024 else 512) :: mb.toList.map (·, 8)
  | .cpBulk _ _ _ src (.bytes _) _ _ _ => [(src, bulkSz p)]
  | .cpBulk _ _ _ src _ _ _ _ => [(src, 2048)]
  | .commit a _ => [(a, 8)]
  | .alloc a _ => [(a, 4)]
  | _ => []
def away (lo hi p : Nat) : Bool := (spans p).all fun x => awayFrom lo hi p ⟨x.1, x.2, true, true⟩

/-- Lines that find their address by a count or through a mapped one. -/
def byHandE : List Nat := [312, 460, 4911, 5685, 6495, 6500]
/-- The lines on the epilogue's largest magnitudes: lanes 0 to 3 store their own, all load their neighbour warp's. -/
def ampSt : List (Nat × Nat) := [(3613, 0), (3706, 1), (3806, 2), (3899, 3), (4162, 0), (4255, 1), (4355, 2), (4448, 3), (4710, 0), (4803, 1), (4903, 2), (5000, 3)]
def ampLd : List (Nat × Nat) := [(3904, 0), (3935, 1), (3965, 2), (3995, 3), (4453, 0), (4483, 1), (4513, 2), (4543, 3), (5005, 0), (5035, 1), (5065, 2), (5095, 3)]
/-- The loads of what the epilogue has put for its stores to the device's memory: scales, and rows of the second matrix. -/
def scaLd : List Nat := [4048, 4582, 5134]
def outLd : List (Nat × Nat) := [(5333, 0), (5351, 1), (5369, 2), (5386, 3), (5514, 0), (5532, 1), (5550, 2), (5568, 3), (5700, 0), (5718, 1), (5736, 2), (5754, 3)]
/-- The stores of scales, by the line of ten and the copy's round. -/
def scaSt : List (Nat × Nat) := [(3932, 0), (3933, 1), (3962, 2), (3963, 3), (3992, 4), (3993, 5), (4022, 6), (4023, 7), (4480, 0), (4481, 1), (4510, 2), (4511, 3), (4540, 4), (4541, 5), (4570, 6), (4571, 7), (5032, 0), (5033, 1), (5062, 2), (5063, 3), (5092, 4), (5093, 5), (5122, 6), (5123, 7)]
/-- The copies to the device's memory. -/
def rowCp : List Nat := [4041, 4601, 5153]
def has (l : List (Nat × Nat)) (p : Nat) : Bool := l.any fun x => Nat.beq x.1 p
/-- The lines after the epilogue's last task, which copy the output through the bytes below 65,536. -/
def lateL : List (Nat × Nat) := [(5804, 6483)]
def awayB (p : Nat) : Bool := (spans p).all fun x => match rd (bankAt p) x.1 with
  | some t => tryAt p t fun _ _ _ _ v => outside 30720 47104 x.2 v && outside 228352 229376 x.2 v
  | none => false
/-- The lines on one of the epilogue's two regions. -/
def onAmp (p : Nat) : Bool := has ampSt p || has ampLd p
def onBuf (p : Nat) : Bool := has scaSt p || inB scaLd p || has outLd p || inB rowCp p
def bothOk (p : Nat) : Bool := onAmp p || onBuf p || inB byHandE p || within lateL p || awayB p
/-- Lines 125 together. -/
def some125 (f : Nat → Bool) (n : Nat) : Bool := (List.range 125).all fun j => Nat.ble len (125 * n + j) || f (125 * n + j)
theorem all125 {f : Nat → Bool} (h : ∀ n < 53, some125 f n = true) {p : Nat} (hp : p < len) : f p = true := by
  have h1 := List.all_eq_true.1 (h (p / 125) (by unfold len at hp; omega)) (p % 125) (List.mem_range.2 (by omega))
  rw [show 125 * (p / 125) + p % 125 = p by omega, Bool.or_eq_true, ble_dec, decide_eq_true_eq] at h1
  rcases h1 with h1 | h1
  · omega
  · exact h1
theorem late_dom : domOk 5803 lateL = true := by decide +kernel
end Lachesis.MegaMoeEightGpus.Epi
