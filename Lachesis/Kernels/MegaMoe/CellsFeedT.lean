import Kernels.MegaMoe.CellsJ
import Kernels.MegaMoe.Init

/-! # The way through a turn of the matrix unit's loop: the tables -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem mat_halves : [(2140, 2196), (2239, 2293)].all (fun (K, p) => soleOk K p && straightOk K p) = true ∧ domOk 2140 [(2141, 2331)] = true ∧ domOk 2239 [(2240, 2331)] = true ∧ domOk 2130 [(2131, 2331)] = true ∧ predT 2130 = [2129, 2330] ∧ (cutOf 2130).isSome := by decide +kernel
/-- Within a turn the lines only go up. -/
theorem turn_up : ((List.range' 2130 201).all fun p => (Warp.succs p (line p).1 (line p).2).all fun q => Nat.blt p q || Nat.beq p 2330 && Nat.beq q 2130 || !within [(2130, 2331)] q) = true := by decide +kernel
/-- The second number of the loop over steps is 0 at its start, and else the step before's plus 2. -/
theorem step_new : ((predT 2130).all fun p => Nat.beq p 2330 || sets p 2130 132002 (.lit 0)) = true := by decide +kernel
end Lachesis.MegaMoe
