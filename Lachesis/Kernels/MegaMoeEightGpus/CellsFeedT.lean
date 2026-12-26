import Kernels.MegaMoeEightGpus.CellsJ
import Kernels.MegaMoeEightGpus.Init

/-! # The way through a turn of the matrix unit's loop: the tables -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem mat_halves : [(2186, 2242), (2285, 2339)].all (fun (K, p) => soleOk K p && straightOk K p) = true ∧ domOk 2186 [(2187, 2377)] = true ∧ domOk 2285 [(2286, 2377)] = true ∧ domOk 2176 [(2177, 2377)] = true ∧ predT 2176 = [2175, 2376] ∧ (cutOf 2176).isSome := by decide +kernel
/-- Within a turn the lines only go up. -/
theorem turn_up : ((List.range' 2176 238).all fun p => (Warp.succs p (line p).1 (line p).2).all fun q => Nat.blt p q || Nat.beq p 2376 && Nat.beq q 2176 || !within [(2176, 2377)] q) = true := by decide +kernel
/-- The second number of the loop over steps is 0 at its start, and else the step before's plus 2. -/
theorem step_new : ((predT 2176).all fun p => Nat.beq p 2376 || sets p 2176 129441 (.lit 0)) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
