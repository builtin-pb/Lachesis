import Kernels.MegaMoeEightGpus.CellsP

/-! # The epilogue's rounds: how often it passes the wait for its accumulator, and gives it back -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- Where a round's accumulator has not been given back yet. -/
def gaveT : List (Nat × Nat × Int) := [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 3437, 0), (3437, 4912, 1), (4912, 5189, 0), (5189, 5686, 1), (5686, 5767, 0), (5767, 5804, 1), (6492, 6496, 1), (6496, 6497, 0), (6497, 6501, 1), (6501, 6502, 0)]
/-- In its round a thread of the epilogue passes line 3458 once, and gives the accumulator back once, after its loads. -/
theorem once3458 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 3437, 0), (3437, 3459, 1), (3459, 5767, 0), (5767, 5804, 1), (6492, 6502, 0)]) [(3436, 1), (3458, -1)] q = true := tab_ok (by decide +kernel)
theorem onceBack : ∀ q < tlen, potOk (tab gaveT) [(3436, 1), (4911, -1), (5685, -1), (6495, -1), (6500, -1)] q = true := tab_ok (by decide +kernel)
/-- Behind each load its warp waits for it, a few lines on in one piece. -/
theorem ld_wait : (tcL.all fun p => decide (tab gaveT p = some 1) &&
    (List.range 8).any fun n => (List.range (n + 1)).all (fun j => !backL.any (Nat.beq (p + j)) && !(List.range 4).any (fun x => backL.any fun q => Nat.beq (p + j + x) q && Nat.beq j n) && (Nat.beq j n || decide (Warp.succs (p + j) (line (p + j)).1 (line (p + j)).2 = [p + j + 1]))) && match line (p + n) with | (none, .tcWait false) => true | _ => false) = true := by decide +kernel
/-- The fences before the lines that give the accumulator back. -/
theorem back_fence : ∀ q ∈ backL, (match line (q - 3) with | (none, .fence .tcBefore) => true | _ => false) = true ∧ headOf q ≤ q - 3 ∧ 3 < q ∧ q < tlen ∧ tab gaveT q = some 1 := by decide +kernel
end Lachesis.MegaMoeEightGpus
