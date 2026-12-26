import Kernels.MegaMoe.CellsP

/-! # The epilogue's rounds: how often it passes the wait for its accumulator, and gives it back -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem once2940 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2919, 0), (2919, 2941, 1), (2941, 5395, 0), (5395, 5431, 1)]) [(2918, 1), (2940, -1)] q = true := tab_ok (by decide +kernel)
theorem onceBack : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2919, 0), (2919, 2984, 1), (2984, 2985, 0), (2985, 4624, 1), (4624, 4924, 0), (4924, 4951, 1), (4951, 4952, 0), (4952, 5341, 1), (5341, 5395, 0), (5395, 5431, 1)]) [(2918, 1), (2983, -1), (4623, -1), (4950, -1), (5340, -1)] q = true := tab_ok (by decide +kernel)
/-- Behind each load its warp waits for it, a few lines on in one piece. -/
theorem ld_wait : (tcL.all fun p => decide (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2919, 0), (2919, 2984, 1), (2984, 2985, 0), (2985, 4624, 1), (4624, 4924, 0), (4924, 4951, 1), (4951, 4952, 0), (4952, 5341, 1), (5341, 5395, 0), (5395, 5431, 1)] p = some 1) &&
    (List.range 8).any fun n => (List.range (n + 1)).all (fun j => !backL.any (Nat.beq (p + j)) && !(List.range 4).any (fun x => backL.any fun q => Nat.beq (p + j + x) q && Nat.beq j n) && (Nat.beq j n || decide (Warp.succs (p + j) (line (p + j)).1 (line (p + j)).2 = [p + j + 1]))) && match line (p + n) with | (none, .tcWait false) => true | _ => false) = true := by decide +kernel
/-- The fences before the lines that give the accumulator back. -/
theorem back_fence : ∀ q ∈ backL, (match line (q - 3) with | (none, .fence .tcBefore) => true | _ => false) = true ∧ headOf q ≤ q - 3 ∧ 3 < q ∧ q < len ∧ tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2919, 0), (2919, 2984, 1), (2984, 2985, 0), (2985, 4624, 1), (4624, 4924, 0), (4924, 4951, 1), (4951, 4952, 0), (4952, 5341, 1), (5341, 5395, 0), (5395, 5431, 1)] q = some 1 := by decide +kernel
end Lachesis.MegaMoe
