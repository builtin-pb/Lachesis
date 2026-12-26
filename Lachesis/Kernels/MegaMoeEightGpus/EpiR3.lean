import Kernels.MegaMoeEightGpus.EpiR1
import Kernels.MegaMoeEightGpus.EpiR2

/-! # The epilogue's shared memory: the operands are what `plc` says, all -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem ops4 : [(5095, 1, 3), (5120, 5, 3), (5122, 2, 6), (5123, 2, 7), (5134, 3, 0), (5153, 7, 0), (5285, 6, 0), (5297, 6, 1), (5309, 6, 2), (5321, 6, 3), (5333, 4, 0), (5351, 4, 1), (5369, 4, 2), (5386, 4, 3), (5468, 6, 0)].all opOk = true := by decide +kernel
theorem ops5 : [(5480, 6, 1), (5492, 6, 2), (5504, 6, 3), (5514, 4, 0), (5532, 4, 1), (5550, 4, 2), (5568, 4, 3), (5650, 6, 0), (5662, 6, 1), (5674, 6, 2), (5690, 6, 3), (5700, 4, 0), (5718, 4, 1), (5736, 4, 2), (5754, 4, 3)].all opOk = true := by decide +kernel
theorem ops_ok : (useL.all opOk) = true := by
  have h := congrArg₂ and ops0 (congrArg₂ and ops1 (congrArg₂ and ops2 (congrArg₂ and ops3 (congrArg₂ and ops4 ops5))))
  simp only [← List.all_append, Bool.and_true] at h
  exact h
end Lachesis.MegaMoeEightGpus.Epi
