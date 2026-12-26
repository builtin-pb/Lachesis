import Kernels.MegaMoeEightGpus.EpiR

/-! # The epilogue's shared memory: the operands are what `plc` says, the first round -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem ops0 : [(3613, 0, 0), (3706, 0, 1), (3806, 0, 2), (3899, 0, 3), (3904, 1, 0), (3929, 5, 0), (3932, 2, 0), (3933, 2, 1), (3935, 1, 1), (3960, 5, 1), (3962, 2, 2), (3963, 2, 3), (3965, 1, 2), (3990, 5, 2), (3992, 2, 4)].all opOk = true := by decide +kernel
theorem ops1 : [(3993, 2, 5), (3995, 1, 3), (4020, 5, 3), (4022, 2, 6), (4023, 2, 7), (4041, 7, 0), (4048, 3, 0), (4162, 0, 0), (4255, 0, 1), (4355, 0, 2), (4448, 0, 3), (4453, 1, 0), (4478, 5, 4), (4480, 2, 0), (4481, 2, 1)].all opOk = true := by decide +kernel
end Lachesis.MegaMoeEightGpus.Epi
