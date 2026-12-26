import Kernels.MegaMoeEightGpus.EpiR

/-! # The epilogue's shared memory: the operands are what `plc` says, the second -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem ops2 : [(4483, 1, 1), (4508, 5, 5), (4510, 2, 2), (4511, 2, 3), (4513, 1, 2), (4538, 5, 6), (4540, 2, 4), (4541, 2, 5), (4543, 1, 3), (4568, 5, 7), (4570, 2, 6), (4571, 2, 7), (4582, 3, 0), (4601, 7, 1), (4710, 0, 0)].all opOk = true := by decide +kernel
theorem ops3 : [(4803, 0, 1), (4903, 0, 2), (5000, 0, 3), (5005, 1, 0), (5030, 5, 0), (5032, 2, 0), (5033, 2, 1), (5035, 1, 1), (5060, 5, 1), (5062, 2, 2), (5063, 2, 3), (5065, 1, 2), (5090, 5, 2), (5092, 2, 4), (5093, 2, 5)].all opOk = true := by decide +kernel
end Lachesis.MegaMoeEightGpus.Epi
