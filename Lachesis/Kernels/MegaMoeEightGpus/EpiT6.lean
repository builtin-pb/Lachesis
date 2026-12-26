import Kernels.MegaMoeEightGpus.EpiT

/-! # The epilogue's shared memory: no other line comes there, lines 1750 to 2375 -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus

set_option maxRecDepth 100000

theorem both14 : some125 bothOk 14 = true := by decide +kernel
theorem both15 : some125 bothOk 15 = true := by decide +kernel
theorem both16 : some125 bothOk 16 = true := by decide +kernel
theorem both17 : some125 bothOk 17 = true := by decide +kernel
theorem both18 : some125 bothOk 18 = true := by decide +kernel
end Lachesis.MegaMoeEightGpus.Epi
