import Kernels.MegaMoeEightGpus.EpiT

/-! # The epilogue's shared memory: no other line comes there, lines 2375 to 3000 -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus

set_option maxRecDepth 100000

theorem both19 : some125 bothOk 19 = true := by decide +kernel
theorem both20 : some125 bothOk 20 = true := by decide +kernel
theorem both21 : some125 bothOk 21 = true := by decide +kernel
theorem both22 : some125 bothOk 22 = true := by decide +kernel
theorem both23 : some125 bothOk 23 = true := by decide +kernel
end Lachesis.MegaMoeEightGpus.Epi
