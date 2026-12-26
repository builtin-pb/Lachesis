import Kernels.MegaMoeEightGpus.EpiT

/-! # The epilogue's shared memory: no other line comes there, lines 1000 to 1750 -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus

set_option maxRecDepth 100000

theorem both8 : some125 bothOk 8 = true := by decide +kernel
theorem both9 : some125 bothOk 9 = true := by decide +kernel
theorem both10 : some125 bothOk 10 = true := by decide +kernel
theorem both11 : some125 bothOk 11 = true := by decide +kernel
theorem both12 : some125 bothOk 12 = true := by decide +kernel
theorem both13 : some125 bothOk 13 = true := by decide +kernel
end Lachesis.MegaMoeEightGpus.Epi
