import Kernels.MegaMoeEightGpus.EpiT

/-! # The epilogue's shared memory: no other line comes there, lines 4000 to 4750 -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus

set_option maxRecDepth 100000

theorem both32 : some125 bothOk 32 = true := by decide +kernel
theorem both33 : some125 bothOk 33 = true := by decide +kernel
theorem both34 : some125 bothOk 34 = true := by decide +kernel
theorem both35 : some125 bothOk 35 = true := by decide +kernel
theorem both36 : some125 bothOk 36 = true := by decide +kernel
theorem both37 : some125 bothOk 37 = true := by decide +kernel
end Lachesis.MegaMoeEightGpus.Epi
