import Kernels.MegaMoeEightGpus.EpiT

/-! # The epilogue's shared memory: no other line comes there, lines 0 to 1000 -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus

set_option maxRecDepth 100000

theorem both0 : some125 bothOk 0 = true := by decide +kernel
theorem both1 : some125 bothOk 1 = true := by decide +kernel
theorem both2 : some125 bothOk 2 = true := by decide +kernel
theorem both3 : some125 bothOk 3 = true := by decide +kernel
theorem both4 : some125 bothOk 4 = true := by decide +kernel
theorem both5 : some125 bothOk 5 = true := by decide +kernel
theorem both6 : some125 bothOk 6 = true := by decide +kernel
theorem both7 : some125 bothOk 7 = true := by decide +kernel
end Lachesis.MegaMoeEightGpus.Epi
