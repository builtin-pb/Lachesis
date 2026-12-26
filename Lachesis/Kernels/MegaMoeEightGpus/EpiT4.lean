import Kernels.MegaMoeEightGpus.EpiT

/-! # The epilogue's shared memory: no other line comes there, lines 3000 to 4000 -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus

set_option maxRecDepth 100000

theorem both24 : some125 bothOk 24 = true := by decide +kernel
theorem both25 : some125 bothOk 25 = true := by decide +kernel
theorem both26 : some125 bothOk 26 = true := by decide +kernel
theorem both27 : some125 bothOk 27 = true := by decide +kernel
theorem both28 : some125 bothOk 28 = true := by decide +kernel
theorem both29 : some125 bothOk 29 = true := by decide +kernel
theorem both30 : some125 bothOk 30 = true := by decide +kernel
theorem both31 : some125 bothOk 31 = true := by decide +kernel
end Lachesis.MegaMoeEightGpus.Epi
