import Kernels.MegaMoeEightGpus.EpiT

/-! # The epilogue's largest numbers: no line of the last part comes there, from line 5804 on -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus

set_option maxRecDepth 100000

theorem late1 : ((List.range' 5804 340).all fun p => away 228352 229376 p) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus.Epi
