import Kernels.MegaMoeEightGpus.EpiT

/-! # The epilogue's largest numbers: no line of the last part comes there, from line 6144 on -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus

set_option maxRecDepth 100000

theorem late2 : ((List.range' 6144 339).all fun p => away 228352 229376 p) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus.Epi
