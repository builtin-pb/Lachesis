import Kernels.MegaMoeEightGpus.OwnShutT
import Kernels.MegaMoeEightGpus.StageC1

/-! # Tables: which lines touch the stages -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The loaders' copies into the stages, in the lines that a thread comes to and in the others. -/
def loadLs : List Nat := [1480, 1484, 1497, 1501, 1541, 1546, 1560, 1565, 1603, 1607, 1616, 1620] ++ putCp.map (·.1)
/-- `n` bytes from `v` are clear of the stages. -/
def clearL : Nat → Nat → Bool := clearB 47104 228352
theorem off0 : shutFrom clearL (loadLs ++ lastUse) 0 1192 = true := by decide +kernel
theorem off1 : shutFrom clearL (loadLs ++ lastUse) 1192 91 = true := by decide +kernel
theorem off2 : shutFrom clearL (loadLs ++ lastUse) 1283 203 = true := by decide +kernel
theorem off3 : shutFrom clearL (loadLs ++ lastUse) 1486 117 = true := by decide +kernel
theorem off4 : shutFrom clearL (loadLs ++ lastUse) 1603 43 = true := by decide +kernel
theorem off5 : shutFrom clearL (loadLs ++ lastUse) 1646 150 = true := by decide +kernel
theorem off6 : shutFrom clearL (loadLs ++ lastUse) 1796 63 = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
