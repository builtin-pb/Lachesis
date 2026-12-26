import Kernels.MegaMoe.OwnShutD

/-! # Tables: which lines touch the stages -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The loaders' copies, in the lines that a thread comes to and in the others; and the last copies, which use the first stages' bytes again. -/
def loadLs : List Nat := [1518, 1522, 1583, 1587, 1625, 1630, 1665, 1670, 1777, 1782, 1817, 1822, 1857, 1862, 1897, 1902, 5507, 5613, 5632, 5653, 5674, 5695, 5716, 5737, 5758, 5779]
/-- A line's shared accesses keep off the stages. -/
def offStage (p : Nat) : Bool := shutL (clearB 37888 204288) loadLs p
theorem offA : ((List.range 1500).all fun j => offStage (0 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
