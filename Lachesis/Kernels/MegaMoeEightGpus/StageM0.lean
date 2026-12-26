import Kernels.MegaMoeEightGpus.OwnShut
import Kernels.MegaMoeEightGpus.StageF

/-! # Which lines read the words of the matrix work's rings -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- A line at which a thread reads for itself. -/
def readsL (p : Nat) : Bool := match (line p).2 with | .waitLoop .. | .ld .. | .alloc .. => true | _ => false
/-- The waits at these words, those of steps that nobody comes to among them. -/
def ringWs : List Nat := [1395, 1233, 1243, 1253, 1263, 1273, 1283, 1711, 1770, 1831, 1892, 2181, 2280, 2519, 2546, 2573, 2600, 3458, 2138, 2389, 1459, 1520, 1585, 1984, 2402, 2432, 2462]
def readLs : List Nat := (List.range tlen).filter readsL
theorem reads_ok : (readLs.all (shutL (clearB 229472 229600) ringWs)) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
