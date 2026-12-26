import Kernels.MegaMoe.Stage
import Kernels.MegaMoe.OwnShut

/-! # Which lines read the words of the matrix work's rings -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

/-- The bytes are a block's own, and none of these words'. -/
def clearS (n v : Nat) : Bool := Nat.ble (v % 2 ^ 24) (2 ^ 20) && outside 205664 205776 n v
/-- A line at which a thread reads for itself. -/
def readsL (p : Nat) : Bool := match (line p).2 with | .waitLoop .. | .ld .. | .alloc .. => true | _ => false
/-- The waits at these words, those of tasks that nobody is given among them. -/
def ringWs : List Nat := [1500, 5879, 5889, 5899, 5909, 5919, 1759, 1798, 1838, 1878, 2135, 2234, 2473, 2500, 2527, 2554, 2940, 2096, 2343, 1564, 1606, 1649, 1951, 2356, 2386, 2416]
def readLs : List Nat := (List.range len).filter readsL
theorem reads_ok : (readLs.all (shutL clearS ringWs)) = true := by decide +kernel
end Lachesis.MegaMoe
