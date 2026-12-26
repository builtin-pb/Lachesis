import Kernels.MegaMoe.Trap

/-! # Stores that lie behind the counts -/

namespace Lachesis.MegaMoe
open Front Flow

set_option maxRecDepth 100000

/-- That a line's writes to shared memory lie past its first 64 bytes, by trying. -/
def lowOk (p : Nat) : Bool := (taps (line p).2).all fun x => !x.wr || Nat.ble x.n 1024 && awayFrom 0 64 p x
def farLs : List Nat := [1388, 1696, 2081, 2368, 2398, 2428, 2458, 2485, 2512, 2539, 2566, 2684, 2689, 2691, 2705, 2711, 2713, 2946]
theorem far_ok : (farLs.all lowOk) = true := by decide +kernel
end Lachesis.MegaMoe
