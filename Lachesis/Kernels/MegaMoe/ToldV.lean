import Kernels.MegaMoe.ToldU

/-! # Copies that lie behind the counts -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The two copies that bring the results back, for the output, long after. -/
def lateB (p : Nat) : Bool := Nat.beq p 5507 || Nat.beq p 5613
theorem low_spots : ((List.range len).all fun p => lateB p || match (line p).2 with | .alloc .. => true | _ => (spots' p).all fun x => (rd (bankAt p) x.1).any fun t => tryAt p t fun _ _ _ _ v => outside 0 64 x.2 v && Nat.ble (v % 2 ^ 24) (2 ^ 23)) = true := by decide +kernel
end Lachesis.MegaMoe
