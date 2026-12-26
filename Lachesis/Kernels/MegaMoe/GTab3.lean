import Kernels.MegaMoe.Ranges

/-! # The device's addresses are in their ranges: lines 3500 to 5250 -/

namespace Lachesis.MegaMoe
set_option maxRecDepth 100000
theorem g_ok3 : ((List.range' 3500 1750).all fun p => byHand.any (Nat.beq p) || (gtaps (line p).2).isEmpty || Nat.ble 118 p && gOk p) = true := by decide +kernel
end Lachesis.MegaMoe
