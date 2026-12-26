import Kernels.MegaMoe.Ranges

/-! # The device's addresses are in their ranges: lines 5250 to 5930 -/

namespace Lachesis.MegaMoe
set_option maxRecDepth 100000
theorem g_ok4 : ((List.range' 5250 680).all fun p => byHand.any (Nat.beq p) || (gtaps (line p).2).isEmpty || Nat.ble 118 p && gOk p) = true := by decide +kernel
end Lachesis.MegaMoe
