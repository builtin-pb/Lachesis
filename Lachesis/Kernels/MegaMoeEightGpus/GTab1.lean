import Kernels.MegaMoeEightGpus.Ranges

/-! # The device's addresses are in their ranges: lines 0 to 1200 -/

namespace Lachesis.MegaMoeEightGpus
set_option maxRecDepth 100000
theorem g_ok1 : ((List.range' 0 1200).all fun p => byHand.any (Nat.beq p) || (gtaps (line p).2).isEmpty || Nat.ble 118 p && gOk p) = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
