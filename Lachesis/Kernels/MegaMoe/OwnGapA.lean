import Kernels.MegaMoe.OwnShutT2

/-! # Bytes 64 to 1,023 of a block's array are only the last copy's: tables -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

theorem gap0 : ((List.range 1000).all fun j => shutL (clearB 64 1024) lastUse (0 + j)) = true := by decide +kernel
theorem gap1 : ((List.range 500).all fun j => shutL (clearB 64 1024) lastUse (1000 + j)) = true := by decide +kernel
theorem gap2 : ((List.range 250).all fun j => shutL (clearB 64 1024) lastUse (1500 + j)) = true := by decide +kernel
theorem gap3 : ((List.range 250).all fun j => shutL (clearB 64 1024) lastUse (1750 + j)) = true := by decide +kernel
theorem gap4 : ((List.range 250).all fun j => shutL (clearB 64 1024) lastUse (2000 + j)) = true := by decide +kernel
theorem gap5 : ((List.range 250).all fun j => shutL (clearB 64 1024) lastUse (2250 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
