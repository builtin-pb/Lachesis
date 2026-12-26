import Kernels.MegaMoe.OwnShutT2

/-! # Bytes 64 to 1,023 of a block's array are only the last copy's: tables -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

theorem gap14 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (3300 + j)) = true := by decide +kernel
theorem gap15 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (3400 + j)) = true := by decide +kernel
theorem gap16 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (3500 + j)) = true := by decide +kernel
theorem gap17 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (3600 + j)) = true := by decide +kernel
theorem gap18 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (3700 + j)) = true := by decide +kernel
theorem gap19 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (3800 + j)) = true := by decide +kernel
theorem gap20 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (3900 + j)) = true := by decide +kernel
theorem gap21 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (4000 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
