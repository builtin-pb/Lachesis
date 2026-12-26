import Kernels.MegaMoe.OwnShutT2

/-! # Bytes 64 to 1,023 of a block's array are only the last copy's: tables -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

theorem gap30 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (4900 + j)) = true := by decide +kernel
theorem gap31 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (5000 + j)) = true := by decide +kernel
theorem gap32 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (5100 + j)) = true := by decide +kernel
theorem gap33 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (5200 + j)) = true := by decide +kernel
theorem gap34 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (5300 + j)) = true := by decide +kernel
theorem gap35 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (5400 + j)) = true := by decide +kernel
theorem gap36 : ((List.range 430).all fun j => shutL (clearB 64 1024) lastUse (5500 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
