import Kernels.MegaMoe.OwnShutT2

/-! # Bytes 64 to 1,023 of a block's array are only the last copy's: tables -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

theorem gap6 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (2500 + j)) = true := by decide +kernel
theorem gap7 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (2600 + j)) = true := by decide +kernel
theorem gap8 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (2700 + j)) = true := by decide +kernel
theorem gap9 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (2800 + j)) = true := by decide +kernel
theorem gap10 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (2900 + j)) = true := by decide +kernel
theorem gap11 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (3000 + j)) = true := by decide +kernel
theorem gap12 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (3100 + j)) = true := by decide +kernel
theorem gap13 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (3200 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
