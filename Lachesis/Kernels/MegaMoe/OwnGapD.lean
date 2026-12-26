import Kernels.MegaMoe.OwnShutT2

/-! # Bytes 64 to 1,023 of a block's array are only the last copy's: tables -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

theorem gap22 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (4100 + j)) = true := by decide +kernel
theorem gap23 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (4200 + j)) = true := by decide +kernel
theorem gap24 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (4300 + j)) = true := by decide +kernel
theorem gap25 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (4400 + j)) = true := by decide +kernel
theorem gap26 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (4500 + j)) = true := by decide +kernel
theorem gap27 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (4600 + j)) = true := by decide +kernel
theorem gap28 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (4700 + j)) = true := by decide +kernel
theorem gap29 : ((List.range 100).all fun j => shutL (clearB 64 1024) lastUse (4800 + j)) = true := by decide +kernel
end Lachesis.MegaMoe
