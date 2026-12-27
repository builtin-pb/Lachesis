import Kernels.GatedDelta.State

/-! # Piece 7 on the text, threads 32 to 63: each stage -/

namespace Lachesis.GatedDelta.State
set_option maxRecDepth 100000
theorem part7_2_0 : ((List.range 16).all fun j => (List.range 1).all fun a => check7 (32+j) 0 a) = true := by decide +kernel
theorem part7_3_0 : ((List.range 16).all fun j => (List.range 1).all fun a => check7 (48+j) 0 a) = true := by decide +kernel
end Lachesis.GatedDelta.State
