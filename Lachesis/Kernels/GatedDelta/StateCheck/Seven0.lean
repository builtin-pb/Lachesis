import Kernels.GatedDelta.State

/-! # Piece 7 on the text, threads 0 to 31: each stage -/

namespace Lachesis.GatedDelta.State
set_option maxRecDepth 100000
theorem part7_0_0 : ((List.range 16).all fun j => (List.range 1).all fun a => check7 (0+j) 0 a) = true := by decide +kernel
theorem part7_1_0 : ((List.range 16).all fun j => (List.range 1).all fun a => check7 (16+j) 0 a) = true := by decide +kernel
end Lachesis.GatedDelta.State
