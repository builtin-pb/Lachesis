import Kernels.GatedDelta.State

/-! # Piece 3 on the text, threads 0 to 63: each stage -/

namespace Lachesis.GatedDelta.State
set_option maxRecDepth 100000
theorem part3_0_0 : ((List.range 16).all fun j => (List.range 5).all fun a => check3 (0+j) 0 a) = true := by decide +kernel
theorem part3_1_0 : ((List.range 16).all fun j => (List.range 5).all fun a => check3 (16+j) 0 a) = true := by decide +kernel
theorem part3_2_0 : ((List.range 16).all fun j => (List.range 5).all fun a => check3 (32+j) 0 a) = true := by decide +kernel
theorem part3_3_0 : ((List.range 16).all fun j => (List.range 5).all fun a => check3 (48+j) 0 a) = true := by decide +kernel
end Lachesis.GatedDelta.State
