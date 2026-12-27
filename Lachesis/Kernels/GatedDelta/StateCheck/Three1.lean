import Kernels.GatedDelta.State

/-! # Piece 3 on the text, threads 64 to 127: each stage -/

namespace Lachesis.GatedDelta.State
set_option maxRecDepth 100000
theorem part3_4_0 : ((List.range 16).all fun j => (List.range 5).all fun a => check3 (64+j) 0 a) = true := by decide +kernel
theorem part3_5_0 : ((List.range 16).all fun j => (List.range 5).all fun a => check3 (80+j) 0 a) = true := by decide +kernel
theorem part3_6_0 : ((List.range 16).all fun j => (List.range 5).all fun a => check3 (96+j) 0 a) = true := by decide +kernel
theorem part3_7_0 : ((List.range 16).all fun j => (List.range 5).all fun a => check3 (112+j) 0 a) = true := by decide +kernel
end Lachesis.GatedDelta.State
