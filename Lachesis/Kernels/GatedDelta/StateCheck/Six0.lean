import Kernels.GatedDelta.State

/-! # Piece 6 on the text, threads 0 to 127: each stage -/

namespace Lachesis.GatedDelta.State
set_option maxRecDepth 100000
theorem part6_0_0 : ((List.range 16).all fun j => (List.range 3).all fun a => check6 (0+j) 0 a) = true := by decide +kernel
theorem part6_1_0 : ((List.range 16).all fun j => (List.range 3).all fun a => check6 (16+j) 0 a) = true := by decide +kernel
theorem part6_2_0 : ((List.range 16).all fun j => (List.range 3).all fun a => check6 (32+j) 0 a) = true := by decide +kernel
theorem part6_3_0 : ((List.range 16).all fun j => (List.range 3).all fun a => check6 (48+j) 0 a) = true := by decide +kernel
theorem part6_4_0 : ((List.range 16).all fun j => (List.range 3).all fun a => check6 (64+j) 0 a) = true := by decide +kernel
theorem part6_5_0 : ((List.range 16).all fun j => (List.range 3).all fun a => check6 (80+j) 0 a) = true := by decide +kernel
theorem part6_6_0 : ((List.range 16).all fun j => (List.range 3).all fun a => check6 (96+j) 0 a) = true := by decide +kernel
theorem part6_7_0 : ((List.range 16).all fun j => (List.range 3).all fun a => check6 (112+j) 0 a) = true := by decide +kernel
end Lachesis.GatedDelta.State
