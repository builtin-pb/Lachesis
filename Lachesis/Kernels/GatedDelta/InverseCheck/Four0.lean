import Kernels.GatedDelta.Inverse

/-! # Piece 4 on the text, lanes 0 to 127: each stage -/

namespace Lachesis.GatedDelta.Inverse
set_option maxRecDepth 100000
theorem part4_0_0 : ((List.range 16).all fun j => (List.range 2).all fun a => check4 (0+j) 0 (2*a)) = true := by decide +kernel
theorem part4_1_0 : ((List.range 16).all fun j => (List.range 2).all fun a => check4 (16+j) 0 (2*a)) = true := by decide +kernel
theorem part4_2_0 : ((List.range 16).all fun j => (List.range 2).all fun a => check4 (32+j) 0 (2*a)) = true := by decide +kernel
theorem part4_3_0 : ((List.range 16).all fun j => (List.range 2).all fun a => check4 (48+j) 0 (2*a)) = true := by decide +kernel
theorem part4_4_0 : ((List.range 16).all fun j => (List.range 2).all fun a => check4 (64+j) 0 (2*a)) = true := by decide +kernel
theorem part4_5_0 : ((List.range 16).all fun j => (List.range 2).all fun a => check4 (80+j) 0 (2*a)) = true := by decide +kernel
theorem part4_6_0 : ((List.range 16).all fun j => (List.range 2).all fun a => check4 (96+j) 0 (2*a)) = true := by decide +kernel
theorem part4_7_0 : ((List.range 16).all fun j => (List.range 2).all fun a => check4 (112+j) 0 (2*a)) = true := by decide +kernel
end Lachesis.GatedDelta.Inverse
