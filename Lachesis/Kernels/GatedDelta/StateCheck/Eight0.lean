import Kernels.GatedDelta.State

/-! # Piece 8 on the text, threads 0 to 127: each stage -/

namespace Lachesis.GatedDelta.State
set_option maxRecDepth 100000
theorem part8_0_0 : ((List.range 16).all fun j => (List.range 4).all fun a => check8 (0+j) 0 a) = true := by decide +kernel
theorem part8_1_0 : ((List.range 16).all fun j => (List.range 4).all fun a => check8 (16+j) 0 a) = true := by decide +kernel
theorem part8_2_0 : ((List.range 16).all fun j => (List.range 4).all fun a => check8 (32+j) 0 a) = true := by decide +kernel
theorem part8_3_0 : ((List.range 16).all fun j => (List.range 4).all fun a => check8 (48+j) 0 a) = true := by decide +kernel
theorem part8_4_0 : ((List.range 16).all fun j => (List.range 4).all fun a => check8 (64+j) 0 a) = true := by decide +kernel
theorem part8_5_0 : ((List.range 16).all fun j => (List.range 4).all fun a => check8 (80+j) 0 a) = true := by decide +kernel
theorem part8_6_0 : ((List.range 16).all fun j => (List.range 4).all fun a => check8 (96+j) 0 a) = true := by decide +kernel
theorem part8_7_0 : ((List.range 16).all fun j => (List.range 4).all fun a => check8 (112+j) 0 a) = true := by decide +kernel
end Lachesis.GatedDelta.State
