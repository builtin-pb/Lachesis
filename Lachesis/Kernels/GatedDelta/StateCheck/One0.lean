import Kernels.GatedDelta.State

/-! # Piece 1 on the text, threads 0 to 127: each stage -/

namespace Lachesis.GatedDelta.State
set_option maxRecDepth 100000
theorem part1_0_0 : ((List.range 16).all fun j => (List.range 10).all fun a => check1 (0+j) 0 a) = true := by decide +kernel
theorem part1_1_0 : ((List.range 16).all fun j => (List.range 10).all fun a => check1 (16+j) 0 a) = true := by decide +kernel
theorem part1_2_0 : ((List.range 16).all fun j => (List.range 10).all fun a => check1 (32+j) 0 a) = true := by decide +kernel
theorem part1_3_0 : ((List.range 16).all fun j => (List.range 10).all fun a => check1 (48+j) 0 a) = true := by decide +kernel
theorem part1_4_0 : ((List.range 16).all fun j => (List.range 10).all fun a => check1 (64+j) 0 a) = true := by decide +kernel
theorem part1_5_0 : ((List.range 16).all fun j => (List.range 10).all fun a => check1 (80+j) 0 a) = true := by decide +kernel
theorem part1_6_0 : ((List.range 16).all fun j => (List.range 10).all fun a => check1 (96+j) 0 a) = true := by decide +kernel
theorem part1_7_0 : ((List.range 16).all fun j => (List.range 10).all fun a => check1 (112+j) 0 a) = true := by decide +kernel
end Lachesis.GatedDelta.State
