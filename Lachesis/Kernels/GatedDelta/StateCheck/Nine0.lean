import Kernels.GatedDelta.State

/-! # Piece 9 on the text, threads 0 to 63: each stage -/

namespace Lachesis.GatedDelta.State
set_option maxRecDepth 100000
theorem part9_0_0 : ((List.range 16).all fun j => (List.range 2).all fun a => check9 (0+j) 0 a) = true := by decide +kernel
theorem part9_1_0 : ((List.range 16).all fun j => (List.range 2).all fun a => check9 (16+j) 0 a) = true := by decide +kernel
theorem part9_2_0 : ((List.range 16).all fun j => (List.range 2).all fun a => check9 (32+j) 0 a) = true := by decide +kernel
theorem part9_3_0 : ((List.range 16).all fun j => (List.range 2).all fun a => check9 (48+j) 0 a) = true := by decide +kernel
end Lachesis.GatedDelta.State
