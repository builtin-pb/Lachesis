import Kernels.GatedDelta.State

/-! # Piece 5 on the text, threads 32 to 63: each stage -/

namespace Lachesis.GatedDelta.State
set_option maxRecDepth 100000
theorem part5_2_0 : ((List.range 16).all fun j => (List.range 1).all fun a => check5 (32+j) 0 a) = true := by decide +kernel
theorem part5_3_0 : ((List.range 16).all fun j => (List.range 1).all fun a => check5 (48+j) 0 a) = true := by decide +kernel
end Lachesis.GatedDelta.State
