import Kernels.GatedDelta.Inverse

/-! # Piece 1 on the text, lanes 32 to 63: each stage -/

namespace Lachesis.GatedDelta.Inverse
set_option maxRecDepth 100000
theorem part1_2_0 : ((List.range 16).all fun j => (List.range 5).all fun a => check1 (32+j) 0 (2*a)) = true := by decide +kernel
theorem part1_3_0 : ((List.range 16).all fun j => (List.range 5).all fun a => check1 (48+j) 0 (2*a)) = true := by decide +kernel
end Lachesis.GatedDelta.Inverse
