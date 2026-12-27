import Kernels.GatedDelta.Inverse

/-! # Piece 2 on the text, lanes 32 to 63: each stage -/

namespace Lachesis.GatedDelta.Inverse
set_option maxRecDepth 100000
theorem part2_2_0 : ((List.range 16).all fun j => (List.range 3).all fun a => check2 (32+j) 0 (2*a)) = true := by decide +kernel
theorem part2_3_0 : ((List.range 16).all fun j => (List.range 3).all fun a => check2 (48+j) 0 (2*a)) = true := by decide +kernel
end Lachesis.GatedDelta.Inverse
