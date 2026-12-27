import Kernels.GatedDelta.Inverse

/-! # Piece 2 on the text, lanes 0 to 31: each stage -/

namespace Lachesis.GatedDelta.Inverse
set_option maxRecDepth 100000
theorem part2_0_0 : ((List.range 16).all fun j => (List.range 3).all fun a => check2 (0+j) 0 (2*a)) = true := by decide +kernel
theorem part2_1_0 : ((List.range 16).all fun j => (List.range 3).all fun a => check2 (16+j) 0 (2*a)) = true := by decide +kernel
end Lachesis.GatedDelta.Inverse
