import Kernels.GatedDelta.Inverse

/-! # Piece 2 on the text, lanes 64 to 95: each stage -/

namespace Lachesis.GatedDelta.Inverse
set_option maxRecDepth 100000
theorem part2_4_0 : ((List.range 16).all fun j => (List.range 3).all fun a => check2 (64+j) 0 (2*a)) = true := by decide +kernel
theorem part2_5_0 : ((List.range 16).all fun j => (List.range 3).all fun a => check2 (80+j) 0 (2*a)) = true := by decide +kernel
end Lachesis.GatedDelta.Inverse
