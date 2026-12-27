import Kernels.GatedDelta.Inverse

/-! # Piece 2 on the text, lanes 96 to 127: each stage -/

namespace Lachesis.GatedDelta.Inverse
set_option maxRecDepth 100000
theorem part2_6_0 : ((List.range 16).all fun j => (List.range 3).all fun a => check2 (96+j) 0 (2*a)) = true := by decide +kernel
theorem part2_7_0 : ((List.range 16).all fun j => (List.range 3).all fun a => check2 (112+j) 0 (2*a)) = true := by decide +kernel
end Lachesis.GatedDelta.Inverse
