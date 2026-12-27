import Kernels.GatedDelta.Inverse

/-! # Piece 1 on the text, lanes 96 to 127: each stage -/

namespace Lachesis.GatedDelta.Inverse
set_option maxRecDepth 100000
theorem part1_6_0 : ((List.range 16).all fun j => (List.range 5).all fun a => check1 (96+j) 0 (2*a)) = true := by decide +kernel
theorem part1_7_0 : ((List.range 16).all fun j => (List.range 5).all fun a => check1 (112+j) 0 (2*a)) = true := by decide +kernel
end Lachesis.GatedDelta.Inverse
