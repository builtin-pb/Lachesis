import Kernels.GatedDelta.State

/-! # Piece 2 on the text, threads 96 to 111: each stage -/

namespace Lachesis.GatedDelta.State
set_option maxRecDepth 100000
theorem part2_6_0 : ((List.range 16).all fun j => (List.range 2).all fun a => check2 (96+j) 0 a) = true := by decide +kernel
end Lachesis.GatedDelta.State
