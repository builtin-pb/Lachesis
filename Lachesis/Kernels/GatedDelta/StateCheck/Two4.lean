import Kernels.GatedDelta.State

/-! # Piece 2 on the text, threads 64 to 79: each stage -/

namespace Lachesis.GatedDelta.State
set_option maxRecDepth 100000
theorem part2_4_0 : ((List.range 16).all fun j => (List.range 2).all fun a => check2 (64+j) 0 a) = true := by decide +kernel
end Lachesis.GatedDelta.State
