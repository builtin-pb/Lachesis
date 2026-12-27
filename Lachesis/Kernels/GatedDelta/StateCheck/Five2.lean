import Kernels.GatedDelta.State

/-! # Piece 5 on the text, threads 64 to 95: each stage -/

namespace Lachesis.GatedDelta.State
set_option maxRecDepth 100000
theorem part5_4_0 : ((List.range 16).all fun j => (List.range 1).all fun a => check5 (64+j) 0 a) = true := by decide +kernel
theorem part5_5_0 : ((List.range 16).all fun j => (List.range 1).all fun a => check5 (80+j) 0 a) = true := by decide +kernel
end Lachesis.GatedDelta.State
