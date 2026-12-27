import Kernels.GatedDelta.State

/-! # Piece 5 on the text, threads 96 to 127: each stage -/

namespace Lachesis.GatedDelta.State
set_option maxRecDepth 100000
theorem part5_6_0 : ((List.range 16).all fun j => (List.range 1).all fun a => check5 (96+j) 0 a) = true := by decide +kernel
theorem part5_7_0 : ((List.range 16).all fun j => (List.range 1).all fun a => check5 (112+j) 0 a) = true := by decide +kernel
end Lachesis.GatedDelta.State
