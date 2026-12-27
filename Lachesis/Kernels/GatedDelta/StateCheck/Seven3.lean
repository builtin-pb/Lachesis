import Kernels.GatedDelta.State

/-! # Piece 7 on the text, threads 96 to 127: each stage -/

namespace Lachesis.GatedDelta.State
set_option maxRecDepth 100000
theorem part7_6_0 : ((List.range 16).all fun j => (List.range 1).all fun a => check7 (96+j) 0 a) = true := by decide +kernel
theorem part7_7_0 : ((List.range 16).all fun j => (List.range 1).all fun a => check7 (112+j) 0 a) = true := by decide +kernel
end Lachesis.GatedDelta.State
