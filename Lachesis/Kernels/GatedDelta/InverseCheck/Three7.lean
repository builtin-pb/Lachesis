import Kernels.GatedDelta.Inverse

/-! # Piece 3 on the text, lanes 112 to 127: each stage -/

namespace Lachesis.GatedDelta.Inverse
set_option maxRecDepth 100000
theorem part3_7_0 : ((List.range 16).all fun j => (List.range 5).all fun a => check3 (112+j) 0 (2*a)) = true := by decide +kernel
theorem part3_7_1 : ((List.range 16).all fun j => (List.range 5).all fun a => check3 (112+j) 0 (2*(5+a))) = true := by decide +kernel
theorem part3_7_2 : ((List.range 16).all fun j => (List.range 5).all fun a => check3 (112+j) 0 (2*(10+a))) = true := by decide +kernel
end Lachesis.GatedDelta.Inverse
