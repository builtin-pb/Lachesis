import Kernels.GatedDelta.Inverse

/-! # Piece 3 on the text, lanes 96 to 111: each stage -/

namespace Lachesis.GatedDelta.Inverse
set_option maxRecDepth 100000
theorem part3_6_0 : ((List.range 16).all fun j => (List.range 5).all fun a => check3 (96+j) 0 (2*a)) = true := by decide +kernel
theorem part3_6_1 : ((List.range 16).all fun j => (List.range 5).all fun a => check3 (96+j) 0 (2*(5+a))) = true := by decide +kernel
theorem part3_6_2 : ((List.range 16).all fun j => (List.range 5).all fun a => check3 (96+j) 0 (2*(10+a))) = true := by decide +kernel
end Lachesis.GatedDelta.Inverse
