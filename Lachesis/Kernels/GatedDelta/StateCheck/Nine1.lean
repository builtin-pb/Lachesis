import Kernels.GatedDelta.State

/-! # Piece 9 on the text, threads 64 to 127: each stage -/

namespace Lachesis.GatedDelta.State
set_option maxRecDepth 100000
theorem part9_4_0 : ((List.range 16).all fun j => (List.range 2).all fun a => check9 (64+j) 0 a) = true := by decide +kernel
theorem part9_5_0 : ((List.range 16).all fun j => (List.range 2).all fun a => check9 (80+j) 0 a) = true := by decide +kernel
theorem part9_6_0 : ((List.range 16).all fun j => (List.range 2).all fun a => check9 (96+j) 0 a) = true := by decide +kernel
theorem part9_7_0 : ((List.range 16).all fun j => (List.range 2).all fun a => check9 (112+j) 0 a) = true := by decide +kernel
end Lachesis.GatedDelta.State
