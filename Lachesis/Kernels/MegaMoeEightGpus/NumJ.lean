import Kernels.MegaMoeEightGpus.NumI

/-! # The first epilogue's arithmetic: a lane, and the lanes together -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.Float

/-- **What a lane makes of its row's four numbers and largest magnitudes** (3903 to 3928): `m e` the largest for row `e`, `T y` the numbers' registers, `Z` the word of four bytes. -/
inductive Packed (m0 m1 T0 T1 s0 s1 Z : ℕ) : Prop
  | mk {a a' p p' h h' k k' l l' f f' F M M' K K' : ℕ}
    (a1 : (AluOp.add 32).gives [m0, 2097151] a) (a2 : (AluOp.setp .lt 32 false).gives [a, 947912704] p) (a3 : (AluOp.shr 32 false).gives [a, 23] h) (a4 : (AluOp.add 32).gives [h, 4294967288] k) (a5 : AluOp.selp.gives [105, k, p] s0)
    (b1 : (AluOp.add 32).gives [m1, 2097151] a') (b2 : (AluOp.setp .lt 32 false).gives [a', 947912704] p') (b3 : (AluOp.shr 32 false).gives [a', 23] h') (b4 : (AluOp.add 32).gives [h', 4294967288] k') (b5 : AluOp.selp.gives [105, k', p'] s1)
    (a6 : (AluOp.shl 32).gives [s0, 23] l) (a7 : (AluOp.sub 32).gives [2130706432, l] f) (b6 : (AluOp.shl 32).gives [s1, 23] l') (b7 : (AluOp.sub 32).gives [2130706432, l'] f') (packF : (AluOp.pack 32).gives [f, f'] F)
    (times0 : (fl .mul 2).gives [T0, F] M) (times1 : (fl .mul 2).gives [T1, F] M') (bytes0 : toFp8.gives [bits M 32 32, bits M 0 32] K) (bytes1 : toFp8.gives [bits M' 32 32, bits M' 0 32] K') (packZ : (AluOp.pack 16).gives [K, K'] Z) : Packed m0 m1 T0 T1 s0 s1 Z

theorem sel_map (f : ℕ → ℕ) (i a b : ℕ) : sel i (f a) (f b) = f (sel i a b) := by unfold sel; split <;> rfl

/-- **A lane's scales and bytes are the layer's**, for the largest magnitudes that it has. -/
theorem Packed.lane {m0 m1 T0 T1 s0 s1 Z : ℕ} (h : Packed m0 m1 T0 T1 s0 s1 Z) (h0 : m0 ≤ top) (h1 : m1 ≤ top) {e : ℕ} (he : e < 2) :
    sel e s0 s1 = scaleOf (sel e m0 m1) ∧ sel e s0 s1 < 256 ∧ ∀ y < 2, ∃ b, Times (bits (sel y T0 T1) (32 * e) 32) (2 ^ 23 * (254 - scaleOf (sel e m0 m1))) b ∧ ToFp8 b (bits Z (8 * (2 * y + e)) 8) := by
  obtain ⟨a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, a6, a7, b6, b7, hF, t0, t1, k0, k1, hZ⟩ := h
  obtain ⟨rfl, rfl, z1⟩ := scale_is h0 a1 a2 a3 a4 a5 a6 a7
  obtain ⟨rfl, rfl, z2⟩ := scale_is h1 b1 b2 b3 b4 b5 b6 b7
  have lt : ∀ s, 2 ^ 23 * (254 - s) < 2 ^ 32 := fun s => by generalize e : 254 - s = r; omega
  rw [← sel_map (fun m => 2 ^ 23 * (254 - scaleOf m)), ← sel_map scaleOf]
  refine ⟨rfl, by unfold sel; split <;> [exact z1; exact z2], fun y hy => ?_⟩
  rw [word_byte hZ hy he]
  rcases two hy with rfl | rfl
  · exact bytes_two (lt _) (lt _) hF t0 k0 he
  · exact bytes_two (lt _) (lt _) hF t1 k1 he

/-- The search of a lane among its two numbers of a row (3592 to 3599). -/
inductive Sought (a a' v : ℕ) : Prop
  | mk {b u b' : ℕ} (mag : (fl .abs 1).gives [a] b) (first : (fl (.pick true false 2) 1).gives [b, 0] u) (mag' : (fl .abs 1).gives [a'] b') (second : (fl (.pick true false 2) 1).gives [u, b'] v) : Sought a a' v

end Lachesis.MegaMoeEightGpus.Num
