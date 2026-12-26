import Kernels.TopK.X11
import Kernels.TopK.M8
import Kernels.TopK.Short

/-! # Rows of 2,049 to 16,384 scores -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

/-- A middle row's phases, from the first to the last. -/
theorem solo_mid {F B : Nat} (hF : 6 ≤ F) (hL : 2048 < length k ρ ∧ length k ρ ≤ 16384 ∧ len k ρ = length k ρ ∧ 0 < stride k) (hbd : sbase k ρ + 2 * stride k ≤ 2 ^ 64) :
    Solo h hρ (B + 46) 37 0 (mem0 k d) (fun q => T0 (t := th h (blk h hρ 0) q) F) := by
  refine mid1 h hρ (n := 36) (B := B + 22) hL fun M1 T1 hM1 hT1 => ?_
  refine mid2 h hρ (n := 35) (B := B + 21) hL.2.1 hM1 hT1 fun M2 T2 R hR0 hM2 hT2 => ?_
  refine mid3 h hρ (n := 34) (B := B + 21) hL.2.1 hM2 hT2 fun M3 T3 hM3 hT3 => ?_
  refine mid4 h hρ (n := 33) (B := B + 21) ⟨hL.1, hL.2.1⟩ hM3 hT3 fun M4 T4 b hM4 hT4 => ?_
  have hthr := hM4.thr.2.1
  by_cases hb : hst R (length k ρ) b ≤ 2048
  · exact mid5_flat h hρ (n := 32) (B := B) hL.2.1 hL.2.2.1.symm hR0 hM4 hb hT4 fun htot M5 T5 I V hM5 hT5 => ties_done h hρ (n := 0) (B := B) hF hthr hb htot (by rw [hL.2.2.1]; omega) hM5 hT5
  · exact mid5_cold h hρ (n := 32) (B := B) hL.2.1 hM4 (by omega) hT4 fun M5 T5 hM5 h0 h1 hT5 => exact_done h hρ (n := 17) (B := B) (by omega) hL.2.2.1.symm ⟨hL.1, hL.2.1⟩ hL.2.2.2 hbd hM5 h0 h1 hT5

theorem scores_end : sbase k ρ + 2 * stride k ≤ 2 ^ 64 := by
  have := (h.row57 (th h (blk h hρ 0) 0)).1
  rwa [show rw_ k (th h (blk h hρ 0) 0).1 = ρ from blk_row h hρ 0] at this
end

end Lachesis.TopK
#print axioms Lachesis.TopK.solo_mid
