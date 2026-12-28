import Kernels.FA4SplitContext.Spec

/-! # One division for all the pieces

Normalize by the exact mass of the whole row. W denotes the reconstructed
mass in these units. A numerator estimate for x * W includes the rounding
in the computation of x, but avoids estimating x by first dividing through
a separate approximate mass for each piece. The final BF16 conversion
is the only step that pays a floor in output units.
-/

namespace Lachesis.FA4SplitContext
namespace Error

variable {B κ d W M A O x y L l : ℝ}

/-- A common relative error budget for the sum and the log-sum. -/
noncomputable def mass (B κ : ℝ) := (320 + 15 * B + 108 * κ) / 2^24

/-- The probability conversion, the product sums, and the final combination
in FP32. The second BF16 conversion is charged separately. -/
noncomputable def numerator (B κ d : ℝ) := (65536 + 4096 + 47 * B + 111 * κ + 3*d) / 2^24

private theorem scale (hB : B ≤ 1024) (hk : κ ≤ 1024)
    (hw : |W-1| ≤ mass B κ) : 1 ≤ 1.008 * W := by
  unfold mass at hw
  linarith only [hB,hk,(abs_le.mp hw).1]

theorem log_sum (hB : 0 ≤ B) (hu : B ≤ 1024) (hk : 0 ≤ κ) (hv : κ ≤ 1024)
    (hw : |W-1| ≤ mass B κ)
    (hl : |l - (L + Real.log W)| ≤ (180 + 2*κ + 3*|L|) / 2^24) :
    |l - L| ≤ 1/2^15 + B/2^20 + 7*κ/2^20 + |L|/2^22 := by
  have sw := scale hu hv hw
  have wp : 0 < W := by linarith
  have hm : 0 ≤ mass B κ := (abs_nonneg _).trans hw
  have gap : |Real.log W| ≤ 1.008 * mass B κ := by
    apply abs_le.mpr
    constructor
    · have lo := Real.log_le_sub_one_of_pos (inv_pos.mpr wp)
      rw [Real.log_inv, inv_eq_one_div] at lo
      have inv : 1/W ≤ 1 + 1.008 * mass B κ := by
        rw [div_le_iff₀ wp]
        linarith only [(abs_le.mp hw).1,mul_le_mul_of_nonneg_left sw hm]
      linarith only [lo,inv]
    · linarith only [Real.log_le_sub_one_of_pos wp,(abs_le.mp hw).2,hm]
  refine (abs_sub_le l (L + Real.log W) L).trans ?_
  rw [add_sub_cancel_left]
  unfold mass at gap
  linarith only [hl,gap,hk,hB,abs_nonneg L]

set_option maxHeartbeats 1000000 in
theorem ratio (hB : 0 ≤ B) (hu : B ≤ 1024) (hk : 0 ≤ κ) (hv : κ ≤ 1024)
    (hd : d ≤ 9) (hm : 0 ≤ M) (ha : |O| ≤ A)
    (hw : |W-1| ≤ mass B κ)
    (hn : |x * W - O| ≤ numerator B κ d * A + 2.8 * B / 2^24 * M)
    (hy : |y-x| ≤ max (|x|/2^8) (1/2^134)) :
    |y-O| ≤ (17/2^11 + B/2^18 + 7*κ/2^19 + d/2^23)*A + 3*B/2^24*M + 1/2^134 := by
  have a := (abs_nonneg _).trans ha
  have sw := scale hu hv hw
  have wp : 0 < W := by linarith
  have move : |O * (1-W)| ≤ A * mass B κ := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul ha hw (abs_nonneg _) a
  have unscaled : |x-O| * W ≤
      (numerator B κ d + mass B κ) * A + 2.8*B/2^24*M := by
    rw [← abs_of_pos wp, ← abs_mul, show (x-O)*W = (x*W-O) + O*(1-W) by ring]
    exact (abs_add_le _ _).trans (by linarith only [move,hn])
  have round : |y-x| ≤ (|x-O| + A)/2^8 + 1/2^134 := by
    have xpos := abs_sub_abs_le_abs_sub x O
    exact hy.trans (max_le (by linarith only [xpos,ha]) (by linarith only [a,abs_nonneg (x-O)]))
  have bump := mul_le_mul_of_nonneg_left sw (abs_nonneg (x-O))
  unfold numerator mass at unscaled
  refine (abs_sub_le y x O).trans ?_
  linarith only [round,unscaled,bump,mul_nonneg hB hm,a,mul_nonneg hk a,
    mul_nonneg hB a, mul_le_mul_of_nonneg_right hd a]

end Error
end Lachesis.FA4SplitContext
