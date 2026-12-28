import Kernels.TopK.GT0
import Kernels.TopK.GT1
import Kernels.TopK.GT2
import Kernels.TopK.GT3

/-! # What the model's rounding gives for every score: by running it on all 65,536 -/

namespace Lachesis.TopK
open Front Lachesis.Float

/-- **The model rounds a score that is no NaN to its half.** -/
theorem half_eq {x : Nat} (hx : x < 65536) (hn : x % 32768 ≤ 32640) : half (x * 65536) = some (hs x) := by
  have : hsOk x = true := by
    have : x / 4096 < 16 := by omega
    have h1 : x / 4096 * 4096 ≤ x ∧ x < x / 4096 * 4096 + 2 ^ 12 := by omega
    generalize x / 4096 = c at *
    interval_cases c
    · exact allB_all hs_0 x h1.1 h1.2
    · exact allB_all hs_1 x h1.1 h1.2
    · exact allB_all hs_2 x h1.1 h1.2
    · exact allB_all hs_3 x h1.1 h1.2
    · exact allB_all hs_4 x h1.1 h1.2
    · exact allB_all hs_5 x h1.1 h1.2
    · exact allB_all hs_6 x h1.1 h1.2
    · exact allB_all hs_7 x h1.1 h1.2
    · exact allB_all hs_8 x h1.1 h1.2
    · exact allB_all hs_9 x h1.1 h1.2
    · exact allB_all hs_10 x h1.1 h1.2
    · exact allB_all hs_11 x h1.1 h1.2
    · exact allB_all hs_12 x h1.1 h1.2
    · exact allB_all hs_13 x h1.1 h1.2
    · exact allB_all hs_14 x h1.1 h1.2
    · exact allB_all hs_15 x h1.1 h1.2
  unfold hsOk at this
  rw [Bool.or_eq_true, decide_eq_true_eq] at this
  have := this.resolve_left (by omega)
  split at this
  · rename_i h e; rw [e, beq_iff_eq.1 this]
  · cases this
theorem ng_all {x : Nat} (hx : x < 65536) : ngOk x = true := by
    have : x / 4096 < 16 := by omega
    have h1 : x / 4096 * 4096 ≤ x ∧ x < x / 4096 * 4096 + 2 ^ 12 := by omega
    generalize x / 4096 = c at *
    interval_cases c
    · exact allB_all ng_0 x h1.1 h1.2
    · exact allB_all ng_1 x h1.1 h1.2
    · exact allB_all ng_2 x h1.1 h1.2
    · exact allB_all ng_3 x h1.1 h1.2
    · exact allB_all ng_4 x h1.1 h1.2
    · exact allB_all ng_5 x h1.1 h1.2
    · exact allB_all ng_6 x h1.1 h1.2
    · exact allB_all ng_7 x h1.1 h1.2
    · exact allB_all ng_8 x h1.1 h1.2
    · exact allB_all ng_9 x h1.1 h1.2
    · exact allB_all ng_10 x h1.1 h1.2
    · exact allB_all ng_11 x h1.1 h1.2
    · exact allB_all ng_12 x h1.1 h1.2
    · exact allB_all ng_13 x h1.1 h1.2
    · exact allB_all ng_14 x h1.1 h1.2
    · exact allB_all ng_15 x h1.1 h1.2
end Lachesis.TopK
#print axioms Lachesis.TopK.half_eq
