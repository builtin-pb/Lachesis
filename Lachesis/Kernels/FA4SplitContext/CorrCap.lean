import Kernels.FA4SplitContext.CorrRemaining

/-! # F5251 and F5880, two clips of the 64-bit difference to a half tile -/

namespace Lachesis.FA4SplitContext.Corr
open Flow

def cap (x : Nat) :=
  (AluOp.min 64 true).apply [(AluOp.max 64 true).apply [x,0],128]

def raised (x : Nat) :=
  (18446744073709551488+(AluOp.max 64 true).apply [x,128])%2^64

def capNext (x : Nat) := (AluOp.min 64 false).apply [raised x,128]

def clip (stage x : Nat) := if stage=0 then cap x else capNext x

set_option maxHeartbeats 450000

theorem clip0 (x : Nat) :
    cap x ≤ 128 ∧ (0 < cap x → (cap x : Int) ≤ toInt 64 x) := by
  have high : (AluOp.max 64 true).apply [x,0] =
      if toInt 64 x < 0 then 0 else x%2^64 := by
    change (if decide (toInt 64 x < toInt 64 0) then 0 % 2^64 else x%2^64) = _
    simp only [show toInt 64 0 = 0 by decide,decide_eq_true_eq]
    rfl
  have low (v : Nat) : (AluOp.min 64 true).apply [v,128] =
      if 128 < toInt 64 v then 128 else v%2^64 := by
    change (if decide (toInt 64 128 < toInt 64 v) then 128%2^64 else v%2^64) = _
    simp only [show toInt 64 128 = 128 by decide,decide_eq_true_eq]
    rfl
  rw [cap,high,low]
  by_cases neg : toInt 64 x < 0
  · rw [if_pos neg]
    have : toInt 64 0 = 0 := by decide
    simp [this]
  rw [if_neg neg]
  rw [show toInt 64 (x%2^64) = toInt 64 x by unfold toInt; rw [Nat.mod_mod]]
  split <;> unfold toInt at * <;> split <;> omega

theorem clip128 (x : Nat) :
    capNext x ≤ 128 ∧ (0 < capNext x → (capNext x : Int)+128 ≤ toInt 64 x) := by
  have high : (AluOp.max 64 true).apply [x,128] =
      if toInt 64 x < 128 then 128 else x%2^64 := by
    change (if decide (toInt 64 x < toInt 64 128) then 128%2^64 else x%2^64) = _
    simp only [show toInt 64 128 = 128 by decide,decide_eq_true_eq]
    rfl
  rw [capNext,a_min (show raised x < 2^64 from Nat.mod_lt _ (by decide)) (by decide)]
  rw [raised,high]
  split
  · omega
  unfold toInt at *
  split <;> omega

theorem clip_count (stage x : Nat) : clip stage x ≤ 128 := by
  unfold clip
  split
  · exact (clip0 x).1
  exact (clip128 x).1

end Lachesis.FA4SplitContext.Corr
