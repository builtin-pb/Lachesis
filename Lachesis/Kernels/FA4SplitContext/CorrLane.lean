import Kernels.FA4SplitContext.CorrAddress

/-! # Row and column selectors in a group of 128 correction threads -/
namespace Lachesis.FA4SplitContext.Corr
open Front Flow Rows

private def fields (tid : Nat) : Bool :=
  (((tid &&& 120) % 2^32) == bank tid*8) &&
    (((4*tid &&& 28) % 2^32) == col tid) &&
    (((4*tid &&& 508) % 2^64) == 4*(tid%128))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem valid : (List.range 512).all fields = true := by decide +kernel

variable {tid : Nat}

theorem mask (ht : tid < 512) :
    AluOp.apply (.and 32) [tid,120] = bank tid*8 := by
  have := List.all_eq_true.mp valid tid (List.mem_range.mpr ht)
  simp only [fields,Bool.and_eq_true,beq_iff_eq] at this
  exact this.1.1

theorem shr8 (tid : Nat) :
    AluOp.apply (.shr 32 false) [bank tid*8,3] = bank tid := by
  rw [a_shr_div (P:=8) rfl]
  unfold bank
  omega

theorem by4 (ht : tid < 512) :
    AluOp.apply (.shl 32) [tid,2] = 4*tid := by
  rw [a_shl (P:=4) rfl]
  omega

theorem mask28 (ht : tid < 512) :
    AluOp.apply (.and 32) [4*tid,28] = col tid := by
  have := List.all_eq_true.mp valid tid (List.mem_range.mpr ht)
  simp only [fields,Bool.and_eq_true,beq_iff_eq] at this
  exact this.1.2

theorem mask508 (ht : tid < 512) :
    AluOp.apply (.and 64) [4*tid,508] = 4*(tid%128) := by
  have := List.all_eq_true.mp valid tid (List.mem_range.mpr ht)
  simp only [fields,Bool.and_eq_true,beq_iff_eq] at this
  exact this.2

theorem widen {x : Nat} (fit : x < 2^32) :
    AluOp.apply (.cvt 64 32 false) [x] = x := by
  rw [a_cvt]
  omega

theorem head {c : FA4SplitContext.Call} (r : Rows c) :
    AluOp.apply (.cvt 64 32 true) [r.job.h] = r.h :=
  expand _ (r.job.head.trans (by decide))

theorem log_le (x y : Nat) :
    AluOp.apply (.setp .le 64 true) [x,y] = ind (toInt 64 x ≤ toInt 64 y) := by
  simp [AluOp.apply,Cmp.on,Cmp.test,ind]

theorem negative (x y : Nat) :
    AluOp.apply (.setp .lt 32 true) [or32 x y,0] = ind (¬nonneg x y) := by
  rw [a_lts,show toInt 32 0 = 0 by decide]
  by_cases ok : nonneg x y
  · rw [ind_zero (not_not.mpr ok),ind_zero (not_lt_of_ge ok)]
  rw [ind_one ok,ind_one (lt_of_not_ge ok)]

end Lachesis.FA4SplitContext.Corr
