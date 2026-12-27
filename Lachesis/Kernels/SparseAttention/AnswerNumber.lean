import Kernels.SparseAttention.AnswerOrdinal
import Kernels.SparseAttention.BankPassed

namespace Lachesis.SparseAttention.CLC.Clock
open Front Progress Shield

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {i n p : Nat} {op : MbOp} {C : Clock H H.start}

private theorem count (xs : List MbOp) :
    (xs.filter clc).countP response = xs.countP response := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filter_cons,List.countP_cons]
    split
    · rw [List.countP_cons,ih]
    · rename_i h
      have hr : response a = false := by
        cases a with
        | arrive => rfl
        | wait o n =>
          have hl : ¬229624 ≤ o := fun e => h (by simp [clc,MbOp.offset,e])
          simp [response,show o ≠ 229624 by omega]
      simp [ih,hr]

theorem Site.number (h : C.Site t i) (hr : Reader t)
    (tick : H.AtTick t i op) (high : 229624 ≤ op.offset) :
    Numbered t ((C.now t i + 2)/7) op := by
  obtain ⟨ts,m,a,next,x,path,_,_,ha⟩ := tick
  have course := (Bank.clock H).course t
  obtain ⟨rest,eq,front,_⟩ := course.ticks path
  have hd := front a next rfl op ha
  cases rest with
  | nil => contradiction
  | cons b bs =>
    obtain rfl : b = op := Option.some.inj hd
    rw [project,work] at eq
    have rows := congrArg (List.filter clc) eq
    rw [List.filter_append,List.filter_cons_of_pos (show clc b = true by simp [clc,high])] at rows
    have numbered := numbering hr rows

    rw [Nat.zero_add,count,← past_count (i := 0) course path,h.heard] at numbered
    · exact numbered
    · intro j r hj
      rw [Nat.zero_add]
      rw [List.getElem?_take] at hj
      split at hj <;> first | exact hj | contradiction

theorem Hit.number (h : C.Hit t i n p) (tick : H.AtTick t i op) (high : 229624 ≤ op.offset) :
    Numbered t (if 5 ≤ p then n+1 else n) op := by
  obtain ⟨_,_,hm⟩ := h.rec_
  have hr : Reader t := by
    cases hm <;> first | assumption | (unfold Reader wp ln; omega)
  have e : (C.now t i + 2)/7 = if 5 ≤ p then n+1 else n := by
    have := h.low
    have := h.high
    cases hm <;> norm_num <;> first | omega | (have := h.last (by decide); omega)
  rw [← e]
  exact h.toSite.number hr tick high

end Lachesis.SparseAttention.CLC.Clock

