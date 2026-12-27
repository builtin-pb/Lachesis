import Kernels.SparseAttention.MemoryUse

/-! # Counting issues in the traces of completed rows

Silent steps in Positions.gap issue nothing. An actual instruction's
prior mark is the mark in the trace whenever no other mark can
intervene. This identifies the rank independently of the witness
used for the safety classification. -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j l m n u v : Nat} {a b : MbOp} {S : Cursor}
    {xs : List Tree.Item} {pos : Nat → Nat} {r : Rec}

def Dry (r : Rec) := ∀ c a, ¬Bank.Tag c a r

structure Span (H : History k d) (t : Thread k) (i : Nat) (a : MbOp) (n : Nat) : Prop where
  start : ∃ j < i, H.AtTick t j a ∧
    (∀ l, j < l → l < i → ∃ r, (H.runs t)[l]? = some r ∧ Dry r) ∧
    (((H.runs t).take i).drop (j+1)).countP Cursor.isIssue = n

namespace Span

theorem recover (clock : Bank.Clock H) (span : Span H t i a n)
    (prior : Prior H t i S) (ca : Bank.Cell a.offset)
    (mark : S.mark = some b) (cb : Bank.Cell b.offset) :
    a = b ∧ S.issues = n := by
  obtain ⟨j,ji,hj,clear,count⟩ := span.start
  obtain ⟨l,li,atL,ordinal,_,place⟩ := prior b mark
  rcases lt_trichotomy l j with before|rfl|after
  · have := clock.before atL cb before
    have := clock.before hj ca ji
    have := place cb
    omega
  · exact ⟨clock.same hj atL ca cb,ordinal.trans count⟩
  · obtain ⟨_,hr,dry⟩ := clear l after li
    obtain ⟨_,hx,tag,_⟩ := clock.tag atL
    cases hr.symm.trans hx
    exact (dry _ _ tag).elim

theorem advance (s : Span H t i a n)
    (hr : (H.runs t)[i]? = some r) (dry : Dry r)
    (yes : n + (Cursor.isIssue r).toNat = m) : Span H t (i+1) a m := by
  obtain ⟨j,ji,hj,clear,count⟩ := s.start
  refine ⟨j,by omega,hj,?_,?_⟩
  · intro l lo hi
    rcases Nat.lt_or_ge l i with h|h
    · exact clear l lo h
    obtain rfl : l = i := by omega
    exact ⟨_,hr,dry⟩
  · have len : j+1 ≤ ((H.runs t).take i).length := by
      rw [List.length_take]
      have := (List.getElem?_eq_some_iff.mp hr).1
      omega
    rw [List.take_add_one,hr,List.drop_append_of_le_length len,List.countP_append,count]
    cases h : Cursor.isIssue r <;> simp [h] at yes ⊢ <;> exact yes

theorem initial (tick : H.AtTick t i a) : Span H t (i+1) a 0 := by
  refine ⟨i,by omega,tick,by intros;omega,?_⟩
  rw [List.drop_eq_nil_of_le (by rw [List.length_take];omega)]
  rfl

theorem move (s : Span H t (pos i+1) a n) (placed : Tree.Positions (H.runs t) xs pos)
    (bound : i+1 < xs.length) : Span H t (pos (i+1)) a n := by
  have aux : ∀ j, pos i + 1 ≤ j → j ≤ pos (i+1) → Span H t j a n := by
    intro j le
    induction j,le using Nat.le_induction with
    | base => exact fun _ => s
    | succ j h ih =>
      intro upper
      refine (ih (by omega)).advance (placed.gap i bound j h upper) ?_ rfl
      intro c a tag
      have := tag.visible
      simp [Bank.Touch] at this
  exact aux _ (placed.mono (Nat.lt_succ_self _)) le_rfl

end Span
end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Span.recover
