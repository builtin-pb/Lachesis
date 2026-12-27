import Kernels.MoeDispatch.Combine.End
import Kernels.MoeDispatch.Combine.Pending

/-! # The five potentially blocking stages

Number the two waits of each CTA barrier separately. The ballot is
between them only for warp zero. Thread order strictly respects these
numbers wherever both stages are present. -/

namespace Lachesis.Dispatch.Combine
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
    {t : S.Thread} {a : Routes} {allow : Record → Prop} {P : H.Prefix t allow}
    {m m' i i' k k' : Nat}

inductive Stage (t : S.Thread) (C : Calls) (a : Routes) : Nat → Nat → Nat → Prop where
  | start : Stage t C a 0 (barStep (S:=S) t) 1
  | initial : Stage t C a 1 (barStep (S:=S) t) 3
  | vote (hn : active (S:=S) t C) (hw : t.2.2.val < 32) :
      Stage t C a 2 (voteStep (S:=S) t) 1
  | compact (hn : active (S:=S) t C) : Stage t C a 3 (rowsStep (S:=S) t a) 1
  | rows (hn : active (S:=S) t C) : Stage t C a 4 (rowsStep (S:=S) t a) 3

theorem initial_lt_vote (t : S.Thread) : barStep (S:=S) t < voteStep (S:=S) t := by
  unfold voteStep afterIndex
  split <;> omega

theorem Stage.before (h : Stage (S:=S) t C a m i k) (h' : Stage (S:=S) t C a m' i' k')
    (le : m ≤ m') : i < i' ∨ i = i' ∧ k-1 < k' := by
  have := initial_lt_vote (S:=S) t
  have := initial_lt_rows (S:=S) t a
  by_cases warp : t.2.2.val < 32
  · have := vote_lt_rows (S:=S) t a warp
    cases h <;> cases h' <;> omega
  cases h <;> cases h' <;> omega

theorem Stage.inside (h : Stage (S:=S) t C a m i k) (p : Plan P a) :
    i < endStep (S:=S) t C a := by
  cases h with
  | start | initial => exact p.first.1
  | vote hn hw => exact (p.voted hn hw).1
  | compact hn | rows hn => exact (p.second hn).1

theorem Plan.row_ordinal (p : Plan P a) (hn : active (S:=S) t C)
    (cut : rowsStep (S:=S) t a < P.cut) :
    H.barIndex t (rowsStep (S:=S) t a) = 1 := by
  have lt := initial_lt_rows (S:=S) t a
  have first : H.barAt t (barStep (S:=S) t) :=
    ⟨_,_,_,(P.agree _ (lt.trans cut)).trans (congrArg some p.first.2)⟩
  have pos := H.barIndex_lt t first lt
  have zero := p.initial_zero (lt.trans cut)
  by_contra! bad
  obtain ⟨i,hi,arr,eq⟩ := H.barIndex_before t
    (show 1 < H.barIndex t (rowsStep (S:=S) t a) by omega)
  rw [p.before_rows hn (hi.trans cut) hi arr,zero] at eq
  contradiction

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Stage.before
