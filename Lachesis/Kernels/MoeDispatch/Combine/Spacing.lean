import Kernels.MoeDispatch.Combine.End
import Kernels.MoeDispatch.Combine.Pending

/-! # The three potentially blocking stages

Before the CTA barrier only warp one can block on a ballot.
Number the two waits of the barrier separately. -/

namespace Lachesis.Dispatch.Combine
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
    {t : S.Thread} {a : Routes} {allow : Record → Prop} {P : H.Prefix t allow}
    {m m' i i' k k' : Nat}

inductive Stage (t : S.Thread) (C : Calls) (a : Routes) : Nat → Nat → Nat → Prop where
  | vote (hn : active (S:=S) t C) (hw : t.2.2.val/32 = 1) :
      Stage t C a 0 (voteStep (S:=S) t) 1
  | compact (hn : active (S:=S) t C) : Stage t C a 1 (rowsStep (S:=S) t a) 1
  | rows (hn : active (S:=S) t C) : Stage t C a 2 (rowsStep (S:=S) t a) 3

theorem Stage.before (h : Stage (S:=S) t C a m i k) (h' : Stage (S:=S) t C a m' i' k')
    (le : m ≤ m') : i < i' ∨ i = i' ∧ k-1 < k' := by
  by_cases warp : t.2.2.val/32 = 1
  · have := vote_lt_rows (S:=S) t a warp
    cases h <;> cases h' <;> omega
  cases h <;> cases h' <;> omega

theorem Stage.inside (h : Stage (S:=S) t C a m i k) (p : Plan P a) :
    i < endStep (S:=S) t C a := by
  cases h with
  | vote hn hw => exact (p.voted hn hw).1
  | compact hn | rows hn => exact (p.rows hn).1

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Stage.before
