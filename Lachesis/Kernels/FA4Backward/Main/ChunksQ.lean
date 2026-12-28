import Kernels.FA4Backward.Main.ChunksQ0

/-! # All eight issues in a dQ half

The fifth has no low-half additions. The remaining non-initial
instructions differ only in the displacements and numbers of their
temporary registers. Specialize the two trips before comparing the packed
descriptors so that the negative displacements reduce on closed words. -/

namespace Lachesis.Backward.Main.Chunks
open Front Setup Script Lachesis.Flow

set_option maxHeartbeats 2500000
set_option maxRecDepth 32768

variable {S : Launches} {D : Setup S} {t : S.Thread} {b : Regs} {v q i loop : Nat}

private theorem dq_fifth (h : Active D t) (he : block t%2 = 0)
    (hl : loop < 2) (hq : q < 2)
    (hb : Live (874+159*loop) b) (args : Keeps b (dqArgs loop q)) :
    Span t (dqPc loop 4) (dqPc loop 5) v v b b 1 (dqIssue D t loop q 4) := by
  interval_cases loop <;> interval_cases q
  all_goals
    refine Span.pick h rfl rfl rfl rfl (by decide)
      (elect_keep hb (by decide) (by decide) (by decide)) ?_
    intro n m log f done cont
    refine expose hb args ?_
    iterate 7 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine h.dq_mma (i:=4) (w:=1) (acc:=true) he hq (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro _ _
    exact Go.sel (restore hb args 7 rfl rfl) (cont _)

theorem dq_step (h : Active D t) (he : block t%2 = 0)
    (hl : loop < 2) (hq : q < 2) (hi : i < 8)
    (hb : Live (874+159*loop) b) (args : Keeps b (dqArgs loop q)) :
    Span t (dqPc loop i) (dqPc loop (i+1)) v v b b 1 (dqIssue D t loop q i) := by
  by_cases e : i = 0
  · subst i; exact dq_first h he hl hq hb args
  by_cases e' : i = 4
  · subst i; exact dq_fifth h he hl hq hb args
  have indices : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases loop <;> interval_cases q
  all_goals
    refine Span.pick h rfl rfl rfl rfl (by decide)
      (elect_keep hb (by decide) (by decide) (by decide)) ?_
    intro n m log f done cont
    refine expose hb args ?_
    iterate 9 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine h.dq_mma (w:=1) (acc:=true) he hq hi
      rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro _ _
    exact Go.sel (restore hb args 9 rfl rfl) (cont _)

def dq (D : Setup S) (t : S.Thread) (loop q : Nat) :=
  (List.range 8).flatMap (dqIssue D t loop q)

theorem half (h : Active D t) (he : block t%2 = 0)
    (hl : loop < 2) (hq : q < 2)
    (hb : Live (874+159*loop) b) (args : Keeps b (dqArgs loop q)) :
    Span t (dqPc loop 0) (dqPc loop 8) v v b b 8 (dq D t loop q) := by
  have part (j : Nat) (hj : j < 8) :
      Span t (dqPc loop j) (dqPc loop (j+1)) v v b b 1 (dqIssue D t loop q j) :=
    dq_step (v:=v) h he hl hq hj hb args
  have mono (j : Nat) : dqPc loop j ≤ dqPc loop (j+1) := by unfold dqPc; split_ifs <;> omega
  suffices ∀ k ≤ 8, Span t (dqPc loop 0) (dqPc loop k) v v b b k
      ((List.range k).flatMap (dqIssue D t loop q)) from @this 8 (by decide)
  intro k
  induction k with
  | zero =>
    intro _ n m log f done cont
    rw [Nat.sub_self]
    exact cont _
  | succ k ih =>
    intro hk
    have ord : dqPc loop 0 ≤ dqPc loop k := by unfold dqPc; split_ifs <;> omega
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    intro n m log f done cont
    exact Span.thenDo (@ih (by omega)) (@part k hk) ord (mono k) cont

end Lachesis.Backward.Main.Chunks
