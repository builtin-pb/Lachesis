import Kernels.SpeculativeTree.FineClamp
import Kernels.SpeculativeTree.FineSweep

/-! # PC 292–390. Enter the selected chunk or jump to the last barrier. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open FinalShared (read scalarName)
open CoarseStage (crossing)

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {j c y : Nat} {x : Batch}

def SelectedWord (x : Batch) (t : S.Thread) (allow : Record → Prop) : Prop :=
  ∀ v, allow (read (S:=S) t (scalarName 2) 0 v) ↔
    v = .num ((crossing x t.2.1.val).getD (2^32-1))

structure FrontReads (x : Batch) (t : S.Thread) (c y : Nat) (allow : Record → Prop) : Prop where
  selected : SelectedWord (S:=S) x t allow
  params : ∀ p v, allow (argumentRead (S:=S) t.1 p 0 p.size (.num v))
  vector : VectorReads (S:=S) x t c allow
  scalar : ScalarReads (S:=S) x t c y allow
  reduce : ReduceReads (S:=S) x t c allow

def frontSteps (x : Batch) (t : S.Thread) (c : Nat) :=
  16 + cost x t.2.1.val c t.2.2.val + 38 + reduceSteps t

def frontEvents (x : Batch) (t : S.Thread) (c y j : Nat) (d : Reduction) :=
  let k := j+16+cost x t.2.1.val c t.2.2.val
  opening x t j ++ vectorEvents x t c (j+16) ++ scalarEvents x t c y k ++ d.events x t c (k+38)

include H
set_option maxHeartbeats 600000

theorem sentinel (ht : t.1.val%3 = 2) (hc : crossing (calls (t.1.val/3)) t.2.1.val = none)
    (ok : SelectedWord (S:=S) (calls (t.1.val/3)) t allow)
    (p : T.Walk j j 292 2 (CoarseStage.regs (calls (t.1.val/3)) t) []) :
    let x := calls (t.1.val/3)
    T.Walk j (j+7) 661 2 (lastRegs x t) (opening x t j) := by
  have q := start H ht ok p
  dsimp only at q
  rw [hc] at q
  exact q

theorem front (ht : t.1.val%3 = 2) (hc : crossing (calls (t.1.val/3)) t.2.1.val = some c)
    (hy : y < 2^32) (ok : FrontReads (S:=S) (calls (t.1.val/3)) t c y allow)
    (p : T.Walk j j 292 2 (CoarseStage.regs (calls (t.1.val/3)) t) []) :
    let x := calls (t.1.val/3)
    ∃ d : Reduction, T.Walk j (j+frontSteps x t c) 390 8 (at390 x t c y)
      (frontEvents x t c y j d) := by
  intro x
  have q := start H ht ok.selected p
  dsimp only at q
  rw [hc] at q
  have q : T.Walk j (j+7) 299 2 (selected x t c) (opening x t j) := q
  have h := CoarseStage.crossing_lt hc
  have q := q.join (address H ht h q.resume)
  have q := q.join (vector H ht h ok.vector ok.params q.resume)
  have q := q.join (local_words H ht h hy ok.scalar q.resume)
  obtain ⟨d,r⟩ := leaders H ht q.resume ok.reduce
  refine ⟨d,?_⟩
  unfold frontSteps
  rw [←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc]
  have q := q.join r
  rw [List.append_nil] at q
  exact q

end Lachesis.SpeculativeTree.Fine
