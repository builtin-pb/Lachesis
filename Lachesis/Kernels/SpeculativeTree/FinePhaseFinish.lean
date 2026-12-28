import Kernels.SpeculativeTree.FinePhaseCopy
import Kernels.SpeculativeTree.FinePhaseRun

/-! # One plan per thread, with a common publication in every block -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)

structure Follow (H : History S programs n calls) (t : S.Thread) where
  d : Trace
  fit : d.Fits (calls (t.1.val/3)) t
  lane : H.Route t (d.plan (calls (t.1.val/3)) t).count (d.plan (calls (t.1.val/3)) t).allow
  walk : let x := calls (t.1.val/3)
    lane.toTrack.Walk 0 (d.plan x t).count (S.prog.env t).code.length (lastMeet x t+1) []
      (d.plan x t).events

def leader (t : S.Thread) : S.Thread :=
  ⟨t.1,t.2.1,0,Nat.zero_lt_of_lt t.2.2.isLt⟩

structure Plans (H : History S programs n calls) where
  atThread : ∀ t : S.Thread, t.1.val%3 = 2 → Follow H t
  same : ∀ (t : S.Thread) (ht : t.1.val%3 = 2),
    (atThread t ht).d.y = (atThread (leader t) ht).d.coarse.y

include H

theorem toCoarse (ht : t.1.val%3 = 2) :
    let x := calls (t.1.val/3)
    ∃ d : CoarseStage.Trace, d.Fits x t ∧ Reached H t (coarsePlan d x t) 292 2 (CoarseStage.regs x t) := by
  intro x
  obtain ⟨P⟩ := H.ready t
  obtain ⟨Q⟩ := P.nextPhase (CoarseStage.allow (S:=S) x t)
  obtain ⟨d,hd,w⟩ := CoarseStage.run H ht (Q.start.trans P.start) (CoarseStage.coarseOK H ht)
  refine ⟨d,hd,?_⟩
  have a := P.join Q (xs:=[]) .nil w
  have e : History.Route.extend (fun _ _ => True) 0 (CoarseStage.allow (S:=S) x t) =
      fun _ => CoarseStage.allow (S:=S) x t := by
    funext i; simp [History.Route.extend]
  rw [Nat.zero_add,e] at a
  simpa [Reached,coarsePlan,History.shift] using a

theorem plans : Nonempty (Plans H) := by
  classical
  choose d hd hw using fun t ht => toCoarse H (t:=t) ht
  let value (t : S.Thread) (ht : t.1.val%3 = 2) := (d (leader t) ht).y
  have chooseFollow (t : S.Thread) (ht : t.1.val%3 = 2) :
      ∃ q : Follow H t, q.d.coarse = d t ht ∧ q.d.y = value t ht := by
    have hy := (hd (leader t) ht).word rfl
    have hs := (hd (leader t) ht).scale rfl
    obtain ⟨e,u,R,w⟩ := afterCoarse H ht hy hs (hw t ht)
    exact ⟨⟨⟨d t ht,value t ht,e,u⟩,⟨hd t ht,hy,hs⟩,R,w⟩,rfl,rfl⟩
  choose q hq using chooseFollow
  refine ⟨⟨q,fun t ht => ?_⟩⟩
  rw [(hq t ht).2,(hq (leader t) ht).1]

end Lachesis.SpeculativeTree.Fine
#print axioms Lachesis.SpeculativeTree.Fine.plans
