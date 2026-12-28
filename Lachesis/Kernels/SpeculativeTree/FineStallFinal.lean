import Kernels.SpeculativeTree.FineStallGate
import Kernels.SpeculativeTree.FinePhaseRegular
import Kernels.SpeculativeTree.FinePhaseCount

/-! # Warp zero's longer scan preserves the common CTA barrier count -/

namespace Lachesis.SpeculativeTree.Stall
open Front Fine
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {x : Batch}

def finalBar (x : Batch) (b w m : Nat) := (sends x b w m).isNone

theorem final_schedule (Q : Follow H t) (ht : t.1.val%3 = 2) (ok : Tracked H t Q.lane.cut) :
    let x := calls (t.1.val/3)
    Schedule H t Q.lane.toTrack (lastMeet x t+1) (Q.d.plan x t).count Q.lane.cut
      (finalBar x t.2.1.val (t.2.2.val/32)) := by
  intro x
  refine ⟨?_,⟨_,Q.walk⟩,?_,Q.lane.before,Q.lane.agree,ok.finish,?_⟩
  · rw [Q.lane.start]; rfl
  · intro m hm
    obtain ⟨i,s⟩ := coverage Q.fit hm
    obtain ⟨y,eq⟩ := Q.atSlot s
    refine ⟨i,s.lt,?_⟩
    rw [eq]
    unfold finalBar
    cases sends x t.2.1.val (t.2.2.val/32) m
    · exact ⟨_,y,rfl⟩
    exact ⟨_,_,y,rfl⟩
  have gone : Exited (S.prog.env t) (Q.lane.state (Q.d.plan x t).count) := by
    rw [Exited,Q.walk.here.pc,List.getElem?_eq_none (by omega)]
  exact ok.boundary (g:=Q.lane.gate Q.walk)
    (Q.lane.scheduled Q.walk (Q.regular ht) (fun _ => True)) gone Q.lane.before

private theorem count_final (x : Batch) (b w m : Nat) :
    ticks (finalBar x b w) m = countBars x b w m := by
  induction m with
  | zero => simp [ticks,countBars]
  | succ m ih =>
    rw [ticks,ih,count_step]
    unfold finalBar
    cases sends x b w m <;> rfl

theorem final_together (x : Batch) (b : Nat) (last : Nat → Nat)
    (form : ∀ w, last w =
      if CoarseStage.crossing x b = none then 2
      else if index x b = x.vocab then (if w = 0 then 32 else 22)+6
      else (if w = 0 then 32 else 22)+4)
    (v w i : Nat) (hi : i < last v + 1) :
    ticks (finalBar x b v) i < ticks (finalBar x b w) (last w+1) := by
  refine (ticks_mono _ (show i ≤ last v from Nat.le_of_lt_succ hi)).trans_lt ?_
  rw [count_final,count_final,form v,form w]
  by_cases none : CoarseStage.crossing x b = Option.none
  · simp [countBars,none]
  by_cases hv : v = 0 <;> by_cases hw : w = 0 <;> by_cases miss : index x b = x.vocab <;>
    simp [countBars,none,hv,hw,miss]

end Lachesis.SpeculativeTree.Stall
