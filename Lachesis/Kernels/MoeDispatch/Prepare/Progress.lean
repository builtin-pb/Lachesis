import Kernels.MoeDispatch.Combine.Pending
import Kernels.MoeDispatch.Launch.Idle
import Kernels.MoeDispatch.Exchange.Record
import Kernels.MoeDispatch.Prepare.Barrier

/-! # Progress of local launch rounds

In the prepare CTA all eight lanes meet once. Before any lane can be
stranded at the warp rendezvous all eight have entered it. Once those
waits are excluded the same argument applies to the CTA arrivals.
The other three local grids have no blocking records.
-/

namespace Lachesis.Dispatch.Stall
open Front Exec

variable {S : Launches} {C : Calls} (σ : Stall S C) {k : Nat} (round : σ.Round k)
    (prepare : k%6 = 0)

include round prepare in
private theorem prepared (t : S.Thread) (here : t.1.val/8 = k) :
    let i := Prepare.joinAt (entry t.1.val) t.2.2.val
    ∃ v, (σ.runs t)[i]? = some (barrier (S:=S) t 0 Site.prepareBarrier v) ∧
      σ.H.barIndex t i = 0 ∧ σ.H.Posted t i 0 ∧
      (σ.H.Posted t i 2 ∨ ∃ b, σ.Waiting t b ∧
        σ.X.ev b = .own t (t,i) 1 (.acc ⟨[(S.prog.env t).meet full 0],
          .read .weak (.wait (.reached ((S.prog.env t).peers full))) (v.own 1)⟩)) := by
  intro i
  obtain ⟨P⟩ := σ.H.of_issued t (fun _ => True)
  obtain ⟨p⟩ := Prepare.trace P (by rw [here,prepare])
  have recd (cut : i < P.cut) :
      (σ.runs t)[i]? = some (barrier (S:=S) t 0 Site.prepareBarrier p.meeting) := by
    have name := (p.walk.path.record
      (k := i) (r := barrier (S:=S) t 0 Site.prepareBarrier p.meeting)
      (by simp [i,Prepare.actions])).2.2
    exact (P.agree i cut).trans (congrArg some name)
  have ord (cut : i < P.cut) : σ.H.barIndex t i = 0 := by
    by_contra! h
    obtain ⟨a,lt,ha,_⟩ := σ.H.barIndex_before t (Nat.pos_of_ne_zero h)
    exact Prepare.before p (lt.trans cut) lt ha
  rcases round.peers t here with ⟨q,m,e,ev⟩|⟨b,wait⟩
  · have pa := P.aligned checks_none (σ.accepts P) P.agrees_none
    obtain ⟨j,rfl,_⟩ := σ.H.exit_pos ev
    have last := History.Prefix.exit_lower pa ev p.walk
    have lt : i < j := by dsimp [i]; omega
    have cut := lt.trans (pa.seen ev)
    have post (a) : σ.H.Posted t i a := fun {_ _} h => σ.H.earlier ev (.inl lt) h
    exact ⟨_,recd cut,ord cut,post 0,.inl (post 2)⟩
  obtain ⟨a,x,ev,cut⟩ := σ.prepare_pending P p wait
  have blocked := σ.bar_wait wait.1 (recd cut) ev
  refine ⟨_,recd cut,ord cut,σ.before wait.1 ev (.inr ⟨rfl,by rcases blocked with h|⟨h,_⟩ <;> omega⟩),?_⟩
  rcases blocked with h|⟨_,read⟩
  · exact .inl (σ.before wait.1 ev (.inr ⟨rfl,by omega⟩))
  exact .inr ⟨b,wait,read⟩

include round prepare in
private theorem prepare_progress : False := by
  have yes {t : S.Thread} (here : t.1.val/8 = k) {b} (wait : σ.Waiting t b) {i v}
      (ev : σ.X.ev b = .own t (t,i) 1 (.acc ⟨[(S.prog.env t).meet full 0],
        .read .weak (.wait (.reached ((S.prog.env t).peers full))) v⟩)) : False := by
    apply σ.meet_answer (round.blocked t here b wait) ev
    intro u h _ _
    obtain ⟨_,rec,_,posted,_⟩ := σ.prepared round prepare u (by rw [h,here])
    exact posted.barrier rec
  obtain ⟨t,here,b,wait⟩ := round.pending
  obtain ⟨P⟩ := σ.H.of_issued t (fun _ => True)
  obtain ⟨p⟩ := Prepare.trace P (by rw [here,prepare])
  obtain ⟨a,x,ev,_⟩ := σ.prepare_pending P p wait
  obtain ⟨_,rec,ord,_⟩ := σ.prepared round prepare t here
  rcases σ.bar_wait wait.1 rec ev with rfl|⟨_,read⟩
  · apply σ.bar_answer (round.blocked t here b wait) wait.1 rec ev
    intro u h _
    have hu : u.1.val/8 = k := by rw [h,here]
    obtain ⟨_,record,zero,_,post|⟨c,pending,meet⟩⟩ := σ.prepared round prepare u hu
    · exact ⟨_,_,_,_,record,post,zero.trans ord.symm⟩
    exact (yes hu pending meet).elim
  exact yes here wait read

include round in
theorem local_progress : k%6 = 1 ∨ k%6 = 5 := by
  obtain ⟨t,h,_,w⟩ := round.pending
  by_cases p : k%6 = 0
  · exact (σ.prepare_progress round p).elim
  have := (show t.1.val/8%6 ≠ 2 from fun e => σ.sanitize_pending e w)
  have := (show t.1.val/8%6 ≠ 3 from fun e => σ.expert_pending e w)
  have := (show t.1.val/8%6 ≠ 4 from fun e => σ.stage_pending e w)
  omega

end Lachesis.Dispatch.Stall
#print axioms Lachesis.Dispatch.Stall.local_progress
