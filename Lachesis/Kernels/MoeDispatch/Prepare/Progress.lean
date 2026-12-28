import Kernels.MoeDispatch.Combine.Pending
import Kernels.MoeDispatch.Launch.Idle
import Kernels.MoeDispatch.Exchange.Record
import Kernels.MoeDispatch.Prepare.Barrier
import Kernels.MoeDispatch.Stage.Barrier

/-! # Progress of local launch rounds

Prepare and staged returns each have one CTA rendezvous. Its position
may differ even among lanes of the same warp. All lanes have entered
the warp rendezvous before any can be stranded there. Once those
waits are excluded, every warp has contributed to the first CTA join.
-/

namespace Lachesis.Dispatch.Stall
open Front Exec

variable {S : Launches} {C : Calls} (σ : Stall S C) {k : Nat} (round : σ.Round k)

include round in
private theorem at_join (t : S.Thread) (here : t.1.val/8 = k)
    (meet : k%6 = 0 ∨ k%6 = 4 ∧ C.direct (t.1.val/48) (t.1.val%8) = false) :
    ∃ i pc v, (σ.runs t)[i]? = some (barrier (S:=S) t 0 pc v) ∧
      σ.H.barIndex t i = 0 ∧ σ.H.Posted t i 0 ∧
      (σ.H.Posted t i 2 ∨ ∃ b, σ.Waiting t b ∧
        σ.X.ev b = .own t (t,i) 1 (.acc ⟨[(S.prog.env t).meet full 0],
          .read .weak (.wait (.reached ((S.prog.env t).peers full))) (v.own 1)⟩)) ∧
      (∀ b, σ.Waiting t b → ∃ a x, σ.X.ev b = .own t (t,i) a x) := by
  obtain ⟨P⟩ := σ.H.of_issued t (fun _ => True)
  have path :
      ∃ i pc v n m rs, P.toTrack.Walk 0 n (S.prog.env t).code.length m [] rs ∧ i+1 < n ∧
        P.recd i = barrier (S := S) t 0 pc v ∧
        (∀ j < i, j < P.cut → ¬σ.H.barAt t j) ∧
        (∀ b, σ.Waiting t b → ∃ a x, σ.X.ev b = .own t (t,i) a x ∧ i < P.cut) := by
    rcases meet with prep|⟨stage,copy⟩
    · obtain ⟨p⟩ := Prepare.trace P (by rw [here,prep])
      refine ⟨Prepare.joinAt (entry t.1.val) t.2.2.val,Site.prepareBarrier,p.meeting,_,_,_,
        p.walk,by omega,?_,fun _ lt cut => Prepare.before p cut lt,fun _ => σ.prepare_pending P p⟩
      apply fun hm => (p.walk.path.record hm).2.2
      simp [Prepare.actions]
    · obtain ⟨p⟩ := Stage.trace P (by rw [here,stage])
      refine ⟨Stage.joinAt (entry t.1.val) t.2.1.val t.2.2.val (C.slots (t.1.val/48)) p.count,
        Site.stageBarrier,p.meeting,_,_,_,p.walk,?_,p.join copy,fun _ lt cut => p.before cut lt,
        fun _ hw => (σ.stage_pending P p hw).2⟩
      simp only [Stage.last,Stage.tailAt,copy,Bool.false_eq_true,ite_false]
      split <;> omega
  obtain ⟨i,pc,v,_,_,_,walk,bound,name,prior,pending⟩ := path
  have recd (cut : i < P.cut) :
      (σ.runs t)[i]? = some (barrier (S:=S) t 0 pc v) :=
    (P.agree i cut).trans (congrArg some name)
  have ord (cut : i < P.cut) : σ.H.barIndex t i = 0 := by
    by_contra! h
    obtain ⟨a,lt,ha,_⟩ := σ.H.barIndex_before t (Nat.pos_of_ne_zero h)
    exact prior a lt (lt.trans cut) ha
  refine ⟨i,pc,v,?_⟩
  have waiting (b) (w : σ.Waiting t b) : ∃ a x, σ.X.ev b = .own t (t,i) a x := by
    obtain ⟨a,x,ev,_⟩ := pending b w
    exact ⟨a,x,ev⟩
  rcases round.peers t here with ⟨q,m,e,ev⟩|⟨b,wait⟩
  · have pa := P.aligned checks_none.guard (σ.accepts P) P.agrees_none
    obtain ⟨j,rfl,_⟩ := σ.H.exit_pos ev
    have last := History.Prefix.exit_lower pa ev walk
    have lt : i < j := by omega
    have cut := lt.trans (pa.seen ev)
    have post (a) : σ.H.Posted t i a := fun {_ _} h => σ.H.earlier ev (.inl lt) h
    exact ⟨recd cut,ord cut,post 0,.inl (post 2),waiting⟩
  obtain ⟨a,x,ev,cut⟩ := pending b wait
  have blocked := σ.bar_wait wait.1 (recd cut) ev
  refine ⟨recd cut,ord cut,σ.before wait.1 ev (.inr ⟨rfl,by rcases blocked with h|⟨h,_⟩ <;> omega⟩),
    ?_,waiting⟩
  rcases blocked with h|⟨_,read⟩
  · exact .inl (σ.before wait.1 ev (.inr ⟨rfl,by omega⟩))
  exact .inr ⟨b,wait,read⟩

include round in
theorem local_progress : k%6 = 1 ∨ k%6 = 5 := by
  obtain ⟨t,here,b,wait⟩ := round.pending
  by_contra no
  have meet : k%6 = 0 ∨ k%6 = 4 ∧ C.direct (t.1.val/48) (t.1.val%8) = false := by
    have := (show t.1.val/8%6 ≠ 2 from fun e => σ.sanitize_pending e wait)
    have := (show t.1.val/8%6 ≠ 3 from fun e => σ.expert_pending e wait)
    by_cases prep : k%6 = 0
    · exact .inl prep
    obtain ⟨P⟩ := σ.H.of_issued t (fun _ => True)
    obtain ⟨p⟩ := Stage.trace P (by omega)
    exact .inr ⟨by omega,(σ.stage_pending P p wait).1⟩
  have yes {u : S.Thread} (same : u.1 = t.1) {b} (wait : σ.Waiting u b) {i v}
      (ev : σ.X.ev b = .own u (u,i) 1 (.acc ⟨[(S.prog.env u).meet full 0],
        .read .weak (.wait (.reached ((S.prog.env u).peers full))) v⟩)) : False := by
    apply σ.meet_answer (round.blocked u (by rw [same,here]) b wait) ev
    intro z h _ _
    obtain ⟨_,_,_,rec,_,posted,_⟩ :=
      σ.at_join round z (by rw [h,same,here]) (by rw [h,same]; exact meet)
    exact posted.barrier rec
  obtain ⟨_,_,_,rec,ord,_,_,pending⟩ := σ.at_join round t here meet
  obtain ⟨a,x,ev⟩ := pending b wait
  rcases σ.bar_wait wait.1 rec ev with rfl|⟨_,read⟩
  · apply σ.bar_answer (round.blocked t here b wait) wait.1 rec ev
    intro u h _
    obtain ⟨_,_,_,record,zero,_,post|⟨c,other,joined⟩,_⟩ :=
      σ.at_join round u (by rw [h,here]) (by rw [h]; exact meet)
    · exact ⟨_,_,_,_,record,post,zero.trans ord.symm⟩
    exact (yes h other joined).elim
  exact yes rfl wait read

end Lachesis.Dispatch.Stall
#print axioms Lachesis.Dispatch.Stall.local_progress
