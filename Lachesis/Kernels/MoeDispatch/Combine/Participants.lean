import Kernels.MoeDispatch.Combine.Aligned
import Kernels.MoeDispatch.Combine.Answer
import Kernels.MoeDispatch.Meet.Lanes
import Kernels.MoeDispatch.Meet.Compare

/-! # The first warp has supplied all votes before publishing

A count or pointer can be written while some other warps are still
before the ballot. Its writer has nevertheless returned from its own
rendezvous, enough for recovering every ballot operand. -/

namespace Lachesis.Dispatch.Combine
open Front Exec Warp Lachesis.Flow

variable {S : Launches} {C : Calls} {H : History S C} {route : Router}
    {R : Replay H route} {t : S.Thread} {i k o n z : Nat}
    {name : String} {e : H.E} {x : Ev Location}

private theorem full_warp (H : History S C) (hc : t.1.val/8%6 = 5)
    (hw : t.2.2.val < 32) : (S.prog.env t).peers full = 32 := by
  have size : S.launches[t.1].ℓ.nthreads = 256 := by
    rw [H.contract.call,hc]
    simp only [Calls.run,KLaunch.nthreads,PTX.vol,Nat.mul_one]
    rfl
  rw [Env.peers_full,List.filter_eq_self.mpr]
  · rfl
  intro q _
  rw [History.lane_launched]
  have := q.isLt
  omega

theorem Deposit.votes (R : Replay H route) (ready : H.Ready)
    (hc : t.1.val/8%6 = 5) (hn : active (S:=S) t C)
    (d : Deposit (S:=S) t C (forThread (S:=S) route t) i name o n z)
    (ev : H.X.ev e = .own t (t,i) k x) :
    Votes (forThread (S:=S) route t) (R.path t hc).data.vote := by
  let p := R.path t hc
  have warp := d.lane
  have lt : voteStep (S:=S) t < i := by
    cases d with
    | count => unfold voteStep countStep countStart; omega
    | ptr => unfold voteStep sourceStep publishStart countDone countStart; split <;> omega
  have vote := ((R.view t).agree _ (lt.trans ((R.aligned ready hc).seen ev))).trans
    (congrArg some (p.voted hn warp).2)
  have here : ownAt H.runs t (voteStep (S:=S) t) 0 0 =
      some (.meet ((S.prog.env t).meet full 1)
        ⟨Site.combineVote,ind ((forThread (S:=S) route t).active t.2.2.val)⟩ p.data.vote.ins) := by
    rw [ownAt,vote]; rfl
  obtain ⟨w,wait⟩ := H.earlier ev (.inl lt) (n:=1) (j:=0)
    (z:=.acc ⟨[(S.prog.env t).meet full 1],.read .weak (.wait (.reached 32)) (p.data.vote.own 1)⟩)
    (by rw [ownAt,vote]; rw [← full_warp H hc warp]; rfl)
  intro l
  obtain ⟨u,a,b,sm,y,arg,ins,hk,hx,hw,hl,issued,at_⟩ := H.lane_joined wait l
  have hu : u.1.val/8%6 = 5 := by rw [hk,hc]
  have live : active (S:=S) u C := by unfold active; rw [hk]; exact hn
  have small : u.2.2.val < 32 := by omega
  have lane : (S.prog.env u).lane = l := by
    apply Fin.ext
    simp only [Env.lane,History.env_tid,hl]
  have same : (S.prog.env u).meet full 1 = (S.prog.env t).meet full 1 := by
    rw [History.meet,History.meet,hk,hx,hw]
  have h := (H.issued.2.1 t _ _ _ _ _ _ here l _).mpr ⟨u,_,_,_,_,at_,lane⟩
  have cut := (R.aligned ready hu).seen issued
  let q := R.path u hu
  obtain ⟨hi,hrec⟩ := q.voted live small
  have peer : MeetR ((R.view u).recd b) ((S.prog.env u).meet full 1) arg ins := by
    rw [ownAt,(R.view u).agree b cut,←same] at at_
    exact ⟨0,0,at_⟩
  have right : MeetR ((R.view u).recd (voteStep (S:=S) u)) ((S.prog.env u).meet full 1)
      ⟨Site.combineVote,ind ((forThread (S:=S) route u).active u.2.2.val)⟩ q.data.vote.ins := by
    rw [hrec]; exact ⟨0,0,rfl⟩
  obtain rfl := Meet.equal (q.front.join q.back) (cut.trans_le q.last) peer hi right
  rw [ownAt,(R.view u).agree _ cut,hrec] at at_
  have eq : arg = ⟨Site.combineVote,ind ((forThread (S:=S) route u).active u.2.2.val)⟩ :=
    (Ev.meet.inj (Option.some.inj at_)).2.1.symm
  have ypos : u.2.2.val = l.val := (Nat.mod_eq_of_lt small).symm.trans hl
  change (p.data.vote.ins l).any (·.arg != 0) = _
  rw [h,eq,ypos]
  unfold forThread
  rw [hk,hx]
  cases he : (route (t.1.val/48) (t.1.val%8) t.2.1.val).active l.val <;> simp [ind]

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Deposit.votes
