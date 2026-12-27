import Kernels.MoeDispatch.Choice.ID
import Kernels.MoeDispatch.Finish.Joined

/-! # The offer at each lane of a completed ballot

The wait's returned count supplies an arrival in the admitted history
for every lane. Its meeting ordinal locates the offer on that lane's
path. Only now do we use the preceding read of the input ID.
-/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Send

variable {S : Launches} {C : Calls} {H : History S C} {t u : S.Thread}
    {e : H.E} {x : Ev Location} {m i k : Nat}
    (D : H.Sends) (ids : H.IDReads)

include D ids in
private theorem offered (hk : u.1.val/8%6 = 1)
    (hn : C.rows (u.1.val/48) (u.1.val%8) ≠ 0)
    (hu : u.2.2.val < 32) (hm : m < 4) {sm y o ins}
    (loc : (S.prog.env t).meet full m = (S.prog.env u).meet full m)
    (arr : H.X.ev e = .own u (u,i) 0
      (.acc ⟨[(S.prog.env t).meet full m],.rmw sm .rendezvousArrive none y⟩))
    (off : ownAt H.runs u i 0 0 = some (.meet ((S.prog.env t).meet full m) o ins)) :
    o = ⟨voteSite m,voteArg (if u.2.2.val < 8 then
      idValue C (u.1.val/48) (u.1.val%8) u.2.1.val u.2.2.val else invalid) m⟩ := by
  let p := D.plan u hk
  have seen := (D.aligned u hk).seen arr
  rw [ownAt,(D.path u).agree _ seen,Option.bind_some,loc] at off
  obtain ⟨_,lt,line⟩ := p.walk.path.record (p.offer_mem hn hu hm)
  have at_ : (((D.path u).recd (p.offerAt m)).own[0]?).bind (·[0]?) =
      some (.meet ((S.prog.env u).meet full m)
        ⟨voteSite m,voteArg (p.a.lane.expert u.2.2.val) m⟩ (p.a.lane.votes.atVote m).ins) := by
    rw [line]; rfl
  have point : i = p.offerAt m := Meet.equal p.walk
    (seen.trans_le ((D.path u).upper p.walk)) ⟨0,0,off⟩ lt ⟨0,0,at_⟩
  subst i
  have val := (Ev.meet.inj (Option.some.inj (off.symm.trans at_))).2.1
  rw [val]
  split
  next h => rw [show p.a.lane.expert u.2.2.val = _ from
    D.expert_value ids hk hn h arr (p.id_offer h m)]
  next h => rw [Lane.expert,idWord,ite_eq_right h]

include ids in
theorem ballot_value (hk : t.1.val/8%6 = 1)
    (hn : C.rows (t.1.val/48) (t.1.val%8) ≠ 0) (hu : t.2.2.val < 32)
    (ev : H.X.ev e = .own t (t,i) k x) (hm : m < 4)
    (lt : (D.plan t hk).offerAt m < i) (s : Fin 32) :
    ((D.plan t hk).a.lane.votes.atVote m).ins s = some ⟨voteSite m,
      voteArg (if s.val < 8 then idValue C (t.1.val/48) (t.1.val%8) t.2.1.val s.val
        else invalid) m⟩ := by
  let p := D.plan t hk
  let v := p.a.lane.votes.atVote m
  let l := (S.prog.env t).meet full m
  have cut := lt.trans ((D.aligned t hk).seen ev)
  have line := (p.walk.path.record (p.offer_mem hn hu hm)).2.2
  have origin : ownAt H.runs t (p.offerAt m) 0 0 =
      some (.meet l ⟨voteSite m,voteArg (p.a.lane.expert t.2.2.val) m⟩ v.ins) := by
    rw [ownAt,(D.path t).agree _ cut,line]; rfl
  have ready : ownAt H.runs t (p.offerAt m) 1 0 =
      some (.acc ⟨[l],.read .weak (.wait (.reached 32)) (v.own 1)⟩) := by
    rw [ownAt,(D.path t).agree _ cut,line]
    conv => rhs; rw [← Finish.peers (t:=t) H hk]
    rfl
  obtain ⟨_,wait⟩ := H.earlier ev (.inl lt) ready
  obtain ⟨u,a,b,sm,y,o,ins,idx,cta,warp,rem,arr,off⟩ := H.lane_joined wait s
  have lane : u.2.2.val = s.val := by omega
  have ls : (S.prog.env u).lane = s := by
    apply Fin.ext
    simp only [Env.lane,History.env_tid,rem]
  have value := (H.issued.2.1 _ _ _ _ _ _ _ origin s o).mpr ⟨u,b,0,0,ins,off,ls⟩
  have loc : l = (S.prog.env u).meet full m := by
    unfold l
    rw [History.meet,History.meet,idx,cta,warp]
  have arg := D.offered ids (u:=u) (by rw [idx,hk]) (by rw [idx]; exact hn)
    (by rw [lane]; exact s.isLt) hm loc arr off
  rw [idx,cta,lane] at arg
  exact value.trans (congrArg some arg)

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.ballot_value
