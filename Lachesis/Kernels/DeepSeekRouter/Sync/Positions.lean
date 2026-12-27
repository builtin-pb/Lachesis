import Kernels.DeepSeekRouter.Sync.Halt
import Kernels.DeepSeekRouter.Sync.PrivateStep

/-! # A pending operation has one of the ranked positions

Stage zero is an offer and an arrival. Stage one is the common
warp wait. A later blocking access is precisely a CTA wait or a
cluster wait. At a cut only stage one can still be pending. -/

namespace Lachesis.Router
open Front Exec Meet Warp

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {i j k m n : Nat} {test : Record → Prop}
    {a : Access Location Empty .thread} {r : Record}

private theorem Meet.Tail.late {tail : Tail} (h : tail.record (S:=S) t m r)
    (hit : AllReduce.Record.Has r k (.acc a)) (block : a.op.blocks) (lt : 2 ≤ k) :
    k = 3 ∧ tail = .cta ∨ ∃ d, k = 2 ∧ tail = .wait d := by
  obtain ⟨j,hj⟩ := hit
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lt
  rw [Nat.add_comm] at hj ⊢
  cases tail with
  | warp =>
    obtain ⟨_,_,_,rfl|rfl⟩ := h <;> cases k <;> cases j <;>
      simp [Dispatch.ballot,StepOut.fail,Dispatch.rendezvous] at hj
  | cta =>
    rcases k with _|_|k
    · obtain ⟨_,_,rfl⟩ := h
      cases j <;> simp [Dispatch.barrier,Dispatch.rendezvous,barEvs] at hj
      subst a; cases block
    · exact .inl ⟨rfl,rfl⟩
    · obtain ⟨_,_,rfl⟩ := h
      simp [Dispatch.barrier,Dispatch.rendezvous,barEvs] at hj
  | arrive =>
    obtain ⟨_,_,rfl⟩ := h
    cases k <;> cases j <;> simp [Cluster.arrive,Dispatch.rendezvous] at hj
    subst a; cases block
  | wait =>
    cases k with
    | zero => exact .inr ⟨_,rfl,rfl⟩
    | succ =>
      obtain ⟨_,_,rfl⟩ := h
      simp [Cluster.wait,Dispatch.rendezvous] at hj

namespace Stall
variable (σ : Stall g S A B) {b : σ.E} {P : σ.H.Prefix t test}

private theorem inside (p : Agenda P)
    (wait : σ.X.WaitsAt σ.D b) (block : σ.X.Blocked σ.D σ.G b)
    (ev : σ.X.ev b = .own t (t,i) k (.acc a)) (hi : i < P.cut)
    (hit : AllReduce.Record.Has (P.recd i) k (.acc a)) : σ.Halt t := by
  have op : a.op.blocks := by simpa [blocks,acc?,ev] using wait.2.1
  obtain ⟨st,hs,ha⟩ := hit.mem
  have first : ∃ l o ins, MeetR (P.recd i) l o ins := by
    rcases PrivatePlace.record σ.H (P.agree i hi) st hs a ha with ⟨_,_,no,_⟩|⟨⟨l,o,ins,h⟩,_⟩
    · exact (Bool.false_ne_true (no.symm.trans op)).elim
    exact ⟨l,o,ins,0,0,h⟩
  obtain ⟨l,o,ins,offer⟩ := first
  obtain ⟨width,marks⟩ := p.seen hi.le (P.running i hi) offer
  obtain ⟨j,pc,x,v,slot,tail⟩ := marks _ le_rfl
  obtain rfl := same_step slot.valid rfl hi.le offer slot.prior
  have pos : 0 < k := by
    cases k with
    | zero =>
      obtain ⟨j,h⟩ := hit
      rw [slot.shape.stages.1] at h
      rcases j with _|_|j <;> simp at h
      subst a; cases op
    | succ => omega
  have heard := History.posted_meeting slot hi (σ.before wait ev (.inr ⟨rfl,pos⟩))
  have past := σ.progress wait ev slot hi.le width (fun _ h => marks _ h.le) heard
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl|lt
  · obtain ⟨j,h⟩ := hit
    rw [slot.shape.stages.2] at h
    cases j <;> simp at h
    subst a
    exact past.warp block ev
  rcases Tail.late tail hit op lt with ⟨rfl,gate⟩|⟨d,rfl,gate⟩
  · rw [gate] at tail
    obtain ⟨_,_,h⟩ := tail
    exact past.block block wait gate ((P.agree _ hi).trans (congrArg some h)) ev
      (slot.ordinal hi (fun _ h => marks _ h.le))
  · rw [gate] at tail
    obtain ⟨_,_,h⟩ := tail
    exact past.round block gate ((P.agree _ hi).trans (congrArg some h)) ev

private theorem cut (p : Agenda P) {sem v}
    (wait : σ.X.WaitsAt σ.D b) (block : σ.X.Blocked σ.D σ.G b)
    (ev : σ.X.ev b = .own t (t,P.cut) 1
      (.acc ⟨[(S.prog.env t).meet full (P.state P.cut).meets],
        .read sem (.wait (.reached ((S.prog.env t).peers full))) v⟩))
    (hr : (σ.H.runs t)[P.cut]? = some r) : σ.Halt t := by
  have sent : σ.H.Posted t P.cut 0 := σ.before wait ev (.inr ⟨rfl,by decide⟩)
  obtain ⟨o,ins,first,reply⟩ := (p.clear r hr (fun _ _ _ h => sent h)).stand
  obtain ⟨_,_,offer⟩ := met_first (P:=P) hr first
  obtain ⟨width,marks⟩ := p.seen le_rfl (at_cut (P:=P) hr).1 offer
  obtain ⟨j,pc,x,w,slot,_⟩ := marks _ le_rfl
  obtain rfl := same_step slot.valid rfl le_rfl offer slot.prior
  obtain ⟨s,y,ha⟩ := reply.arrive
  obtain ⟨a,h⟩ := sent (j:=1) (x:=.acc ⟨[(S.prog.env t).meet full (P.state P.cut).meets],
    .rmw s .rendezvousArrive none y⟩) (by rw [ownAt,hr,Option.bind_some,ha]; rfl)
  have past := σ.progress wait ev slot le_rfl width (fun _ h => marks _ h.le) ⟨a,_,_,_,_,h⟩
  exact past.warp block ev

theorem halt (ρ : σ.Round n) (ht : t.1.val = n) (p : Agenda P)
    (pending : σ.Waiting t b) : σ.Halt t := by
  have blocked := ρ.blocked t ht b pending
  obtain ⟨wait,th⟩ := pending
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  cases he : σ.X.ev b with
  | init => simp [thOf,he] at th
  | unit =>
    obtain ⟨u,n,d,j,r,x,_,hr,hx,_⟩ := Prog.unit_name hn he
    rw [σ.H.noUnits u n r hr] at hx
    simp at hx
  | own u q k x =>
    have who : u = t := by simpa [thOf,he] using th
    subst u
    obtain ⟨i,j,rfl,_,hit⟩ := Prog.own_name hn he
    rcases σ.wait_position ρ ht P p.clear wait he with ⟨lt,inside⟩|⟨rfl,rfl,_,_,rfl⟩
    · have op := wait.2.1
      cases x <;> try (simp [blocks,acc?,he] at op; done)
      exact σ.inside p wait blocked he lt inside
    · obtain ⟨r,hr,_⟩ := Option.bind_eq_some_iff.mp hit
      exact σ.cut p wait blocked he hr

end Stall
end Lachesis.Router
