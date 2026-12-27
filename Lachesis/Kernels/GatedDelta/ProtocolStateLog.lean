import Kernels.GatedDelta.ProtocolJournal
import Kernels.GatedDelta.ProtocolState
import Kernels.FA4Causal.Ring.Induction

/-! # The ordinary predecessor of a state release

All 128 participants in a state return have waited on the full word
in their own lane. Acquiring the full word also puts the earlier wait
of its publisher on the return word in the past of each participant. -/

namespace Lachesis.GatedDelta.Protocol.Journal

open Front Exec.Ring

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}
    {J : Journal H c} {a q : H.E} {x : MbWord} {op : MbOp} {m p : Nat}
    {s : Place k c}

theorem atEvent.mark (h : J.atEvent s a) (e : s.op = op) :
    ∃ t i, wp t = s.w ∧ ln t = s.lane ∧ J.markAt t i op ∧ name H a = position t i op := by
  obtain ⟨t,i,hc,hw,hl,_,ht,here⟩ := h
  subst op
  exact ⟨t,i,hw,hl,⟨hc,ht.item⟩,here⟩

theorem atEvent.happened (h : J.atEvent s a) (e : s.op = op) : J.happened op a := by
  obtain ⟨_,_,_,_,mark,here⟩ := h.mark e
  exact ⟨_,_,mark,here⟩

theorem atEvent.prior (h : J.atEvent s a) (earlier : s.EarlierOp (.wait x m)) :
    ∃ u q, J.atEvent u q ∧ u.op = .wait x m ∧ u.w = s.w ∧ u.lane = s.lane ∧
      H.X.Before q a ∧ (∀ y n, s.op = .wait y n → H.X.po q a) ∧
      (∀ y n p, s.op = .arrive y n p → signal s.w y p = none → H.X.po q a) := by
  obtain ⟨t,i,hc,hw,hl,he,ht,e⟩ := h
  obtain ⟨j,z,mem,lt,eq⟩ := earlier
  have front : (J.xs t).filterMap Tree.mark <+: trace k c s.w s.lane s.elect := by
    rw [← hw,← hl,← he]
    exact J.front hc
  obtain ⟨n,lt',spot⟩ := ht.prior s.lt front mem lt
  have mark : J.markAt t n (.wait x m) := by rw [← eq]; exact ⟨hc,spot.item⟩
  obtain ⟨b,_,_,origin,hb,same⟩ := position_issuer e
  obtain ⟨q,hq,before,po⟩ := mark.record.prior origin lt'
  rw [← eq] at hq
  refine ⟨⟨s.w,s.lane,s.elect,j,z,s.lt,mem⟩,q,
    ⟨_,_,hc,hw,hl,he,spot,hq⟩,eq,rfl,rfl,?_,fun y n eq => (same y n eq) ▸ po,?_⟩
  · rcases hb with rfl | issue
    · exact before
    · exact before.trans (.single (.inl (.inr (.inl issue))))
  · intro y n p eq' direct
    rcases hb with rfl | issue
    · exact po
    · simp only [eq',position,hw,direct] at e
      obtain ⟨_,ha⟩ := named_own e
      simp [Exec.issueOf,ha] at issue

theorem happened.plain (h : J.happened op a) : H.X.tcgen05 a = false := by
  cases op with
  | wait =>
    obtain ⟨_,_,_,_,_,_,he⟩ := h.wait
    simp [Exec.tcgen05,he]
  | arrive => exact h.update.plain

theorem happened.causal {op' : MbOp} (h : J.happened op q) (h' : J.happened op' a)
    (po : H.X.po q a) : H.X.CausalPo q a :=
  Exec.CausalPo.ordinary po h.plain h'.plain

/-- The S contributor is identified by its thread number, starting at 128. -/
def take (J : Journal H c) (p : Fin 128) (m : Nat) (q : H.E) : Prop :=
  ∃ s, J.atEvent s q ∧ s.op = .wait delivered (m+1) ∧ 32*s.w + s.lane = p.val + 128

variable {l : Fin 128}

theorem take.happened (h : J.take l m q) : J.happened (.wait delivered (m+1)) q := by
  obtain ⟨_,here,op,_⟩ := h
  exact here.happened op

theorem take.unique (h : J.take l m q) (h' : J.take l m a) : q = a := by
  obtain ⟨_,here,op,seat⟩ := h
  obtain ⟨_,there,op',seat'⟩ := h'
  obtain rfl := sameDelivery op here.selected op' there.selected (seat.trans seat'.symm)
  exact here.single there

theorem take.prev (h : J.take l (m+1) q) :
    ∃ r, J.take l m r ∧ H.X.CausalPo r q := by
  obtain ⟨s,here,op,seat⟩ := h
  obtain ⟨u,r,there,op',w,l,_,po,_⟩ := here.prior
    (previous s.mem s.lt op (.inr rfl))
  exact ⟨r,⟨_,there,op',by rw [w,l]; exact seat⟩,
    (there.happened op').causal (here.happened op) (po _ _ op)⟩

private theorem otherState {b : Bool}
    (h : J.happened (.arrive ⟨.state,b,0⟩ m p) a) :
    ∃ s q, J.atEvent s q ∧ s.op = .wait ⟨.state,!b,0⟩ (m + if b then 1 else 0) ∧
      (b = true → 32*s.w + s.lane = p+128 ∧ H.X.po q a) ∧ H.X.Before q a := by
  obtain ⟨s,here,hs⟩ := h.locate
  obtain ⟨hi,ht,seat,eq,phase⟩ := s.arrived hs
  have pair := (body_linked _ _ _ _ _ ht (by simp [seat])).1
  have name : s.tick.channel = .state := congrArg MbWord.channel eq
  have side : s.tick.back = b := congrArg MbWord.back eq
  obtain ⟨z,hz,lt,hj,hx,hb,hu,none⟩ := pair (by rw [name]; decide)
  have op : z.op s.i (prior k c s.i) =
      .wait ⟨.state,!b,0⟩ (m + if b then 1 else 0) := by
    rw [Tick.op,none]
    simp only [Channel.take,hj,hx,hb,hu,phase,side]
    simp [Channel.word,name,Channel.depth,Nat.mod_one]
    cases b <;> rfl
  obtain ⟨u,q,there,op',w,l,before,_,po⟩ := here.prior
    ⟨s.i,z,.inl ⟨hi,hz⟩,.inr ⟨rfl,lt⟩,op⟩
  refine ⟨u,q,there,op',?_,before⟩
  rintro rfl
  rw [w,l]
  obtain ⟨small,pos,_⟩ := s.release hs here.selected
  have lt := s.lt
  refine ⟨pos,po _ _ _ hs ?_⟩
  simp [signal,show s.w ≠ 8 by omega,show s.w ≠ 9 by omega,show s.w ≠ 10 by omega]

theorem afterTake (h : J.happened (.arrive returned m l.val) a) :
    ∃ q, J.take l m q ∧ H.X.CausalPo q a ∧ H.X.Before q a := by
  obtain ⟨u,q,there,op,seat,before⟩ := otherState h
  have seen := there.happened op
  obtain ⟨same,po⟩ := seat rfl
  exact ⟨q,⟨_,there,op,same⟩,seen.causal h po,before⟩

theorem beforeReturn (rules : J.plan.Rules H.X)
    (h : J.happened (.arrive returned m l.val) a) :
    ∃ q, J.happened (.wait returned m) q ∧ H.X.Before q a := by
  obtain ⟨q,take,_,before⟩ := afterTake h
  have waited : J.plan.wait delivered (m+1) q := ⟨.inr rfl,take.happened⟩
  obtain ⟨b,hb,earlier,_⟩ := ((rules.good H.ok q).wait waited).reached
    m (by omega) 0 (show 0 < delivered.mode.slots by decide)
  obtain ⟨_,_,there,op,_,lt⟩ := otherState hb.2
  exact ⟨_,there.happened op,lt.trans (earlier.trans before)⟩

end Lachesis.GatedDelta.Protocol.Journal
