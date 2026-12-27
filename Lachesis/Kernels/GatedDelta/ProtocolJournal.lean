import Kernels.GatedDelta.Project
import Kernels.GatedDelta.ProtocolEvent
import Kernels.GatedDelta.ProtocolIndex
import Kernels.GatedDelta.ProtocolInjective

/-! # The marked events of a block

Each thread supplies its walked prefix and the records at marked
positions. An event belongs to the journal if its position is present
in the admitted execution. A hang may have performed the relaxed test
of a wait without having performed its acquire. -/

namespace Lachesis.GatedDelta.Protocol

open Front Exec.Ring

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}

structure Journal (H : History k d) (c : Fin k.nctas) where
  lead : Nat → Nat
  xs : Thread k → List (Option Tree.Item)
  front : ∀ {t}, t.1 = c → (xs t).filterMap Tree.mark <+:
    trace k c (wp t) (ln t) (decide (ln t = lead (wp t)))
  record : ∀ {t i y op}, t.1 = c → (xs t)[i]? = some y → Tree.mark y = some op →
    Record H t i op

namespace Journal

variable (J : Journal H c) {t t' : Thread k} {i j n m p l : Nat} {s : Place k c}
    {op op' : MbOp} {a q : H.E} {x : MbWord}

def elect (t : Thread k) := decide (ln t = J.lead (wp t))

def markAt (t : Thread k) (i : Nat) (op : MbOp) : Prop :=
  t.1 = c ∧ ∃ y, (J.xs t)[i]? = some y ∧ Tree.mark y = some op

def happened (op : MbOp) (a : H.E) : Prop :=
  ∃ t i, J.markAt t i op ∧ name H a = position t i op

def atEvent (s : Place k c) (a : H.E) : Prop :=
  ∃ t i, t.1 = c ∧ wp t = s.w ∧ ln t = s.lane ∧ J.elect t = s.elect ∧
    AtTick k c s.w s.lane s.elect Tree.mark (J.xs t) i s.i s.tick ∧
    name H a = position t i s.op

variable {J}

theorem markAt.record (h : J.markAt t i op) : Record H t i op := by
  obtain ⟨hc,_,here,mark⟩ := h
  exact J.record hc here mark

theorem markAt.unique (h : J.markAt t i op) (h' : J.markAt t i op') : op = op' := by
  obtain ⟨_,_,a,b⟩ := h
  obtain ⟨_,_,a',b'⟩ := h'
  obtain rfl := Option.some.inj (a.symm.trans a')
  exact Option.some.inj (b.symm.trans b')

theorem happened.unique (h : J.happened op a) (h' : J.happened op' a) : op = op' := by
  obtain ⟨_,_,m,e⟩ := h
  obtain ⟨_,_,m',e'⟩ := h'
  obtain ⟨rfl,rfl⟩ := position_eq (e.symm.trans e')
  exact m.unique m'

theorem happened.locate (h : J.happened op a) :
    ∃ s, J.atEvent s a ∧ s.op = op := by
  obtain ⟨t,i,⟨hc,_,here,mark⟩,e⟩ := h
  obtain ⟨j,tick,pos,eq⟩ := locateTick (J.front hc) here mark
  subst op
  exact ⟨⟨_,_,_,_,_,Nat.mod_lt _ (by decide),pos.listed⟩,
    ⟨t,i,hc,rfl,rfl,rfl,pos,e⟩,rfl⟩

theorem atEvent.selected (h : J.atEvent s a) : s.Selected J.lead := by
  obtain ⟨t,_,_,hw,hl,he,_⟩ := h
  rw [Place.Selected,← hw,← hl,← he]
  exact ⟨H.setup.wp_lt t,rfl⟩

theorem atEvent.single (h : J.atEvent s a) (h' : J.atEvent s q) : a = q := by
  obtain ⟨t,i,hc,hw,hl,_,ht,e⟩ := h
  obtain ⟨u,j,hc',hw',hl',_,hu,e'⟩ := h'
  have eq : t = u := by
    refine Prod.ext (hc.trans hc'.symm) (Fin.ext ?_)
    unfold wp at hw hw'
    unfold ln at hl hl'
    omega
  subst u
  obtain rfl := ht.one hu s.lt
  exact name_inj H (e.trans e'.symm)

theorem happened.single (h : J.happened (.arrive x m p) a)
    (h' : J.happened (.arrive x m p) q) : a = q := by
  obtain ⟨_,ha,hs⟩ := h.locate
  obtain ⟨_,hq,ht⟩ := h'.locate
  obtain rfl := sameArrival hs ha.selected ht hq.selected
  exact ha.single hq

theorem happened.wait (h : J.happened (.wait x m) q) :
    Acquire H.X q (.parity (m%2 == 0)) := by
  obtain ⟨_,_,mark,here⟩ := h
  obtain ⟨_,he⟩ := mark.record.wait here
  exact ⟨_,_,_,_,_,_,he⟩

theorem happened.update (h : J.happened (.arrive x m p) a) :
    Update H.X a (x.mode.upd p) := by
  obtain ⟨_,_,mark,here⟩ := h
  exact mark.record.update here

theorem priorMark {z : Tick} (hc : t.1 = c)
    (hw : wp t = s.w) (hl : ln t = s.lane) (he : J.elect t = s.elect)
    (ht : AtTick k c s.w s.lane s.elect Tree.mark (J.xs t) i s.i s.tick)
    (mem : listed k c s.w s.lane s.elect j z) (lt : Earlier j z s.i s.tick)
    (eq : z.op j (prior k c j) = op) : ∃ n < i, J.markAt t n op := by
  have front : (J.xs t).filterMap Tree.mark <+: trace k c s.w s.lane s.elect := by
    rw [← hw,← hl,← he]
    exact J.front hc
  obtain ⟨n,hn,h⟩ := ht.prior s.lt front mem lt
  subst op
  exact ⟨n,hn,hc,h.item⟩

theorem earlierWait (h : J.markAt t i (.wait x m)) (lt : i < j)
    (e : name H a = position t j op) :
    ∃ q, J.happened (.wait x m) q ∧ H.X.Before q a ∧
      (∀ y n, op = .wait y n → H.X.po q a) := by
  obtain ⟨b,_,_,he,hb,same⟩ := position_issuer e
  obtain ⟨q,hq,before,po⟩ := h.record.prior he lt
  refine ⟨q,⟨_,_,h,hq⟩,?_,fun y n eq => (same y n eq) ▸ po⟩
  rcases hb with rfl | issue
  · exact before
  · exact before.trans (.single (.inl (.inr (.inl issue))))

theorem atEvent.priorWait {z : Tick} (h : J.atEvent s a)
    (mem : listed k c s.w s.lane s.elect j z) (lt : Earlier j z s.i s.tick)
    (eq : z.op j (prior k c j) = .wait x m) :
    ∃ q, J.happened (.wait x m) q ∧ H.X.Before q a ∧ (s.tick.seat = none → H.X.po q a) := by
  obtain ⟨_,_,hc,hw,hl,he,ht,e⟩ := h
  obtain ⟨_,lt',mark⟩ := priorMark hc hw hl he ht mem lt eq
  obtain ⟨q,hq,before,po⟩ := earlierWait mark lt' e
  refine ⟨q,hq,before,fun none => ?_⟩
  unfold Place.op Tick.op at po
  rw [none] at po
  exact po _ _ rfl

/-- Use the relaxed test as a witness that a waiting thread has
reached this place. No acquire at this position is assumed. -/
theorem beforeTest (h : J.markAt t j (.wait x m)) (e : name H a = .own t j 0 0)
    {y n} (old : J.markAt t i (.wait y n)) (lt : i < j) :
    ∃ q, J.happened (.wait y n) q ∧ H.X.Before q a ∧ H.X.po q a := by
  obtain ⟨_,he⟩ := h.record.test e
  obtain ⟨q,hq,before,po⟩ := old.record.prior he lt
  exact ⟨q,⟨_,_,old,hq⟩,before,po⟩

variable (J)

def plan : Plan MbWord H.E where
  dom _ := True
  mode := MbWord.mode
  arr x m p a := ordinary x ∧ J.happened (.arrive x m p) a
  wait x m a := ordinary x ∧ J.happened (.wait x m) a

def log : Log k c H.X J.plan where
  modes := rfl
  skip _ h := by
    rcases h with ⟨_,⟨_,_,h⟩|⟨_,h⟩⟩ <;> exact h.1
  atEvent := J.atEvent
  arrival h := h.2.locate
  query h := h.2.locate
  priorWait h := by
    intro _ _ _ _ mem lt eq old
    obtain ⟨q,hq,before,po⟩ := h.priorWait mem lt eq
    exact ⟨q,⟨old,hq⟩,before,po⟩

theorem rules (finite : Set.Finite {a | ¬H.X.IsInit a})
    (word : ∀ w, J.plan.Active w → ∃ z, J.plan.Word H.X w z) :
    J.plan.Rules H.X where
  finite := finite
  down _ _ := trivial
  domArr _ := trivial
  domWait _ := trivial
  valid := J.log.valid
  word := word
  bounds := J.log.bounds
  unique h h' := h.2.single h'.2
  seat h h' := by
    obtain ⟨_,eq⟩ := MbOp.arrive.inj (h.2.unique h'.2)
    exact eq
  update h := h.2.update
  test h := .inl ⟨by simp [plan,MbWord.mode]; split <;> rfl,h.2.wait⟩
  reuse := J.log.reuse
  floor := J.log.floor

end Journal
end Lachesis.GatedDelta.Protocol
#print axioms Lachesis.GatedDelta.Protocol.Journal.rules
