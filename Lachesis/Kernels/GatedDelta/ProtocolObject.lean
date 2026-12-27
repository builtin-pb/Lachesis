import Kernels.GatedDelta.ProtocolStateLog
import Kernels.GatedDelta.ProtocolReturn

/-! # The 128 contributors as a role on the full word

An admitted prefix has a finite set of arrivals. Read each member's
label from its position in a marked thread. The only premises about
the set are its members, initialization and isolation. -/

namespace Lachesis.GatedDelta.Protocol

open Front Exec.Ring

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c : Fin k.nctas}
    {J : Journal H c} {a q : H.E} {x : MbWord} {m p : Nat} {l : Fin 128}

namespace Journal

theorem happened.waitBytes (h : J.happened (.wait x m) q) :
    H.X.fp q = mb c x.off := by
  obtain ⟨_,_,mark,here⟩ := h
  obtain ⟨_,he⟩ := mark.record.wait here
  rw [Exec.fp,he,mark.1]
  rfl

theorem happened.arrBytes (h : J.happened (.arrive x m p) a) :
    H.X.fp a = mb c x.off := by
  obtain ⟨t,_,mark,here⟩ := h
  cases hs : signal (wp t) x p with
  | none =>
    obtain ⟨_,he⟩ := mark.record.direct hs here
    rw [Exec.fp,he,mark.1]
    rfl
  | some =>
    obtain ⟨_,_,he,_⟩ := mark.record.unit hs here
    rw [Exec.fp,he,mark.1]
    rfl

theorem happened.small (h : J.happened (.arrive returned m p) a) : p < 128 := by
  obtain ⟨s,here,hs⟩ := h.locate
  exact (s.release hs here.selected).1

theorem happened.step (h : J.happened (.arrive returned m p) a) :
    Update H.X a (.mb 1 0) := by
  have eq : returned.mode.upd p = .mb 1 0 := by
    change (Mode.ring 128 []).upd p = _
    simp [Mode.upd,h.small]
  rw [← eq]
  exact h.update

open scoped Classical in
noncomputable def slot (J : Journal H c) (a : H.E) : Fin 128 × Nat :=
  if h : ∃ z : Fin 128 × Nat, J.happened (.arrive returned z.2 z.1.val) a then
    Classical.choose h else (0,0)

theorem happened.slot (h : J.happened (.arrive returned m p) a) :
    (J.slot a).1.val = p ∧ (J.slot a).2 = m := by
  have ex : ∃ z : Fin 128 × Nat, J.happened (.arrive returned z.2 z.1.val) a :=
    ⟨(⟨p,h.small⟩,m),h⟩
  have got : J.happened (.arrive returned (J.slot a).2 (J.slot a).1.val) a := by
    rw [Journal.slot,dite_eq_left ex]
    exact Classical.choose_spec ex
  obtain ⟨_,eq,seat⟩ := MbOp.arrive.inj (got.unique h)
  exact ⟨seat,eq⟩

end Journal

structure ReturnWord (J : Journal H c) where
  arrivals : Finset H.E
  init : H.E
  fullInit : H.E
  members : ∀ a, a ∈ arrivals ↔ ∃ m p, J.happened (.arrive returned m p) a
  obj : H.X.MbObj arrivals init returnCount
  bytes : ∀ l, H.X.In init l ↔ l ∈ mb c returned.off
  full : ∀ l, H.X.In fullInit l ↔ l ∈ mb c delivered.off

namespace ReturnWord

variable (W : ReturnWord J)

theorem posted (h : a ∈ W.arrivals) :
    J.happened (.arrive returned (J.slot a).2 (J.slot a).1.val) a := by
  obtain ⟨_,_,h⟩ := (W.members a).mp h
  rwa [h.slot.1,h.slot.2]

theorem shape (h : J.happened (.wait returned m) q) :
    Acquire H.X q (.parity (m % 2 == 0)) ∧ H.X.SameFp q W.init := by
  refine ⟨h.wait,fun b => ?_⟩
  rw [W.bytes,Exec.In,h.waitBytes]

theorem word : H.X.MbWord W.arrivals W.init returnCount where
  toMbObj := W.obj
  arr a ha := by
    have h := W.posted ha
    have g := h.step.modifies (by decide)
    refine ⟨g.reads,g.writes,g.ni,fun b => ?_,g.value⟩
    rw [W.bytes,Exec.In,h.arrBytes]

theorem role : H.X.Role W.arrivals 128 (fun a => (J.slot a).1)
    (fun a => (J.slot a).2) J.take W.fullInit 1 where
  card := Fintype.card_fin _
  one a ha b hb who use := by
    have h := W.posted ha
    rw [who,use] at h
    exact h.single (W.posted hb)
  rel a ha := ((W.posted ha).step.modifies (by decide)).rel
  after a ha := by
    obtain ⟨_,hq,po,_⟩ := Journal.afterTake (W.posted ha)
    exact ⟨_,hq,po⟩
  prev _ _ _ h := h.prev
  uniq _ _ _ _ h g := h.unique g
  shape _ _ _ h := by
    obtain ⟨_,_,_,_,_,_,he⟩ := h.happened.wait
    refine ⟨⟨_,_,_,_,_,_,he⟩,fun b => ?_,(h.happened.wait.returns H.ok).acq⟩
    rw [W.full,Exec.In,h.happened.waitBytes]
  offset := le_rfl

noncomputable def returns (rules : J.plan.Rules H.X) : Returns H.X where
  arrivals := W.arrivals
  init := W.init
  fullInit := W.fullInit
  who a := (J.slot a).1
  turn a := (J.slot a).2
  take := J.take
  query m := J.happened (.wait returned m)
  word := W.word
  role := W.role
  shape := W.shape
  reuse _ ha _ := Journal.beforeReturn rules (W.posted ha)

end ReturnWord
end Lachesis.GatedDelta.Protocol
#print axioms Lachesis.GatedDelta.Protocol.ReturnWord.returns
