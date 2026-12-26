import Kernels.TopkMask.Trail
import Kernels.TopkMask.Sequence
import Kernels.TopkMask.RangeEvents

/-! # The actions at and before an executed event

Positions in the full list count observable actions. The map back to
instructions preserves strict order and the complete record, including
all stages. In a stall only an earlier action, or an earlier stage of
the same action, is guaranteed to be in the admitted graph. -/

namespace Lachesis.TopkMask.History
open Front
variable {S : Launches} {H : History S} {t : S.Thread}

structure Trace (H : History S) (t : S.Thread) where
  path : H.Trail t (Rounds.script t)
  seq : Sequence t 0
  phase : (seq.atRow 0).phase = 0
  meets : (seq.atRow 0).meets = 0
  cut : Cut (Rounds.script t 0 path.answers) seq.full

theorem trace_of (H : History S) (t : S.Thread) {z : TState Reg}
    (issued : Issues (S.prog.env t) (S.prog.env t).start (H.runs t) z) :
    ∃ T : H.Trace t, H.Params t →
      (H.runs t).length ≤ Rounds.budget ∧
      ((∀ r y, ¬Valid (S.prog.env t) z r y) →
        Exited (S.prog.env t) z ∧ T.path.count = (Rounds.script t 0 T.path.answers).length) := by
  obtain ⟨path,h⟩ := H.locate t (Rounds.simulate H t) issued
  obtain ⟨s,hp,hm,hs⟩ := Sequence.script_cut H t path.answers
  exact ⟨⟨path,s,hp,hm,hs⟩,h⟩

theorem trace (H : History S) (t : S.Thread) : Nonempty (H.Trace t) := by
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨T,_⟩ := H.trace_of t hz
  exact ⟨T⟩

theorem length_le (H : History S) (he : S.prog.Executes H.runs H.X) (t : S.Thread) :
    (H.runs t).length ≤ Rounds.budget := by
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨_,h⟩ := H.trace_of t hz
  exact (h (H.params_of_execution t he)).1

def Present (H : History S) (t : S.Thread) : Prop :=
  ∀ ⦃i k j x⦄, ownAt H.runs t i k j = some x → ∃ e, H.X.ev e = .own t (t,i) k x

namespace Trace

variable (T : H.Trace t) {e : H.E} {i j pc k l : Nat} {r : Record} {x : Ev (Option Nat × Loc)}

theorem agreement (hj : j < T.path.count) :
    T.seq.full[j]? = (Rounds.script t 0 T.path.answers)[j]? := by
  obtain ⟨post,h⟩ := T.cut.1
  rw [← h, List.getElem?_append_left (lt_of_lt_of_le hj T.path.size)]

theorem get (hj : j < T.path.count) (hr : T.seq.full[j]? = some (pc,r)) :
    (H.runs t)[T.path.pos j]? = some r :=
  T.path.record hj ((T.agreement hj).symm.trans hr)

theorem cover (he : H.X.ev e = .own t (t,i) k x) :
    ∃ j < T.path.count, ∃ pc r, ∃ l : Nat, T.seq.full[j]? = some (pc,r) ∧
      T.path.pos j = i ∧ (r.own[k]?).bind (·[l]?) = some x := by
  obtain ⟨j,hj,pc,r,l,hr,hp,hx⟩ := T.path.cover he
  exact ⟨j,hj,pc,r,l,(T.agreement hj).trans hr,hp,hx⟩

theorem ownAt_of (hj : j < T.path.count) (hr : T.seq.full[j]? = some (pc,r))
    (hx : (r.own[k]?).bind (·[l]?) = some x) :
    ownAt H.runs t (T.path.pos j) k l = some x := by
  rw [ownAt,T.get hj hr]
  exact hx

theorem prior {k' : Nat} {x' : Ev (Option Nat × Loc)}
    (hj : j < T.path.count) (he : H.X.ev e = .own t (t,T.path.pos j) k x)
    (hi : i < j ∨ i = j ∧ k' < k)
    (hr : T.seq.full[i]? = some (pc,r)) (hx : (r.own[k']?).bind (·[l]?) = some x') :
    ∃ a, H.X.ev a = .own t (t,T.path.pos i) k' x' ∧ H.X.po a e := by
  have h : T.path.pos i < T.path.pos j ∨ T.path.pos i = T.path.pos j ∧ k' < k :=
    hi.imp (fun h => T.path.inc h) (fun h => ⟨congrArg T.path.pos h.1,h.2⟩)
  obtain ⟨a,ha⟩ := H.earlier he h (T.ownAt_of (by omega) hr hx)
  exact ⟨a,ha,H.po ha he h⟩

theorem earlier {pre xs post : Actions} (eq : T.seq.full = pre ++ xs ++ post)
    (hi : pre.length + i < T.path.count) (hit : xs[i]? = some (pc,r)) :
    H.Earlier t (T.path.pos (pre.length+i)) xs i := by
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  intro j a z hj hz
  refine ⟨_,T.path.inc (Nat.add_lt_add_left hj pre.length),T.get (pc := a) (by omega) ?_⟩
  rw [eq,List.append_assoc,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left (by omega),hz]

theorem whole (he : H.Present t) (clean : ¬H.X.Failed)
    (last : T.path.count = (Rounds.script t 0 T.path.answers).length) :
    T.path.count = T.seq.full.length := by
  suffices h : Rounds.script t 0 T.path.answers = T.seq.full from last.trans (congrArg List.length h)
  refine T.cut.exact_of_clean ?_
  intro a z hz hfail
  obtain ⟨n,hn,hit⟩ := List.getElem_of_mem hz
  have hr := T.path.record (j := n) (pc := a) (by omega)
    ((List.getElem?_eq_getElem hn).trans (congrArg some hit))
  have hf : ownAt H.runs t (T.path.pos n) 1 0 = some .fail := by
    simp [ownAt,hr,hfail]
  obtain ⟨e,he⟩ := he hf
  exact clean ⟨e,t,_,1,he⟩

end Trace

theorem complete (H : History S) (he : S.prog.Executes H.runs H.X)
    (clean : ¬H.X.Failed) (done : S.prog.Complete H.runs) (t : S.Thread) :
    ∃ T : H.Trace t, T.path.count = T.seq.full.length := by
  obtain ⟨z,run,exit|⟨u,i,r,j,hr,_⟩⟩ := done t
  · obtain ⟨T,h⟩ := H.trace_of t run.issues
    exact ⟨T,T.whole (by intro _ _ _ _ h; exact he.own_event h) clean ((h (H.params_of_execution t he)).2 (Flow.Exited.stuck exit)).2⟩
  · obtain ⟨e,h⟩ := he.own_event hr
    exact (H.no_request h).elim

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.length_le
#print axioms Lachesis.TopkMask.History.Trace.prior

#print axioms Lachesis.TopkMask.History.complete
