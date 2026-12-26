import Kernels.TopkMask.Terminal

/-! # A thread with no unfinished events at a stall

All its parameter loads belong to the admitted graph. A terminal
state therefore has a full trace, which contains the instruction
that records the exit. A cancelled thread is impossible.
-/

namespace Lachesis.TopkMask.Lane
open Front Exec
variable {S : Launches} {t : S.Thread}

private theorem exit_record (H : History S) (clean : ¬H.X.Failed) (present : H.Present t)
    {z : TState Reg} (run : Run (S.prog.env t) (S.prog.env t).start (H.runs t) z)
    (stop : ∀ r y, ¬Valid (S.prog.env t) z r y) :
    ∃ i : Nat, (H.runs t)[i]? = some (⟨[[.exit]],[]⟩ : Record) := by
  obtain ⟨T,h⟩ := H.trace_of t run.issues
  have len := T.whole present clean ((h (History.Present.params H present)).2 stop).2
  have end_ : (788,⟨[[.exit]],[]⟩) ∈ T.seq.full := by
    obtain ⟨_,_,_,_,_,eq⟩ := T.seq.finish
    simp [Sequence.full,Sequence.actions,eq,Reset.ending]
  obtain ⟨j,hj,hit⟩ := List.getElem_of_mem end_
  exact ⟨T.path.pos j,T.get (j := j) (len.symm ▸ hj)
    ((List.getElem?_eq_getElem hj).trans (congrArg some hit))⟩

theorem ended_of_done {runs} {E : Type} {D : E → Prop} {R : Nat × Nat → Prop}
    {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}}
    (hc : Contract S [text.program]) (ha : S.Admits [text.program]) (hi : S.prog.Runs runs)
    (hx : S.prog.Executes runs X) (hang : X.HangAt D R) (hp : X.RestrictsTo D G)
    (ok : G.Admitted) (clean : ¬G.Failed)
    {z : TState Reg} (run : Run (S.prog.env t) (S.prog.env t).start (runs t) z)
    (stop : ∀ r y, ¬Valid (S.prog.env t) z r y)
    (done : ∀ e, X.thOf e = some t → D e) : X.Ended D t := by
  classical
  let H := History.done hc ha hi hx hang hp ok
  have present : H.Present t := by
    intro i k j y ho
    obtain ⟨b,hb⟩ := hx.own_event ho
    exact ⟨⟨b,done b (by simp [thOf,hb])⟩,hp.own hb⟩
  obtain ⟨i,h⟩ := exit_record H clean present run stop
  change (runs t)[i]? = _ at h
  obtain ⟨e,he⟩ := hx.own_event (t := t) (i := i) (k := 0) (j := 0) (x := .exit)
    (by rw [ownAt,h]; rfl)
  exact ⟨e,done _ (by simp [thOf,he]),.inl ⟨_,_,he⟩⟩

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.ended_of_done
