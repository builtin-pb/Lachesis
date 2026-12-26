import Kernels.TopkMask.Thread
import Kernels.MegaMoeEightGpus.OrderRun

/-! # What a following launch can rely on

A thread which supplied an exit for a dependent start is covered
through its last event, even in a history restricted to the events
done at a stall. This gives the same complete script used in Results. -/

namespace Lachesis.TopkMask.History
open Front

variable {S : Launches} (H : History S) {t : S.Thread} {e : H.E} {n k : Nat}

set_option maxRecDepth 100000 in
private theorem direct : text.program.body.all (fun p => match p with
    | (some _,.exit) => false | _ => true) = true := by decide +kernel

include H in
theorem exit_free (t : S.Thread) : ∀ g, (g, Instr.exit) ∈ (S.prog.env t).code → g = none := by
  intro g h
  rw [H.code] at h
  rcases List.mem_append.mp h with h|h
  · cases g with
    | none => rfl
    | some => exact (Bool.false_ne_true (List.all_eq_true.mp direct _ h)).elim
  · split at h <;> simp at h

theorem last_record {z : TState Reg} (h : Issues (S.prog.env t) (S.prog.env t).start (H.runs t) z)
    {j : Nat} {r : Record} (hr : (H.runs t)[n]? = some r)
    (he : (r.own[k]?).bind (·[j]?) = some .exit) :
    r = ⟨[[.exit]],[]⟩ ∧ (H.runs t).length = n+1 ∧ Exited (S.prog.env t) z := by
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨a,b,_,next,rest⟩ := MegaMoeEightGpus.issues_at h hr
  have exit := next.exits (List.mem_of_getElem? hs) (List.mem_of_getElem? hj)
  have done := exit.no_more rest
  have len := congrArg List.length done
  have lt := (List.getElem?_eq_some_iff.mp hr).1
  simp at len
  refine ⟨next.exit_alone (no_cancel H.accepts t) (H.exit_free t)
    (List.mem_of_getElem? hs) (List.mem_of_getElem? hj), by omega, ?_⟩
  rw [done] at rest
  obtain rfl : z = b := rest
  exact exit

theorem exit_position {j : Nat} (ho : ownAt H.runs t n k j = some .exit) :
    (H.runs t).length = n+1 ∧ (H.runs t)[n]? = some ⟨[[.exit]],[]⟩ := by
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨r,hr,he⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨rfl,hl,_⟩ := H.last_record hz hr he
  exact ⟨hl,hr⟩

theorem exit_last (he : H.X.ev e = .own t (t,n) k .exit) :
    H.Present t ∧ ∀ {z}, Issues (S.prog.env t) (S.prog.env t).start (H.runs t) z →
      Exited (S.prog.env t) z := by
  obtain ⟨n',j,eq,h⟩ := H.own he
  obtain rfl : n = n' := congrArg Prod.snd eq
  obtain ⟨r,hr,ho⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨?_, fun hz => (H.last_record hz hr ho).2.2⟩
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨rfl,hl,_⟩ := H.last_record hz hr ho
  intro i s l x hx
  rcases Nat.lt_or_ge i n with lt|ge
  · exact H.earlier he (.inl lt) hx
  obtain ⟨v,hv,hx⟩ := Option.bind_eq_some_iff.mp hx
  have := (List.getElem?_eq_some_iff.mp hv).1
  obtain rfl : i = n := by omega
  rw [hr] at hv
  cases hv
  cases k <;> cases j <;> simp at ho
  cases s <;> cases l <;> simp at hx
  subst x
  exact ⟨e,he⟩

theorem Present.params (all : H.Present t) : H.Params t := by
  rintro i r hr ⟨j,p,v,hp,rfl,ne⟩
  have ho : ownAt H.runs t i 0 0 = some (.acc ⟨(List.range p.size).map fun b =>
      (some t.1.val,.byte p.name none b),.read .weak .ret v⟩) := by rw [ownAt,hr]; rfl
  obtain ⟨a,ha⟩ := all ho
  exact ne (H.param_load hp ha)

theorem terminal (clean : ¬H.X.Failed) (he : H.X.ev e = .own t (t,n) k .exit) :
    ∃ T : H.Trace t, T.path.count = T.seq.full.length := by
  obtain ⟨all,exit⟩ := H.exit_last he
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨T,h⟩ := H.trace_of t hz
  exact ⟨T,T.whole all clean ((h (Present.params H all)).2 (Flow.Exited.stuck (exit hz))).2⟩

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.terminal
