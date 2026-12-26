import Tests.PairRoom.Allocators

/-!
# A paired allocation that cannot finish

Use serial existence backwards. No serial execution grants the
third request (`impossible`), so the small test has no complete
serial execution. No step is undefined and the scripts bound every
run, leaving a hang.

On the full file we use the same argument before the last cluster
barrier. No whole serial prefix has passed it. A largest cut can
extend that prefix by at most one step per thread. Thus the stop
is also a stop with the late frees in the program.
-/

namespace Lachesis.PairRoom

open Exist

namespace Sample

variable {test : Sample} {t : Fin 4} {runs : Fin 4 → List (StepOut Front.Loc)}

private theorem unfinished (test : Sample) : ¬SerialRealizable test.core := by
  rintro ⟨runs,hc,hr,E,G,rk,hx,hs⟩
  apply impossible hr hx hs
  intro t
  obtain ⟨s,run,out⟩ := hc.run (hc.not_cancels (no_cancellation test)) t
  rw [(remaining hr run).mp out]
  exact (show ∀ u, third u ≤ (test.script u).length by cases test <;> native_decide) t

private theorem bound (test : Sample) : ∃ n, ∀ s : StopCut test.core, s.weight ≤ n :=
  bound_of_runs ⟨10,fun _ hr _ _ _ _ => bounded hr⟩

private theorem early (a : Exist.Cut (core .barrier)) (t : Fin 4) :
    (a.rs t).length ≤ third t + 1 := by
  by_contra! late
  let G := Realizable.byRank a.full a.rank
  have hx : (core .barrier).Executes a.rs G := a.toPrefix.executes
  have hs := a.toPrefix.serial a.ok
  exact impossible a.toPrefix.runs hx hs
    (issued_of_wait a.toPrefix.runs hx (Gen.admitted hx hs) late)

/-- No line through the last wait inspects the length of the code. -/
private theorem same_step {env : Env Front.Reg Front.Loc} {code} (s : TState Front.Reg)
    (l : Line) (live : l ≠ .exit) (told : Told) (pick : Pick) :
    step {env with code} s told pick none l.instr = step env s told pick none l.instr := by
  cases l <;> first | exact (live rfl).elim | rfl

private theorem original (hr : (core .barrier).Runs runs) {s : TState Front.Reg}
    (run : Run ((core .barrier).env t) ((core .barrier).env t).start (runs t) s)
    (early : (runs t).length ≤ third t + 2) :
    Run ((program .barrier).env t) ((program .barrier).env t).start (runs t) s := by
  obtain ⟨x,rfl⟩ := Flow.of_run run
  suffices ∀ i ≤ (runs t).length,
      Run ((program .barrier).env t) ((program .barrier).env t).start ((runs t).take i) (x.st i) by
    simpa using this _ le_rfl
  intro i hi
  induction i with
  | zero => exact x.start
  | succ i ih =>
    have lt : i < (runs t).length := hi
    have at_ := List.getElem?_eq_getElem lt
    rw [List.take_add_one,at_]
    apply (ih lt.le).snoc
    obtain ⟨hl,hpc⟩ := prefix_pc hr x lt
    have line := List.getElem?_eq_getElem hl
    have bound := lt.trans_le early
    have live : (script .barrier t)[i] ≠ .exit := by
      intro e
      have last : ∀ u, ∀ j : Fin 9, j.val < third u + 2 →
          (script .barrier u)[j.val]? ≠ some .exit := by native_decide
      have small : third t + 2 ≤ 9 := by unfold third; split <;> decide
      exact last t ⟨i,bound.trans_le small⟩ bound (line.trans (congrArg some e))
    have hv := x.step at_
    rw [Valid,hpc,code_at .barrier t line] at hv
    obtain ⟨told,pick,h⟩ := hv
    change (x.st i).pc = ((program .barrier).env t).entry + i at hpc
    rw [Valid,hpc,original_at .barrier t bound line]
    exact ⟨told,pick,(same_step _ _ live ..).symm.trans h⟩

/-- All four threads have events still pending. The same events
and the same restriction therefore witness the stop in the file. -/
theorem full_stop : (program .barrier).Hangs := by
  obtain ⟨cut,final⟩ := stopCut_final (fit .barrier) (defined .barrier) (bound .barrier)
  cases cut with
  | whole p ok =>
    have out := Or.resolve_right final (not_not.mpr (protected_words .barrier p ok.ok))
    exact (unfinished .barrier ⟨p.rs,fun t => ⟨_,p.run t,.inl (out t)⟩,p.runs,_,
      Realizable.byRank p.full p.rank,p.rank,p.executes,p.serial ok.ok⟩).elim
  | joint a p stop done =>
    have short (t : Fin 4) : (p.rs t).length ≤ third t + 2 :=
      (done.next t).trans (Nat.succ_le_succ (early a t))
    have run (t : Fin 4) := original p.runs (p.run t) (short t)
    obtain ⟨hang,out⟩ := p.at_stops stop done.ok done.pending done.each
    refine ⟨p.rs,p.runs.2,_,p.full,p.done stop,_,p.executes,hang,done.quiet (defined .barrier),?_⟩
    intro t
    refine ⟨_,run t,fun h => False.elim ?_⟩
    have eq := (remaining p.runs (p.run t)).mp (out t h)
    have long := (show ∀ u, third u + 2 < (script .barrier u).length by native_decide) t
    exact (not_lt_of_ge (short t)) (eq.symm ▸ long)

end Sample

/-- The two free halves cannot jointly answer the request. -/
theorem hangs : (Sample.program .request).Hangs := by
  by_contra hh
  exact Sample.unfinished .request (serial (Sample.fit .request) (Sample.protected_words .request)
    (Sample.defined .request) (Sample.bound .request) hh)

#print axioms hangs
#print axioms Sample.full_stop

end Lachesis.PairRoom
