import Proofs.Kit.Sym

/-!
# Progress to exit in code with only forward branches

`Obstructed` is `Prog.Undefined` with "no valid step" widened to "no local path to exit" (`CanExit`: some choices for
every later instruction, ignoring memory and the other threads), so a program not obstructed is not undefined
(`Undefined.obstructed`). Where every branch goes forward (`Forward`, using the symbolic step's frame lemma for
straight-line instructions, including folded polling), a thread with no local exit has a finite local extension to an
instruction with no valid step (`Forward.failure`); that extension need not have a memory execution.
-/

namespace Lachesis.Prog

set_option linter.unusedSectionVars false

variable {L R : Type} [DecidableEq R] {e : Env R L} {s u : TState R} {r : StepOut L}

private def ahead (pc : Nat) : Instr R → Bool
  | .bra t => pc < t
  | .trap | .exit => true
  | i => (Sym.writes i).isSome

def Forward (e : Env R L) : Bool :=
  e.code.zipIdx.all fun ((_,i),pc) => ahead pc i

theorem Forward.step (h : Forward e) (v : Valid e s r u) :
    s.pc < e.code.length ∧ s.pc < u.pc := by
  unfold Valid at v
  cases hc : e.code[s.pc]? with
  | none => rw [hc] at v; exact v.elim
  | some p =>
    obtain ⟨g,i⟩ := p
    rw [hc] at v
    have lt := (List.getElem?_eq_some_iff.mp hc).1
    refine ⟨lt,?_⟩
    rcases post_of_step v with ⟨_,_,_,hs⟩|⟨_,_,rfl⟩
    · have ha : ahead s.pc i := List.all_eq_true.mp h ((g,i),s.pc) (List.mk_mem_zipIdx_iff_getElem?.mpr hc)
      unfold ahead at ha
      split at ha
      · cases hs
        exact of_decide_eq_true ha
      · cases hs
      · cases hs
        exact lt
      · obtain ⟨ds,hw⟩ := Option.isSome_iff_exists.mp ha
        rcases Sym.step_frame hw hs with ⟨hp,_⟩|⟨_,hp,_⟩ <;> rw [hp] <;> omega
    exact Nat.lt_succ_self _

/-- Earlier records cannot outnumber the program counters passed. -/
theorem Forward.length (h : Forward e) {rs} (run : Run e s rs u) : s.pc + rs.length ≤ u.pc := by
  induction rs generalizing s with
  | nil => exact (show u = s from run) ▸ le_rfl
  | cons r rs ih =>
    obtain ⟨v,hv,run⟩ := run
    have := (Forward.step h hv).2
    have := ih run
    rw [List.length_cons]; omega

/-- A run attaining the bound reaches every intermediate line. -/
theorem Forward.visits (h : Forward e) {rs} (run : Run e s rs u)
    (tight : s.pc + rs.length = u.pc) {pc} (lo : s.pc ≤ pc) (hi : pc ≤ u.pc) : ∃ xs v, Run e s xs v ∧ v.pc = pc := by
  induction rs generalizing s with
  | nil =>
    obtain rfl : u = s := run
    exact ⟨[],u,rfl,by omega⟩
  | cons r rs ih =>
    obtain ⟨v,hv,run⟩ := run
    have := (Forward.step h hv).2
    have := Forward.length h run
    rw [List.length_cons] at tight
    rcases lo.eq_or_lt with eq|low
    · exact ⟨[],s,rfl,eq⟩
    obtain ⟨xs,w,hw,eq⟩ := ih run (by omega) (by omega)
    exact ⟨r :: xs,w,⟨v,hv,hw⟩,eq⟩

variable {Th Cta Clu : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] (P : Prog Th Cta Clu L R)

/-- The thread can reach exit from this state given *some* choices for every later instruction, ignoring memory and
the other threads. -/
def CanExit (t : Th) (s : TState R) : Prop :=
  ∃ xs z, Run (P.env t) s xs z ∧ Exited (P.env t) z

/-- `Undefined` with each line that has no step widened to a state from which the thread cannot exit locally. -/
def Obstructed : Prop :=
  ∃ pre : Th → List (StepOut L),
    (∃ t s, Run (P.env t) (P.env t).start (pre t) s ∧ (¬P.CanExit t s ∨ ∃ r ∈ pre t, r.fails = true)) ∧
    ∃ issued,
    (∀ t, ∃ s tail, Run (P.env t) (P.env t).start (pre t) s ∧ issued t = pre t ++ tail ∧
      (tail = [] ∨ ¬P.CanExit t s ∧ Later (P.env t) s tail ∨ ∃ r ∈ pre t, r.fails = true)) ∧
    P.Issued issued ∧
      ∃ (E : Type) (G : Exec (ids Th Cta Clu L) E), P.Executes issued G ∧ G.Admitted

variable {P} {t : Th}

theorem canExit_iff :
    P.CanExit t s ↔ Exited (P.env t) s ∨ ∃ r u, Valid (P.env t) s r u ∧ P.CanExit t u := by
  constructor
  · rintro ⟨_|⟨r,rs⟩,z,h,ex⟩
    · have eq : z = s := h
      exact .inl (eq ▸ ex)
    obtain ⟨u,hv,run⟩ := h
    exact .inr ⟨r,u,hv,rs,z,run,ex⟩
  · rintro (he | ⟨r,u,hv,rs,z,run,ex⟩)
    · exact ⟨[],s,rfl,he⟩
    exact ⟨r :: rs,z,⟨u,hv,run⟩,ex⟩

theorem NoStep.not_canExit (no : NoStep (P.env t) s) : ¬P.CanExit t s := by
  rw [canExit_iff]
  rintro (ex|⟨r,u,hv,_⟩)
  · exact no.1 ex
  exact no.2 r u hv

/-- A thread with no valid step cannot exit locally. -/
theorem Undefined.obstructed (h : P.Undefined) : P.Obstructed := by
  obtain ⟨p,⟨t,s,run,no⟩,rs,hb,he⟩ := h.first
  refine ⟨p,⟨t,s,run,no.imp_left NoStep.not_canExit⟩,rs,fun u => ?_,he⟩
  obtain ⟨a,xs,hr,eq,more,_⟩ := hb u
  exact ⟨a,xs,hr,eq,more.imp_right (.imp_left fun ⟨stuck,hz⟩ => ⟨stuck.not_canExit,hz⟩)⟩

/-- If all paths are finite, absence of an exit gives a finite witness of local failure. -/
theorem Forward.failure (h : Forward (P.env t)) (no : ¬P.CanExit t s) :
    ∃ xs z, Run (P.env t) s xs z ∧ NoStep (P.env t) z := by
  let rank (a : TState R) := (P.env t).code.length - a.pc
  induction s using WellFounded.induction (measure rank).wf with
  | h s ih =>
    by_cases hv : ∃ r u, Valid (P.env t) s r u
    · obtain ⟨r,u,v⟩ := hv
      have dec : rank u < rank s := by
        have := Forward.step h v
        simp only [rank]; omega
      obtain ⟨xs,z,run,stop⟩ := ih u dec fun exit => no (canExit_iff.mpr (.inr ⟨r,u,v,exit⟩))
      exact ⟨r :: xs,z,⟨u,v,run⟩,stop⟩
    exact ⟨[],s,rfl,fun ex => no ⟨[],s,rfl,ex⟩,fun r u v => hv ⟨r,u,v⟩⟩

/-- A local invariant ruling out failure is enough. It need not mention later effects. -/
theorem Forward.exit (h : Forward (P.env t))
    (safe : ∀ xs z, Run (P.env t) (P.env t).start xs z → ¬NoStep (P.env t) z)
    {ys} (run : Run (P.env t) (P.env t).start ys s) : P.CanExit t s := by
  by_contra no
  obtain ⟨xs,z,more,stop⟩ := Forward.failure h no
  exact safe _ z (run.append more) stop

#print axioms Undefined.obstructed
#print axioms Forward.exit

end Lachesis.Prog
