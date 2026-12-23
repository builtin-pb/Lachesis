import Proofs.Exist.Stops

/-!
# What to count at a stop

Each thread has completed a prefix of whole records. At a joint stop a
live thread has also issued one more record, up to the stage where it
waits. The failed conditions belong to the stopped execution alone.
The bound in safety applies to the earlier whole prefix, and we charge
at most one further step per thread.

A whole prefix counts even if a unit overwrote a control word.
Such a write would make the execution invalid. We only need to
schedule further instructions from an intact prefix.
-/

namespace Lachesis.Exist

open Realizable (Answers)

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R}

/-- A stop extends the whole prefix by at most one step on each thread.
The restriction, including every issue's work, answers all its reads.
The next stages wait on its final writes. -/
structure Joint (a : Cut P) (p : Prefix P) (stop : Th → Nat × Nat) : Prop where
  prior : ∀ t, a.rs t <+: p.rs t
  next : ∀ t, (p.rs t).length ≤ (a.rs t).length + 1
  more : ∃ t, (a.rs t).length < (p.rs t).length
  ok : Answers (p.part stop)
  together : p.Together stop
  pending : ∃ t, p.Blocked stop t
  each : ∀ t, p.Blocked stop t ∨
    ((stop t).1 = (p.rs t).length ∧ Exited (P.env t) (p.s t))

/-- An answered prefix can resume with its clocks and credits if
no unit has overwritten an allocator or counter. -/
structure Whole (p : Prefix P) : Prop where
  ok : Answers p.full
  resume : p.Intact → ∃ a : Cut P, a.toPrefix = p

/-- Schedule without committing a record across a failed wait.
Until the joint stop, only whole records have to be kept. -/
inductive StopCut (P : Prog Th Cta Clu L R) where
  | whole (p : Prefix P) (h : Whole p)
  | joint (a : Cut P) (p : Prefix P) (stop : Th → Nat × Nat) (h : Joint a p stop)

def StopCut.prefix : StopCut P → Prefix P
  | .whole p _ => p
  | .joint _ p _ _ => p

def StopCut.weight (s : StopCut P) : Nat := ∑ t, (s.prefix.rs t).length

/-- Scheduling ends on exit, a joint stop or a write that prevents
the prefix from continuing. The last case contradicts safety. -/
def StopCut.Final : StopCut P → Prop
  | .whole p _ => (∀ t, Exited (P.env t) (p.s t)) ∨ ¬p.Intact
  | .joint .. => True

theorem stopCut_nil (fit : Fit P) : ∃ s : StopCut P, s.weight = 0 :=
  ⟨.whole (initial fit).toPrefix ⟨(initial fit).ok,fun _ => ⟨initial fit,rfl⟩⟩,
    by simp [StopCut.weight,StopCut.prefix,initial]⟩

/-- At the final cut we only need protection of the cut's own words. -/
theorem StopCut.outcome {s : StopCut P} (h : s.Final)
    (clean : Answers s.prefix.full → s.prefix.Intact) :
    (Answers s.prefix.full ∧ ∀ t, Exited (P.env t) (s.prefix.s t)) ∨ P.Hangs := by
  cases s with
  | whole p hp =>
    have exit := Or.resolve_right h (not_not.mpr (clean hp.ok))
    exact .inl ⟨hp.ok,exit⟩
  | joint a p stop done =>
    obtain ⟨hang,out⟩ := p.at_stops stop done.ok done.together done.pending done.each
    exact .inr ⟨p.rs,p.runs.2,_,p.full,p.done stop,_,p.executes,hang,fun t =>
      ⟨_,p.run t,fun h => .inl (out t h)⟩⟩

theorem stopCut_end {s : StopCut P} (h : s.Final)
    (clean : Answers s.prefix.full → s.prefix.Intact) : SerialRealizable P ∨ P.Hangs := by
  refine (StopCut.outcome h clean).imp_left ?_
  rintro ⟨ok,exit⟩
  let p := s.prefix
  exact ⟨p.rs,fun t => ⟨_,p.run t,.inl (exit t)⟩,p.runs,_,Realizable.byRank p.full p.rank,
    p.rank,p.executes,p.serial ok⟩

/-- Only a bound on admitted prefixes is used here. -/
theorem bound_of_runs (bounded : ∃ n, ∀ runs, P.Runs runs →
    ∀ (E : Type) (G : Exec (ids Th Cta Clu L) E), P.Executes runs G → G.Admitted →
      ∀ t, (runs t).length ≤ n) : ∃ n, ∀ s : StopCut P, s.weight ≤ n := by
  obtain ⟨n,h⟩ := bounded
  have limit (p : Prefix P) (ok : Answers p.full) : ∀ t, (p.rs t).length ≤ n := by
    obtain ⟨hr,E,G,hx,ha⟩ := p.sound ok
    exact h _ hr E G hx ha
  refine ⟨∑ _ : Th, (n+1), fun s => ?_⟩
  unfold StopCut.weight
  refine Finset.sum_le_sum fun t _ => ?_
  cases s with
  | whole p hp => exact (limit p hp.ok t).trans (Nat.le_succ _)
  | joint a p stop done => exact (done.next t).trans (Nat.succ_le_succ (limit a.toPrefix a.ok t))

theorem stopCut_bound (safe : P.Safe) : ∃ n, ∀ s : StopCut P, s.weight ≤ n := by
  obtain ⟨n,h⟩ := safe.2.1
  exact bound_of_runs ⟨n,fun runs hr E G hx ha => (h runs hr E G hx ha).1⟩

#print axioms stopCut_nil
#print axioms stopCut_end
#print axioms stopCut_bound

end Lachesis.Exist
