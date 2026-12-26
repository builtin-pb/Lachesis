import Proofs.Exist.Exhaust

/-!
# A safe program has a complete serial run

At a whole prefix, try a step of each live thread. If no step can
return by itself, collect the polls, warp meetings and CTA barriers.
They can return in groups, meet with a failure, or give a single stopped
execution in which every live thread waits.

A stop cut counts the waiting records too. Each thread can contribute
at most one of these beyond a prefix with an admitted execution, so
safety gives a bound. A largest cut is final. A unit overwriting a
counter or allocator would give an invalid execution. Safety excludes
this and the hang, leaving only a complete run.

The hypotheses on the launch and the individual instructions are in
`Fit`. For decoded launches, `fit_of_tiled` supplies them from the
launch geometry, barrier counts, tensor maps and poll addresses.

A caller can keep an invariant of the prefixes, for instance a register
tape with consistent picks for approximate instructions. Keep the
actual wave of new records through both growth and a joint stop.
-/

namespace Lachesis.Exist

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R}

/-- For an independent line we may choose any legal replay that keeps
the invariant. Once every live line is dependent, a returning group
or the final stalled wave must also keep it. -/
structure Invariant (Q : Prefix P → Prop) : Prop where
  single : ∀ a : Cut P, Q a.toPrefix → ∀ t g i,
    (P.env t).code[(a.s t).pc]? = some (g,i) →
    (g.eval (P.env t) (a.s t) = some false ∨ independent i) →
    ∀ r z, Valid (P.env t) (a.s t) r z →
      ∃ w : Wave a, w.group.Nonempty ∧ Whole w.extended ∧ Q w.extended
  group : ∀ a : Cut P, Q a.toPrefix →
    (∀ t g i, (P.env t).code[(a.s t).pc]? = some (g,i) → independent i = false) →
    ∀ w : Wave a, Q w.extended

variable {Q : Prefix P → Prop}

/-- While a thread is live and each live thread has a step, some wave of whole records keeps the invariant, or one holds
a record that says its line failed, or the live threads can only stop together. -/
theorem Invariant.next (keep : Invariant Q) (a : Cut P) (holds : Q a.toPrefix)
    (choices : ∀ u, ¬Exited (P.env u) (a.s u) → ∃ r z, Valid (P.env u) (a.s u) r z)
    (live : ∃ t, ¬Exited (P.env t) (a.s t)) :
    (∃ w : Wave a, w.group.Nonempty ∧ Whole w.extended ∧ Q w.extended) ∨
      (∃ w : Wave a, Q w.extended ∧ Realizable.Answers w.extended.full ∧ ∃ t, ∃ r ∈ w.rs t, r.fails = true) ∨
      ∃ w : Wave a, Q w.extended ∧ w.Stalls := by
  by_cases no : ∃ w : Wave a, w.group.Nonempty ∧ Whole w.extended ∧ Q w.extended
  · exact .inl no
  right
  have active : ∀ u g i, (P.env u).code[(a.s u).pc]? = some (g,i) →
      g.eval (P.env u) (a.s u) = some true ∧ independent i = false := by
    intro u g i line
    obtain ⟨r,z,hv⟩ := choices u (by unfold Exited; rw [line]; simp)
    have notOrd : ¬(g.eval (P.env u) (a.s u) = some false ∨ independent i) :=
      fun h => no (keep.single a holds u g i line h r z hv)
    unfold Valid at hv
    rw [line] at hv
    rcases post_of_step hv with ⟨on_,_⟩ | ⟨off,_⟩
    · exact ⟨on_,Bool.eq_false_iff.mpr fun h => notOrd (.inr h)⟩
    · exact (notOrd (.inl off)).elim
  have group := keep.group a holds fun t g i line => (active t g i line).2
  have none : ¬Grows a := fun ⟨w,ne,whole⟩ => no ⟨w,ne,whole,group w⟩
  exact (waiting a.fit a none choices active live).imp (fun ⟨w,h⟩ => ⟨w,group w,h⟩) fun ⟨w,h⟩ => ⟨w,group w,h⟩

/-- **From any cut to its end**: where every prefix with the invariant gives its live threads a step, names the maps its
launch places, keeps the control words, holds no failure and is bounded, the cut grows to one where all threads have
exited or the live ones can only stop together. -/
theorem Invariant.finish (keep : Invariant Q)
    (steps : ∀ p : Prefix P, Q p → Realizable.Answers p.full → ∀ t, ¬Exited (P.env t) (p.s t) → ∃ r z, Valid (P.env t) (p.s t) r z)
    (placed : ∀ p : Prefix P, Q p → Realizable.Answers p.full → ∀ t, PlacedAt (P.env t) (p.s t))
    (intact : ∀ p : Prefix P, Q p → Realizable.Answers p.full → p.Intact)
    (fine : ∀ p : Prefix P, Q p → Realizable.Answers p.full → ∀ t, ∀ r ∈ p.rs t, r.fails ≠ true)
    {n : Nat} (bound : ∀ p : Prefix P, Q p → Realizable.Answers p.full → ∑ t, (p.rs t).length ≤ n)
    (a : Cut P) (holds : Q a.toPrefix) :
    ∃ b : Cut P, Q b.toPrefix ∧ ((∀ t, Exited (P.env t) (b.s t)) ∨ ∃ w : Wave b, Q w.extended ∧ w.Stalls) := by
  generalize hm : n - ∑ t, (a.rs t).length = m
  induction m using Nat.strong_induction_on generalizing a with
  | ind m ih =>
    by_cases live : ∀ t, Exited (P.env t) (a.s t)
    · exact ⟨a,holds,.inl live⟩
    rcases keep.next a holds (steps _ holds a.ok) (not_forall.mp live) with
      ⟨w,ne,whole,hq⟩ | ⟨w,hq,ok,u,r,hr,fault⟩ | stop
    · obtain ⟨b,hb⟩ := whole.resume (intact _ hq whole.ok) (placed _ hq whole.ok)
      obtain ⟨t,more⟩ := w.longer ne
      have lt : ∑ t, (a.rs t).length < ∑ t, (b.rs t).length := by
        rw [hb]
        exact Finset.sum_lt_sum (fun j _ => (w.prefixes j).length_le) ⟨t,Finset.mem_univ _,more⟩
      have le := bound b.toPrefix (hb ▸ hq) b.ok
      exact ih _ (by omega) b (hb ▸ hq) rfl
    · exact (fine _ hq ok u r hr fault).elim
    · exact ⟨a,holds,.inr stop⟩

theorem Invariant.grow (keep : Invariant Q) (maps : PlacedMaps P) (s : StopCut P) (holds : Q s.prefix) (live : ¬s.Final) :
    (∃ s' : StopCut P, s.weight < s'.weight ∧ Q s'.prefix) ∨ P.Undefined := by
  classical
  cases s with
  | joint _ _ _ _ => exact (live trivial).elim
  | whole p served =>
    obtain ⟨open_,clean⟩ := not_or.mp live
    obtain ⟨a,rfl⟩ := served.resume (not_not.mp clean) (maps.placed p served.ok)
    by_cases hu : P.Undefined
    · exact .inr hu
    left
    have lt {p : Prefix P} (pre : ∀ t, a.rs t <+: p.rs t)
        (more : ∃ t, (a.rs t).length < (p.rs t).length) :
        ∑ t, (a.rs t).length < ∑ t, (p.rs t).length := by
      obtain ⟨t,ht⟩ := more
      exact Finset.sum_lt_sum (fun j _ => (pre j).length_le) ⟨t,Finset.mem_univ _,ht⟩
    rcases keep.next a holds (fun u => a.enabled a.ok hu (t := u)) (not_forall.mp open_) with
      ⟨w,ne,whole,hq⟩ | ⟨w,_,ok,u,r,hr,fault⟩ | ⟨w,hq,stalls⟩
    · exact ⟨.whole w.extended whole,lt (p := w.extended) w.prefixes (w.longer ne),hq⟩
    · exact (hu (w.extended.undefined ok hr fault)).elim
    · have done := stalls.joint
      exact ⟨.joint a w.extended w.stop done,lt done.prior done.more,hq⟩

/-- Take the maximum only over cuts with the required history. -/
theorem Invariant.maximal (keep : Invariant Q) (maps : PlacedMaps P) (s₀ : StopCut P) (start : Q s₀.prefix)
    (hu : ¬P.Undefined) (bound : ∃ n, ∀ s : StopCut P, s.weight ≤ n) :
    ∃ s : StopCut P, Q s.prefix ∧ s.Final := by
  classical
  obtain ⟨n,le⟩ := bound
  let f (k : Nat) := ∃ s : StopCut P, Q s.prefix ∧ s.weight = k
  obtain ⟨s,hq,hs⟩ := Nat.findGreatest_spec (P := f) (le s₀) ⟨s₀,start,rfl⟩
  refine ⟨s,hq,?_⟩
  by_contra live
  obtain ⟨u,gt,h⟩ := (keep.grow maps s hq live).resolve_right hu
  rw [hs] at gt
  exact (not_lt_of_ge (Nat.le_findGreatest (le u) ⟨u,h,rfl⟩)) gt

/-- The invariant is available on the very prefix whose execution is
admitted, with the terminal state of each thread. -/
theorem Invariant.complete (keep : Invariant Q) (fit : Fit P)
    (start : Q (initial fit.toBasis (fit.maps.placed _ (nothing_answers fit.toBasis))).toPrefix) (safe : P.Safe) :
    ∃ p : Prefix P, Q p ∧ Realizable.Answers p.full ∧ ∀ t, Exited (P.env t) (p.s t) := by
  let a := initial fit.toBasis (fit.maps.placed _ (nothing_answers fit.toBasis))
  obtain ⟨s,hq,last⟩ := keep.maximal fit.maps (.whole a.toPrefix ⟨a.ok,fun _ _ => ⟨a,rfl⟩⟩)
    start safe.parts.1 (stopCut_bound safe)
  exact ⟨s.prefix,hq,(StopCut.outcome safe.parts.1 last (protection_of_safe safe s.prefix)).resolve_right safe.2⟩

private theorem unrestricted : Invariant (P := P) (fun _ => True) where
  single a _ _ _ _ line off _ _ hv := by
    obtain ⟨w,ne,whole⟩ := ordinary a.fit a line off hv
    exact ⟨w,ne,whole,trivial⟩
  group _ _ _ _ := trivial

/-- A nonfinal cut of a fit program can include at least one more
record, unless an admitted prefix witnesses undefined behavior. -/
theorem stopCut_grow (maps : PlacedMaps P) (s : StopCut P) (live : ¬s.Final) :
    (∃ s' : StopCut P, s.weight < s'.weight) ∨ P.Undefined :=
  (unrestricted.grow maps s trivial live).imp_left fun ⟨u,lt,_⟩ => ⟨u,lt⟩

/-- A largest cut of a defined program is final. -/
theorem stopCut_final (fit : Fit P) (hu : ¬P.Undefined)
    (bound : ∃ n, ∀ s : StopCut P, s.weight ≤ n) : ∃ s : StopCut P, s.Final := by
  obtain ⟨s₀,_⟩ := stopCut_nil fit.toBasis (fit.maps.placed _ (nothing_answers fit.toBasis))
  obtain ⟨s,_,last⟩ := unrestricted.maximal fit.maps s₀ trivial hu bound
  exact ⟨s,last⟩

/-- With protected counters and allocators, only three parts of safety
are needed. There is no undefined prefix, no hang, and the lengths
on admitted prefixes are bounded. -/
theorem serial (fit : Fit P) (guarded : Protection P) (hu : ¬P.Undefined)
    (bound : ∃ n, ∀ s : StopCut P, s.weight ≤ n) (hh : ¬P.Hangs) : SerialRealizable P := by
  obtain ⟨s,h⟩ := stopCut_final fit hu bound
  exact (stopCut_end hu h (guarded s.prefix)).resolve_right hh

/-- Complete runs with an execution in rank order. -/
theorem serial_of_safe (fit : Fit P) (safe : P.Safe) : SerialRealizable P :=
  serial fit (protection_of_safe safe) safe.parts.1 (stopCut_bound safe) safe.2

omit [Fintype Th] in
theorem SerialRealizable.admitted (run : SerialRealizable P) : Realizable P := by
  obtain ⟨runs,hc,hr,E,G,rk,hx,hs⟩ := run
  exact ⟨runs,hc,hr.issued,E,G,hx,Gen.admitted hx hs⟩

/-- Every fit, safe program has complete runs with an admitted execution. -/
theorem realizable_of_safe (fit : Fit P) (safe : P.Safe) : Realizable P :=
  (serial_of_safe fit safe).admitted

#print axioms protection_of_safe
#print axioms stopCut_grow
#print axioms stopCut_final
#print axioms serial
#print axioms serial_of_safe
#print axioms SerialRealizable.admitted
#print axioms realizable_of_safe

end Lachesis.Exist
