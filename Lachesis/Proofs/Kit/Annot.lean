import Proofs.Kit.Step
import Proofs.Kit.Ordinary

/-!
# Kernel proofs: a thread's runs by an annotation of its code

A thread's behaviour is read off its code once, as an annotation: a property `A s rs` of each state `s` a run from the
start reaches together with the records `rs` it emitted, which holds at the start and which every valid step keeps
(`Inv`). Then every run from the start, complete or not, ends where `A` holds (`Inv.run`), so a property of complete
runs is `A` at an exited state, and a property of runs stopped anywhere (what `Prog.Undefined` quantifies over) is `A`
itself; with progress (at every state `A` holds of, not exited, some step is valid) no thread is stuck
(`Prog.not_stuck`, what `¬Prog.Undefined` needs). A loop is a line whose annotation is its invariant. A kernel's
annotation is one invariant per line (`KAnn`): a run that ends exited ends at the exited line's (`KAnn.exited`).

Termination is a bound on the records a run emits. Where a measure `μ` lowers at every step (straight-line code:
`Annot`), no run from the start takes more than `μ` of the start steps (`Annot.bound`). Where a loop's bound is a value
the thread reads from memory, the invariant bounds only runs whose records keep a condition `N` on what they read
(`RunBound`): an execution's facts about the reads then bound the runs it executes. From a bound and progress, a run
whose records keep `N` reaches its exit (`RunBound.exists_complete`). A wait that reads what its round picks uses a
condition on records by position (`exists_until_from_at`, `exists_complete_at`, `RunBound.exists_complete_at`).

The annotation is checked one line at a time, the step lemmas reading each line's valid steps backward (`Facts.lean`,
`Proofs/Kit/Step.lean`) and forward (progress).
-/

namespace Lachesis

set_option linter.unusedSectionVars false

variable {R L : Type} [DecidableEq R]

/-- **An invariant of a thread's runs**: `A` holds at the start with no record emitted, and a valid step from a state
`A` holds of keeps it, the step's record appended. -/
structure Inv (env : Env R L) (A : TState R → List (StepOut L) → Prop) : Prop where
  start : A env.start []
  step : ∀ {s rs r s'}, A s rs → Valid env s r s' → A s' (rs ++ [r])

section Loops

variable {env : Env R L} {A : TState R → List (StepOut L) → Prop}

theorem Inv.run_from (h : Inv env A) : ∀ {s pre rs s''}, A s pre → Run env s rs s'' → A s'' (pre ++ rs)
  | s, pre, [], s'', ha, g => by simp only [Run] at g; subst g; simpa using ha
  | s, pre, r :: rs, s'', ha, ⟨s', hv, g⟩ => by simpa using h.run_from (h.step ha hv) g

/-- **Every run from the start ends where the invariant holds.** -/
theorem Inv.run (h : Inv env A) {rs : List (StepOut L)} {s : TState R} (g : Run env env.start rs s) : A s rs := by
  simpa using h.run_from h.start g

/-- **A kernel's annotation**, from its lines' invariants `ann` over a code of `n` lines: a line at most `n`
(line `n`, past the last, is the exited state's), and that line's invariant. -/
def KAnn (n : Nat) (ann : Nat → TState R → List (StepOut L) → Prop) (s : TState R) (rs : List (StepOut L)) : Prop :=
  s.pc ≤ n ∧ ann s.pc s rs

/-- A run from the start that ends exited ends at the exited line's invariant. -/
theorem KAnn.exited {n : Nat} {ann : Nat → TState R → List (StepOut L) → Prop} (hn : env.code.length = n)
    (h : Inv env (KAnn n ann)) {rs : List (StepOut L)} {s : TState R} (g : Run env env.start rs s) (hx : Exited env s) :
    ann n s rs := by
  obtain ⟨hle, hA⟩ := h.run g
  have : n ≤ s.pc := hn ▸ List.getElem?_eq_none_iff.1 hx
  rwa [show s.pc = n by omega] at hA

/-- A bound on the records of a run from a cut, with a conclusion at its endpoint. -/
def RunBound (env : Env R L) (N : List (StepOut L) → Prop) (B : Nat) (s : TState R)
    (post : List (StepOut L) → TState R → Prop) : Prop :=
  ∀ ⦃rs z⦄, Run env s rs z → N rs → rs.length ≤ B ∧ post rs z

/-- A length bound at the invariant gives a bound on runs from the start. -/
theorem Inv.run_bound {N : List (StepOut L) → Prop} {B : Nat} (h : Inv env A)
    (len : ∀ {s rs}, A s rs → N rs → rs.length ≤ B) :
    RunBound env N B env.start (fun rs z => A z rs) := by
  intro rs z g hn
  have ha := h.run g
  exact ⟨len ha hn, ha⟩

variable {start : TState R}

/-- **A complete run exists along chosen steps**: where `C` holds at the start, at every state the invariant holds of,
not exited, where `C` holds, some valid step keeps `C`, and `C` keeps `N`: one from the start to an exited state, where
`C` holds. -/
theorem RunBound.exists_along {N : List (StepOut L) → Prop} {B : Nat}
    (h : RunBound env N B start (fun rs z => A z rs))
    (C : TState R → List (StepOut L) → Prop) (hN : ∀ s rs, C s rs → N rs) (h0 : C start [])
    (hp : ∀ s rs, A s rs → C s rs → ¬Exited env s → ∃ r s', Valid env s r s' ∧ C s' (rs ++ [r])) :
    ∃ rs s, Run env start rs s ∧ Exited env s ∧ A s rs ∧ C s rs := by
  suffices key : ∀ n s rs, B - rs.length = n → Run env start rs s → C s rs →
      ∃ rs s, Run env start rs s ∧ Exited env s ∧ A s rs ∧ C s rs by
    exact key B start [] (by simp) rfl h0
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s rs hμ g hc
    have ha := (h g (hN _ _ hc)).2
    by_cases hx : Exited env s
    · exact ⟨rs,s,g,hx,ha,hc⟩
    obtain ⟨r,s',hv,hr⟩ := hp s rs ha hc hx
    have g' := g.snoc hv
    have hlen := (h g' (hN _ _ hr)).1
    exact ih _ (by simp at hlen ⊢; omega) s' (rs ++ [r]) rfl g' hr

/-- **A complete run exists** where at every state the invariant holds of, not exited, reached by records satisfying `Q`,
some step is valid whose record satisfies `Q`, and records satisfying `Q` keep `N`: one from the start to an exited
state, every record satisfying `Q` (`exists_along`, `C` reading the records). -/
theorem RunBound.exists_complete {N : List (StepOut L) → Prop} {B : Nat}
    (h : RunBound env N B start (fun rs z => A z rs))
    (Q : StepOut L → Prop) (hN : ∀ rs, (∀ r ∈ rs, Q r) → N rs)
    (hp : ∀ s rs, A s rs → (∀ r ∈ rs, Q r) → ¬Exited env s → ∃ r s', Valid env s r s' ∧ Q r) :
    ∃ rs s, Run env start rs s ∧ Exited env s ∧ A s rs ∧ ∀ r ∈ rs, Q r :=
  h.exists_along (fun _ rs => ∀ r ∈ rs, Q r) (fun _ => hN) (by simp) fun s rs ha hq hx =>
    let ⟨r, s', hv, hr⟩ := hp s rs ha hq hx
    ⟨r, s', hv, fun x hx' => (List.mem_append.1 hx').elim (hq x) fun h' => by simp at h'; subst h'; exact hr⟩

/-- **A complete run reading what each position picks** (`Q` by the record's position: a load's value by where in the
run it comes): where at every state the invariant holds of, not exited, reached by records each satisfying `Q` at its
position, some step is valid whose record satisfies `Q` at the next, and such records keep `N`: one from the start to an
exited state, its record `i` satisfying `Q i` (`exists_along`, `C` reading the records by position). -/
theorem RunBound.exists_complete_at {N : List (StepOut L) → Prop} {B : Nat}
    (h : RunBound env N B start (fun rs z => A z rs))
    (Q : Nat → StepOut L → Prop) (hN : ∀ rs, (∀ i r, rs[i]? = some r → Q i r) → N rs)
    (hp : ∀ s rs, A s rs → (∀ i r, rs[i]? = some r → Q i r) → ¬Exited env s →
      ∃ r s', Valid env s r s' ∧ Q rs.length r) :
    ∃ rs s, Run env start rs s ∧ Exited env s ∧ A s rs ∧ ∀ i r, rs[i]? = some r → Q i r :=
  h.exists_along (fun _ rs => ∀ i r, rs[i]? = some r → Q i r) (fun _ => hN) (by simp) fun s rs ha hq hx =>
    let ⟨r, s', hv, hr⟩ := hp s rs ha hq hx
    ⟨r, s', hv, fun i x hi => by
      rcases Nat.lt_or_ge i rs.length with h' | h'
      · rw [List.getElem?_append_left h'] at hi; exact hq i x hi
      · rw [List.getElem?_append_right h'] at hi
        obtain ⟨h0, rfl⟩ : i - rs.length = 0 ∧ r = x := by cases hk : i - rs.length <;> simp_all
        obtain rfl : i = rs.length := by omega
        exact hr⟩

end Loops

/-- **An annotation of a thread's code**: `A` holds at the start with no record emitted, and a valid step from a state
`A` holds of keeps it, the step's record appended, and lowers `μ`. -/
structure Annot (env : Env R L) (A : TState R → List (StepOut L) → Prop) (μ : TState R → Nat) : Prop where
  start : A env.start []
  step : ∀ {s rs r s'}, A s rs → Valid env s r s' → A s' (rs ++ [r]) ∧ μ s' < μ s

namespace Annot

variable {env : Env R L} {A : TState R → List (StepOut L) → Prop} {μ : TState R → Nat}

theorem run_from (h : Annot env A μ) :
    ∀ {s pre rs s''}, A s pre → Run env s rs s'' → A s'' (pre ++ rs) ∧ rs.length + μ s'' ≤ μ s
  | s, pre, [], s'', ha, g => by simp only [Run] at g; subst g; simpa using ha
  | s, pre, r :: rs, s'', ha, ⟨s', hv, g⟩ => by
    obtain ⟨ha', hμ⟩ := h.step ha hv
    obtain ⟨h1, h2⟩ := run_from h ha' g
    refine ⟨by simpa using h1, ?_⟩
    simp only [List.length_cons]; omega

/-- **Every run from the start ends where the annotation holds**, having taken at most the start's measure less the
end's steps. -/
theorem run (h : Annot env A μ) {rs : List (StepOut L)} {s : TState R} (g : Run env env.start rs s) :
    A s rs ∧ rs.length + μ s ≤ μ env.start := by
  simpa using h.run_from h.start g

/-- **The thread's runs are bounded**: none from the start takes more than `μ env.start` steps. -/
theorem bound (h : Annot env A μ) {rs : List (StepOut L)} {s : TState R} (g : Run env env.start rs s) :
    rs.length ≤ μ env.start := by
  have := (h.run g).2; omega

/-- **A run to an exit or a stop exists from an annotated state** `s` reached by records `pre`, record `i` satisfying
`Q i`, where at every state the annotation holds of, neither exited nor at a stop (`S`), reached by such records, some
step is valid whose record satisfies `Q` at its position: one from `s` to an exited state or a stop, every record `i`
satisfying `Q i`. -/
theorem exists_until_from_at (h : Annot env A μ) (Q : Nat → StepOut L → Prop) (S : TState R → List (StepOut L) → Prop)
    (hp : ∀ s rs, A s rs → (∀ i r, rs[i]? = some r → Q i r) → ¬Exited env s → ¬S s rs →
      ∃ r s', Valid env s r s' ∧ Q rs.length r) :
    ∀ n s pre, μ s ≤ n → A s pre → (∀ i r, pre[i]? = some r → Q i r) →
      ∃ rs s'', Run env s rs s'' ∧ (Exited env s'' ∨ S s'' (pre ++ rs)) ∧ A s'' (pre ++ rs) ∧
        ∀ i r, (pre ++ rs)[i]? = some r → Q i r := by
  intro n
  induction n with
  | zero =>
    intro s pre hμ ha hq
    by_cases hx : Exited env s ∨ S s pre
    · exact ⟨[], s, rfl, by simpa using hx, by simpa using ha, by simpa using hq⟩
    · obtain ⟨r, s', hv, -⟩ := hp s pre ha hq (fun h' => hx (.inl h')) (fun h' => hx (.inr h'))
      have := (h.step ha hv).2; omega
  | succ n ih =>
    intro s pre hμ ha hq
    by_cases hx : Exited env s ∨ S s pre
    · exact ⟨[], s, rfl, by simpa using hx, by simpa using ha, by simpa using hq⟩
    · obtain ⟨r, s', hv, hr⟩ := hp s pre ha hq (fun h' => hx (.inl h')) (fun h' => hx (.inr h'))
      obtain ⟨ha', hlt⟩ := h.step ha hv
      obtain ⟨rs, s'', g, hx'', ha'', hq''⟩ := ih s' (pre ++ [r]) (by omega) ha' (fun i x hx' => by
        rcases Nat.lt_or_ge i pre.length with hi | hi
        · rw [List.getElem?_append_left hi] at hx'; exact hq i x hx'
        · rw [List.getElem?_append_right hi] at hx'
          obtain ⟨h0, rfl⟩ : i - pre.length = 0 ∧ r = x := by
            cases hk : i - pre.length <;> simp_all
          obtain rfl : i = pre.length := by omega
          exact hr)
      exact ⟨r :: rs, s'', ⟨s', hv, g⟩, by simpa using hx'', by simpa using ha'', by simpa using hq''⟩

/-- **A run to an exit or a stop exists from an annotated state** `s` reached by records `pre` satisfying `Q`, where at
every state the annotation holds of, neither exited nor at a stop (`S`), reached by records satisfying `Q`, some step
is valid whose record satisfies `Q`: one from `s` to an exited state or a stop, every record satisfying `Q`
(`exists_until_from_at`, `Q` at every position). -/
theorem exists_until_from (h : Annot env A μ) (Q : StepOut L → Prop) (S : TState R → List (StepOut L) → Prop)
    (hp : ∀ s rs, A s rs → (∀ r ∈ rs, Q r) → ¬Exited env s → ¬S s rs → ∃ r s', Valid env s r s' ∧ Q r) :
    ∀ n s pre, μ s ≤ n → A s pre → (∀ r ∈ pre, Q r) →
      ∃ rs s'', Run env s rs s'' ∧ (Exited env s'' ∨ S s'' (pre ++ rs)) ∧ A s'' (pre ++ rs) ∧ ∀ r ∈ pre ++ rs, Q r :=
  fun n s pre hn ha hq =>
    let ⟨rs, s'', g, hx, ha', hq'⟩ := h.exists_until_from_at (fun _ => Q) S (fun s rs ha hq hx hs =>
      hp s rs ha (fun r hr => let ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr; hq i r hi) hx hs) n s pre hn ha
      (fun _ r hr => hq r (List.mem_iff_getElem?.2 ⟨_, hr⟩))
    ⟨rs, s'', g, hx, ha', fun r hr => let ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr; hq' i r hi⟩

/-- **A run to an exit or a stop exists** where at every state the annotation holds of, neither exited nor at a stop
(`S`), reached by records satisfying `Q`, some step is valid whose record satisfies `Q`: one from the start to an
exited state or a stop, every record satisfying `Q` (`exists_until_from`, from the start). -/
theorem exists_until (h : Annot env A μ) (Q : StepOut L → Prop) (S : TState R → List (StepOut L) → Prop)
    (hp : ∀ s rs, A s rs → (∀ r ∈ rs, Q r) → ¬Exited env s → ¬S s rs → ∃ r s', Valid env s r s' ∧ Q r) :
    ∃ rs s, Run env env.start rs s ∧ (Exited env s ∨ S s rs) ∧ A s rs ∧ ∀ r ∈ rs, Q r := by
  obtain ⟨rs, s, g, hx, ha, hq⟩ := h.exists_until_from Q S hp _ env.start [] le_rfl h.start (by simp)
  exact ⟨rs, s, g, by simpa using hx, by simpa using ha, by simpa using hq⟩

/-- **A complete run exists** where at every state the annotation holds of, not exited, reached by records satisfying
`Q`, some step is valid whose record satisfies `Q`: one from the start to an exited state, every record satisfying
`Q` (`exists_until` with no stop). -/
theorem exists_complete (h : Annot env A μ) (Q : StepOut L → Prop)
    (hp : ∀ s rs, A s rs → (∀ r ∈ rs, Q r) → ¬Exited env s → ∃ r s', Valid env s r s' ∧ Q r) :
    ∃ rs s, Run env env.start rs s ∧ Exited env s ∧ A s rs ∧ ∀ r ∈ rs, Q r := by
  obtain ⟨rs, s, g, hx, ha, hq⟩ := h.exists_until Q (fun _ _ => False) fun s rs ha hq hx _ => hp s rs ha hq hx
  exact ⟨rs, s, g, hx.resolve_right id, ha, hq⟩

/-- **A complete run reading what each position picks** (`exists_complete`, `Q` by the record's position: a wait's
value its round's): one from the start to an exited state, its record `i` satisfying `Q i`. -/
theorem exists_complete_at (h : Annot env A μ) (Q : Nat → StepOut L → Prop)
    (hp : ∀ s rs, A s rs → (∀ i r, rs[i]? = some r → Q i r) → ¬Exited env s →
      ∃ r s', Valid env s r s' ∧ Q rs.length r) :
    ∃ rs s, Run env env.start rs s ∧ Exited env s ∧ A s rs ∧ ∀ i r, rs[i]? = some r → Q i r := by
  obtain ⟨rs, s, g, hx, ha, hq⟩ := h.exists_until_from_at Q (fun _ _ => False)
    (fun s rs ha hq hx _ => hp s rs ha hq hx) _ env.start [] le_rfl h.start (by simp)
  exact ⟨rs, s, g, by simpa using hx, by simpa using ha, by simpa using hq⟩

theorem inv (h : Annot env A μ) : Inv env A := ⟨h.start, fun ha hv => (h.step ha hv).1⟩

end Annot

/-- **No thread is stuck** where each thread's runs follow an annotation, no record of theirs says that its line failed and,
at every state it annotates that has not exited, with the records the runs give the thread, some step is valid. -/
theorem Prog.not_stuck {Th Cta Clu : Type} {host : HostProgram Clu L} {P : Prog Th Cta Clu L R host} {runs : Th → List (StepOut L)}
    {A : Th → TState R → List (StepOut L) → Prop} (ha : ∀ t, Inv (P.env t) (A t)) (quiet : ∀ t, ∀ r ∈ runs t, r.fails = false)
    (hp : ∀ t s, A t s (runs t) → ¬Exited (P.env t) s → ∃ r s', Valid (P.env t) s r s') : ¬P.Stuck runs := by
  rintro ⟨t, s, g, ⟨hx, hn⟩ | ⟨r, hr, hf⟩⟩
  · obtain ⟨r, s', hv⟩ := hp t s ((ha t).run g) hx
    exact hn r s' hv
  · cases (quiet t r hr).symm.trans hf

end Lachesis
