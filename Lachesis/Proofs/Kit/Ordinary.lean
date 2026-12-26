import Proofs.Kit.Failing
import Proofs.Kit.StepReads

/-!
# What threads issue, read as runs up to a first failure

The model judges what threads issue past lines that fail (`Prog.Issued`). A proof may speak of runs instead, whose lines
all have a step (`Prog.Runs`), once it has shown that no execution reaches a failure (`¬Prog.Undefined`): `Prog.safe_of`.
Such a failure has a first one in some thread: a run that stops where the line has no step, or whose last line says in
its record that it failed (`Prog.Stuck`), and what the threads issue from there (`Prog.Undefined.first`).
-/

namespace Lachesis

variable {R L : Type} [DecidableEq R] {env : Env R L} {s u : TState R}

theorem Run.take {s z : TState R} {rs : List (StepOut L)}
    (h : Run env s rs z) (i : Nat) : ∃ u, Run env s (rs.take i) u := by
  induction i generalizing s rs with
  | zero => exact ⟨s,by rw [List.take_zero]; rfl⟩
  | succ i ih =>
    cases rs with
    | nil => exact ⟨z,h⟩
    | cons r rs =>
      obtain ⟨u,hv,hr⟩ := h
      obtain ⟨v,hg⟩ := ih hr
      exact ⟨v,u,hv,hg⟩

/-- The record of a line that fails says so. -/
theorem Fails.fail {r : StepOut L} (h : Fails env s r u) : r.fails = true := by cases h <;> simp

/-- The thread has not exited, and its line has no step, so it fails (`Fails`). -/
def Prog.NoStep (env : Env R L) (s : TState R) : Prop := ¬Exited env s ∧ ∀ r y, ¬Valid env s r y

/-- **A line that fails (`Fails`) has no step.** -/
theorem Fails.noStep {r : StepOut L} (h : Fails env s r u) : Prog.NoStep env s := by
  cases h with
  | error _ line stuck | unset line stuck => exact ⟨by simp [Exited, line], stuck⟩

/-- **What a line that fails records**: its failure alone, or, where registers never written stop it, what its step from
other registers records too. -/
theorem Fails.record {r : StepOut L} (h : Fails env s r u) :
    r = .fail ⟨[], []⟩ ∨ ∃ regs q b, Valid env { s with regs } q b ∧ r = q.fail := by
  cases h with
  | error => exact .inl rfl
  | unset _ _ _ does => exact .inr ⟨_, _, _, does, rfl⟩

/-- **Past a line without a step whose operands all hold numbers**: only its failure is recorded, and the thread is at the
next line, or, where the line holds what follows, at its end; the registers the line writes hold numbers, the others what
they held. Only a register never written lets a line without a step do more (`Fails.unset`). -/
theorem Fails.of_set {r : StepOut L} {g : Guard R} {i : Instr R} (h : Fails env s r u)
    (line : env.code[s.pc]? = some (g, i)) (set : ∀ a ∈ Guard.srcs g ++ i.srcs, (s.val env a).isSome) :
    r = ⟨[[.fail]], []⟩ ∧ u = { s with pc := if i.holds then env.code.length else s.pc + 1, regs := u.regs } ∧
      ∀ d, if d ∈ i.dsts then (u.regs d).isSome else u.regs d = s.regs d := by
  cases h with
  | error _ line' =>
    cases line.symm.trans line'
    exact ⟨rfl, rfl, fun d => by simp only [TState.past]; split <;> simp⟩
  | @unset _ _ _ _ full _ line' stuck fill does =>
    cases line.symm.trans line'
    simp only [Valid, line] at does stuck
    obtain ⟨told, pick, does⟩ := does
    have := step_congr (env := env) (s := s) (regs := full) (told := told) (pick := pick) fun a ha => by
      have := set a ha
      cases a with
      | reg r | disp r => cases hn : s.regs r <;> simp_all [TState.val]
      | _ => rfl
    rw [does] at this
    obtain ⟨⟨r', b'⟩, h⟩ := Option.isSome_iff_exists.1 this.symm
    exact absurd ⟨told, pick, h⟩ (stuck r' b')

namespace Prog

/-- What a thread may issue from `s`. -/
def Later (env : Env R L) (s : TState R) (rs : List (StepOut L)) : Prop := ∃ z, Issues env s rs z

/-- The thread's run of records `rs`, ending at `s`, has come to a failure: the line there has no step, or a record says
that its line failed. -/
def Halt (env : Env R L) (rs : List (StepOut L)) (s : TState R) : Prop := NoStep env s ∨ ∃ r ∈ rs, r.fails = true

/-- What a thread issues past the failure its run `rs`, ending at `s`, has come to. -/
def Past (env : Env R L) (rs : List (StepOut L)) (s : TState R) (tail : List (StepOut L)) : Prop :=
  NoStep env s ∧ Later env s tail ∨ ∃ r ∈ rs, r.fails = true

theorem Past.halt {rs tail : List (StepOut L)} (h : Past env rs s tail) : Halt env rs s := h.imp_left And.left

/-- Code no step of which says that its line failed (`Instr.quiet`) comes to a failure only at a line without a step. -/
theorem Halt.noStep {rs : List (StepOut L)} (h : Halt env rs u) (run : Run env s rs u) (quiet : ∀ gi ∈ env.code, gi.2.quiet = true) :
    NoStep env u := h.resolve_right fun ⟨r, m, f⟩ => by cases (Run.quiet quiet run r m).symm.trans f

theorem Past.noStep {rs tail : List (StepOut L)} (h : Past env rs u tail) (run : Run env s rs u) (quiet : ∀ gi ∈ env.code, gi.2.quiet = true) :
    NoStep env u ∧ Later env u tail := h.resolve_right fun ⟨r, m, f⟩ => by cases (Run.quiet quiet run r m).symm.trans f

/-- **What a thread issues is a run, or a run and what it issues from the first line that failed**: the run ends where the
line has no step, or with a record that says its line failed. -/
theorem _root_.Lachesis.Issues.split {rs : List (StepOut L)} : ∀ {s}, Issues env s rs u →
    ∃ pre tail v, rs = pre ++ tail ∧ Run env s pre v ∧
      (tail = [] ∨ Past env pre v tail) ∧ ∀ r ∈ pre.dropLast, r.fails = false := by
  induction rs with
  | nil => exact fun {s} h => ⟨[], [], s, rfl, rfl, .inl rfl, nofun⟩
  | cons r rs ih =>
    rintro s ⟨v, h, k⟩
    by_cases f : r.fails = true
    · rcases h with h | h
      · exact ⟨[r], rs, v, rfl, ⟨v, h, rfl⟩, .inr (.inr ⟨r, .head _, f⟩), nofun⟩
      · exact ⟨[], r :: rs, s, rfl, rfl, .inr (.inl ⟨h.noStep, u, v, .inr h, k⟩), nofun⟩
    · obtain ⟨pre, tail, w, rfl, hr, l, q⟩ := ih k
      refine ⟨r :: pre, tail, w, rfl, ⟨v, h.resolve_right fun h => f h.fail, hr⟩,
        l.imp_right (.imp_right fun ⟨q, m, f⟩ => ⟨q, .tail _ m, f⟩), ?_⟩
      cases pre with
      | nil => exact nofun
      | cons => exact List.forall_mem_cons.2 ⟨by simpa using f, q⟩

variable {Th Cta Clu : Type} [Inhabited Cta] {host : HostProgram Clu L}

/-- A run leaves a thread at a line with no step, or holds a record that says its line failed. -/
def Stuck (P : Prog Th Cta Clu L R host) (runs : Th → List (StepOut L)) : Prop :=
  ∃ t s, Run (P.env t) (P.env t).start (runs t) s ∧ Halt (P.env t) (runs t) s

variable {P : Prog Th Cta Clu L R host} {E : Type} {G : Exec (ids Th Cta Clu L host) E} {rs : Th → List (StepOut L)}

/-- An undefined program's first failures: runs from the starts, one of them stuck, each up to its first failure, extended
by what the threads issue past it to records with an admitted execution, in which a line failed. -/
theorem Undefined.cut (h : P.Undefined) : ∃ runs issued, P.Issued issued ∧ P.Stuck runs ∧
    (∀ t, ∃ s tail, Run (P.env t) (P.env t).start (runs t) s ∧ issued t = runs t ++ tail ∧
      (tail = [] ∨ Past (P.env t) (runs t) s tail) ∧ ∀ r ∈ (runs t).dropLast, r.fails = false) ∧
      ∃ (E : Type) (G : Exec (ids Th Cta Clu L host) E), P.Executes issued G ∧ G.Admitted ∧ G.Failed := by
  obtain ⟨rs, hr, E, G, hx, ha, hf⟩ := h
  choose u hu using hr.1
  choose pre tail s he hp hl hq using fun t => (hu t).split
  refine ⟨pre, rs, hr, ?_, fun t => ⟨s t, tail t, hp t, he t, hl t, hq t⟩, E, G, hx, ha, hf⟩
  obtain ⟨t, r, hm, st, hst, hx'⟩ := hx.failed_iff.1 hf
  refine ⟨t, s t, hp t, (hl t).elim (fun h => .inr ⟨r, ?_, StepOut.fails_iff.2 ⟨st, hst, hx'⟩⟩) Past.halt⟩
  rwa [he t, h, List.append_nil] at hm

/-- **An undefined program's first failure** (`Undefined.cut`): one of the runs is stuck. -/
theorem Undefined.first (h : P.Undefined) : ∃ runs, P.Stuck runs ∧ ∃ issued,
    (∀ t, ∃ s tail, Run (P.env t) (P.env t).start (runs t) s ∧ issued t = runs t ++ tail ∧
      (tail = [] ∨ Past (P.env t) (runs t) s tail) ∧ ∀ r ∈ (runs t).dropLast, r.fails = false) ∧
    P.Issued issued ∧
      ∃ (E : Type) (G : Exec (ids Th Cta Clu L host) E), P.Executes issued G ∧ G.Admitted :=
  let ⟨runs, issued, hi, hst, hb, E, G, hx, ha, _⟩ := h.cut
  ⟨runs, hst, issued, hb, hi, E, G, hx, ha⟩

/-- What a run records, and what the thread issues after it. -/
theorem later_prepend {xs ys : List (StepOut L)} (hr : Run env s xs u) (hy : Later env u ys) : Later env s (xs ++ ys) :=
  hy.imp fun _ h => RunBy.append hr.issues h

/-- Runs are what their threads issue. -/
theorem runs_later (h : ∀ t, ∃ s, Run (P.env t) (P.env t).start (rs t) s) (t : Th) :
    Later (P.env t) (P.env t).start (rs t) := (h t).imp fun _ => Run.issues

theorem Runs.later (h : P.Runs rs) : ∀ t, Later (P.env t) (P.env t).start (rs t) := runs_later h.1

/-- The same, the records whole: each thread issues them from its start. -/
theorem Undefined.issued (h : P.Undefined) :
    ∃ runs issued, (∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s) ∧ P.Issued issued ∧ (∀ t, runs t <+: issued t) ∧
      P.Stuck runs ∧ ∃ (E : Type) (G : Exec (ids Th Cta Clu L host) E), P.Executes issued G ∧ G.Admitted := by
  obtain ⟨runs, issued, hi, hst, hb, E, G, hx, ha, _⟩ := h.cut
  exact ⟨runs, issued, fun t => (hb t).imp fun _ ⟨_, hr, _⟩ => hr, hi, fun t => let ⟨_, tail, _, e, _⟩ := hb t; ⟨tail, e.symm⟩, hst, E, G, hx, ha⟩

/-- No line of an admitted execution of a program that is not undefined failed. -/
theorem Issued.not_failed (hu : ¬P.Undefined) (h : P.Issued rs) (hx : P.Executes rs G) (ha : G.Admitted) : ¬G.Failed :=
  fun hf => hu ⟨rs, h, E, G, hx, ha, hf⟩

/-- What a thread issues in a program that is not undefined is a run. -/
theorem Issued.runs (hu : ¬P.Undefined) (h : P.Issued rs) (hx : P.Executes rs G) (ha : G.Admitted) : P.Runs rs := by
  refine ⟨fun t => (h.1 t).elim fun z hz => ?_, h.2⟩
  have quiet := hx.quiet (h.not_failed hu hx ha) t
  obtain ⟨pre, tail, v, e, hr, rfl | ⟨no, y, hy⟩ | ⟨r, hm, hf⟩, -⟩ := hz.split
  · exact ⟨v, by simpa [e] using hr⟩
  · obtain _ | ⟨r, tail⟩ := tail
    · exact ⟨v, by simpa [e] using hr⟩
    obtain ⟨_, hv, -⟩ := hy
    cases (quiet r (by simp [e])).symm.trans (hv.resolve_left (no.2 _ _)).fail
  · cases (quiet r (by simp [e, hm])).symm.trans hf

/-- **A program is safe** where no execution reaches a failure, its runs are bounded and right (no line of theirs having
failed), and it does not hang. -/
theorem safe_of (hu : ¬P.Undefined)
    (h : ∃ n, ∀ runs, P.Runs runs → ∀ (E : Type) (G : Exec (ids Th Cta Clu L host) E), P.Executes runs G → G.Admitted → ¬G.Failed →
      (∀ t, (runs t).length ≤ n) ∧ ¬G.Wrong ∧ (P.Complete runs → ¬G.Faulty)) (hh : ¬P.Hangs) : P.Safe :=
  ⟨h.imp fun _ k runs hr E G hx ha => k runs (hr.runs hu hx ha) E G hx ha (hr.not_failed hu hx ha), hh⟩

/-- **What a safe program gives**: the parts `safe_of` takes. -/
theorem Safe.parts (h : P.Safe) : ¬P.Undefined ∧
    (∃ n, ∀ runs, P.Runs runs → ∀ (E : Type) (G : Exec (ids Th Cta Clu L host) E), P.Executes runs G → G.Admitted →
      (∀ t, (runs t).length ≤ n) ∧ ¬G.Wrong ∧ (P.Complete runs → ¬G.Faulty)) ∧ ¬P.Hangs :=
  ⟨fun hu => hu.not_safe h, h.1.imp fun _ k runs hr => k runs hr.issued, h.2⟩

/-- A record a thread issues where its line has no step shows the program undefined. -/
theorem Undefined.of_later (h : P.Issued rs) (hx : P.Executes rs G) (ha : G.Admitted) {t : Th} {pre tail : List (StepOut L)}
    {s : TState R} (he : rs t = pre ++ tail) (no : NoStep (P.env t) s) (l : Later (P.env t) s tail) (ne : tail ≠ []) :
    P.Undefined := by
  obtain _ | ⟨r, tail⟩ := tail
  · exact (ne rfl).elim
  obtain ⟨_, u, hv, -⟩ := l
  exact ⟨rs, h, E, G, hx, ha, hx.failed_iff.2 ⟨t, r, by simp [he], StepOut.fails_iff.1 (hv.resolve_left (no.2 _ _)).fail⟩⟩

/-- A thread that has a record is of a cluster that no request cancels. -/
theorem Scheduled.live (h : P.Scheduled rs) {t : Th} (ne : rs t ≠ []) (u : Th) (i : Nat) :
    ¬P.Cancels rs u i (P.clu (P.cta t)) := fun hc => ne ((h.2.2 u i _ hc).2 t rfl)

/-- The judgment on runs alone: a line of an admitted execution failed, or one stops at a line that has no step. Its thread's cluster is not
cancelled, since the threads of a cancelled one issue nothing (`Scheduled`), a failure included. -/
def OrdinaryFailure (P : Prog Th Cta Clu L R host) : Prop :=
  ∃ rs, P.Runs rs ∧ ∃ (E : Type) (G : Exec (ids Th Cta Clu L host) E), P.Executes rs G ∧ G.Admitted ∧ (G.Failed ∨
    ∃ t s, Run (P.env t) (P.env t).start (rs t) s ∧ NoStep (P.env t) s ∧ ∀ t' i, ¬P.Cancels rs t' i (P.clu (P.cta t)))

/-- An ordinary failure of code no step of which says that its line failed is a thread at a line without a step. -/
theorem OrdinaryFailure.stuck (h : P.OrdinaryFailure) (quiet : ∀ t, ∀ gi ∈ (P.env t).code, gi.2.quiet = true) :
    ∃ rs, P.Runs rs ∧ (∃ t s, Run (P.env t) (P.env t).start (rs t) s ∧ NoStep (P.env t) s ∧ ∀ t' i, ¬P.Cancels rs t' i (P.clu (P.cta t))) ∧
      ∃ (E : Type) (G : Exec (ids Th Cta Clu L host) E), P.Executes rs G ∧ G.Admitted := by
  obtain ⟨rs, hr, E, G, hx, ha, hf | h⟩ := h
  · obtain ⟨t, r, hm, st, hs, hf⟩ := hx.failed_iff.1 hf
    obtain ⟨s, run⟩ := hr.1 t
    cases (Run.quiet (quiet t) run r hm).symm.trans (StepOut.fails_iff.2 ⟨st, hs, hf⟩)
  · exact ⟨rs, hr, h, E, G, hx, ha⟩

/-- Runs of an admitted execution with a thread come to a failure, its cluster not cancelled, show an ordinary one. -/
theorem Halt.ordinary (hr : P.Runs rs) (hx : P.Executes rs G) (ha : G.Admitted) {t : Th} {s : TState R}
    (run : Run (P.env t) (P.env t).start (rs t) s) (h : Halt (P.env t) (rs t) s) (nc : ∀ t' i, ¬P.Cancels rs t' i (P.clu (P.cta t))) :
    P.OrdinaryFailure :=
  ⟨rs, hr, E, G, hx, ha, h.symm.imp (fun ⟨r, hm, hf⟩ => hx.failed_iff.2 ⟨t, r, hm, StepOut.fails_iff.1 hf⟩) fun no => ⟨t, s, run, no, nc⟩⟩

/-- An undefined program has an ordinary failure, or first failures (`Undefined.cut`) past which some thread issues more. -/
theorem Undefined.crossed (h : P.Undefined) : P.OrdinaryFailure ∨ ∃ runs issued, runs ≠ issued ∧ P.Issued issued ∧
    (∀ t, ∃ s tail, Run (P.env t) (P.env t).start (runs t) s ∧ issued t = runs t ++ tail ∧
      (tail ≠ [] → Past (P.env t) (runs t) s tail)) ∧
      ∃ (E : Type) (G : Exec (ids Th Cta Clu L host) E), P.Executes issued G ∧ G.Admitted := by
  obtain ⟨runs, issued, hi, -, hb, E, G, hx, ha, hf⟩ := h.cut
  by_cases new : runs = issued
  · exact .inl ⟨runs, ⟨fun t => (hb t).imp fun _ ⟨_, hr, _⟩ => hr, new ▸ hi.2⟩, E, G, new ▸ hx, ha, .inl hf⟩
  · exact .inr ⟨runs, issued, new, hi, fun t => let ⟨s, tail, hr, e, k, _⟩ := hb t; ⟨s, tail, hr, e, k.resolve_left⟩, E, G, hx, ha⟩

open Classical in
/-- A failure on runs alone shows the program undefined: the line that fails is one more event, on which nothing hangs. -/
theorem OrdinaryFailure.undefined (h : P.OrdinaryFailure) : P.Undefined := by
  obtain ⟨rs, hr, E, G, hx, ha, hf | ⟨t, s, run, no, nc⟩⟩ := h
  · exact ⟨rs, hr.issued, E, G, hx, ha, hf⟩
  let last : StepOut L := .fail ⟨[], []⟩
  let ys := Function.update rs t (rs t ++ [last])
  have rest {u i} {r : StepOut L} : (ys u)[i]? = some r ↔ (rs u)[i]? = some r ∨ u = t ∧ i = (rs t).length ∧ r = last := by
    by_cases e : u = t
    · subst e
      simp only [ys, Function.update_self, List.getElem?_append, List.getElem?_singleton]
      split <;> rename_i lt
      · simp [lt.ne]
      · simp [List.getElem?_eq_none (Nat.le_of_not_lt lt), eq_comm]; omega
    · simp [ys, e]
  have own {u i k j x} : ownAt ys u i k j = some x ↔
      ownAt rs u i k j = some x ∨ (u = t ∧ i = (rs t).length ∧ k = 0 ∧ j = 0) ∧ x = .fail := by
    simp only [ownAt, Option.bind_eq_some_iff, rest, or_and_right, exists_or]
    simp [last, StepOut.fail, List.getElem?_singleton, Option.ite_none_right_eq_some, and_assoc, eq_comm]
  have can {u i c} : P.Cancels ys u i c ↔ P.Cancels rs u i c := by simp [Cancels, own]
  obtain ⟨name, inj, all, ev, ro, c1, c2, c3, c4, c5⟩ := hx
  let new : Name Th L := .own t (rs t).length 0 0
  have fresh : P.evAt rs new = none := by simp [new, evAt, ownAt]
  have same {n} (ne : n ≠ new) : P.evAt ys n = P.evAt rs n := by
    cases n with
    | init => rfl
    | own u i k j =>
      have : ownAt ys u i k j = ownAt rs u i k j := Option.ext fun x => by
        rw [own, or_iff_left]; rintro ⟨⟨rfl, rfl, rfl, rfl⟩, -⟩; exact ne rfl
      simp [evAt, this]
    | unit u i k j =>
      refine Option.ext fun x => ?_
      simp only [evAt, Option.bind_eq_some_iff, rest, or_and_right, exists_or]
      simp [last, StepOut.fail]
  have ne e : name e ≠ new := fun h => by have := ev e; rw [h, fresh] at this; cases this
  have at' {e u q k x} (he : G.ev e = .own u q k x) : ∃ i j : Nat, q = (u, i) ∧ ∃ r, (rs u)[i]? = some r ∧ ∃ st, r.own[k]? = some st ∧ st[j]? = some x := by
    have h := ev e
    rw [he] at h
    cases hn : name e with
    | own v i k' j =>
      simp only [hn, evAt, Event.mapE, Option.map_eq_some_iff] at h
      obtain ⟨_, h, h'⟩ := h
      cases h'
      exact ⟨i, j, rfl, by simpa [ownAt, Option.bind_eq_some_iff] using h⟩
    | _ => simp [hn, evAt, Event.mapE, Option.bind_eq_some_iff] at h
  obtain ⟨g, i, line⟩ : ∃ g i, (P.env t).code[s.pc]? = some (g, i) := by
    cases k : (P.env t).code[s.pc]? with
    | none => exact (no.1 k).elim
    | some l => exact ⟨_, _, rfl⟩
  refine ⟨ys, ⟨fun u => ?_, fun u i k j l x ins h q o => ?_, ⟨fun u i j r h => hr.2.2.1 u i j r (by simpa [own] using h),
    fun u i c h => hr.2.2.2.1 u i c (can.1 h), fun u i c h => ?_⟩⟩, Option E, G.fail t (t, (rs t).length), ?_, ha.fail ⟨⟨?_, ?_⟩, ?_⟩, none, t, _, _, rfl⟩
  · by_cases e : u = t
    · subst e
      rw [show ys u = _ from Function.update_self ..]
      exact ⟨_, RunBy.append run.issues ⟨_, .inr (.error ⟨fun _ => 0, fun _ _ _ => none⟩ line no.2), rfl⟩⟩
    · obtain ⟨z, hz⟩ := hr.1 u
      exact ⟨z, by rw [show ys u = _ from Function.update_of_ne e ..]; exact hz.issues⟩
  · simpa [own] using hr.2.1 u i k j l x ins (by simpa [own] using h) q o
  · obtain ⟨h1, h2⟩ := hr.2.2.2.2 u i c (can.1 h)
    refine ⟨fun u' i' h' => h1 u' i' (can.1 h'), fun u' e => ?_⟩
    have : u' ≠ t := by rintro rfl; exact nc u i (e ▸ can.1 h)
    rw [show ys u' = _ from Function.update_of_ne this ..]; exact h2 u' e
  · refine ⟨fun o => o.elim new name, ?_, fun n h => ?_, ?_, ro, c1, c2, c3, c4, c5⟩
    · rintro (_ | a) (_ | b) h
      exacts [rfl, (ne b h.symm).elim, (ne a h).elim, congrArg _ (inj h)]
    · by_cases e : n = new
      · exact ⟨none, e.symm⟩
      · obtain ⟨a, h⟩ := all n (same e ▸ h); exact ⟨some a, h⟩
    · rintro (_ | a)
      · show P.evAt ys new = _
        simp only [new, evAt, own.2 (.inr ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩)]; rfl
      · show P.evAt ys (name a) = some (((G.ev a).mapE some).mapE _)
        rw [same (ne a), ev a]
        cases G.ev a <;> simp [Event.mapE, Op.mapR_mapR, Function.comp_def]
  · simp [ro]
  · intro e r' k x he
    obtain ⟨i, j, rfl, r, h, -⟩ := at' he
    have := (List.getElem?_eq_some_iff.1 h).1
    simp [ro]; omega
  · intro w hw
    obtain ⟨e, -, ⟨r', k, he⟩ | ⟨u, q, k, x, he, hc⟩⟩ := ha.gridsEnded.1 w t hw
    · obtain ⟨i, j, -, r, h, st, hk, hj⟩ := at' he
      exact no.1 ((run.rare r (List.mem_of_getElem? h) hk).1 (List.mem_of_getElem? hj))
    · obtain ⟨i, j, -, r, h, st, hk, hj⟩ := at' he
      obtain ⟨z, hz⟩ := hr.1 u
      cases (hz.rare r (List.mem_of_getElem? h) hk).2 x (List.mem_of_getElem? hj)
      exact nc u i ⟨x, j, by simp [ownAt, h, hk, hj], by rw [← c5, ← c2, ← c1]; exact hc⟩

end Prog

end Lachesis
