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
  start : ∀ t, (stop t).1 = (a.rs t).length
  next : ∀ t, (p.rs t).length ≤ (a.rs t).length + 1
  more : ∃ t, (a.rs t).length < (p.rs t).length
  ok : Answers (p.part stop)
  pending : ∃ t, p.Blocked stop t
  each : ∀ t, p.Blocked stop t ∨
    ((stop t).1 = (p.rs t).length ∧ Exited (P.env t) (p.s t))

/-- An answered prefix that holds a record that says its line failed shows the program undefined. -/
theorem Prefix.undefined (p : Prefix P) (ok : Answers p.full) {t : Th} {r : StepOut L} (hr : r ∈ p.rs t) (hf : r.fails = true) :
    P.Undefined := by
  obtain ⟨run,E,G,hx,ha⟩ := p.sound ok
  exact ⟨p.rs,run.issued,E,G,hx,ha,hx.failed_iff.2 ⟨t,r,hr,StepOut.fails_iff.1 hf⟩⟩

omit [DecidableEq L] [Inhabited L] in
private theorem meet_last {env : Env R L} {s s' : TState R} {i : Instr R} {x : Nat} {ord : Bool} {told : Told} {pick : Pick}
    {rest : List (List (Ev L))} {z : Option (TState R)} {ok : Bool} {r : StepOut L} (hr : ∀ st ∈ rest, Ev.fail ∉ st)
    (h : meetStep env s i x ord told pick rest z ok = some (r,s')) : ∀ st ∈ r.own.dropLast, Ev.fail ∉ st := by
  obtain ⟨-,rfl,-⟩ := meetStep_read h
  have base : ∀ st ∈ (if (MeetOk s told.ins && ok) = true then ⟨syncEvs env s (i.maskAt env s) x ord told ++ rest,[]⟩
      else ⟨[[meetEv env s (i.maskAt env s) x told.ins]],[]⟩ : StepOut L).own, Ev.fail ∉ st := by
    split
    · simpa [syncEvs,meetEv,or_imp,forall_and] using hr
    · simp [meetEv]
  have either : ∀ (b : Bool) (q : StepOut L), (∀ st ∈ q.own, Ev.fail ∉ st) →
      ∀ st ∈ (if b then q else q.fail).own.dropLast, Ev.fail ∉ st := by
    rintro (_ | _) q hq st hst
    · exact hq st (by simpa [StepOut.fail] using hst)
    · exact hq st (List.dropLast_subset _ hst)
  exact either _ _ base

omit [DecidableEq L] [Inhabited L] in
private theorem tc_last {env : Env R L} {s s' : TState R} {i : Instr R} {x : Nat} {told : Told} {pick : Pick}
    {rest : Unit → Option (List (List (Ev L)))} {after : List (List (Ev L))} {r : StepOut L}
    (hr : ∀ l, rest () = some l → ∀ st ∈ l, Ev.fail ∉ st) (ha : ∀ st ∈ after, Ev.fail ∉ st)
    (h : tcStep env s i x told pick rest after = some (r,s')) : ∀ st ∈ r.own.dropLast, Ev.fail ∉ st := by
  unfold tcStep at h
  dsimp only at h
  split at h
  · obtain ⟨l,hl,h⟩ := Option.bind_eq_some_iff.1 h
    exact meet_last (fun st hst => (List.mem_append.1 hst).elim (hr l hl st) (ha st)) h
  · exact meet_last (by simpa using ha) h

set_option maxHeartbeats 1000000 in
omit [DecidableEq L] [Inhabited L] in
/-- **A line fails last**: no stage of its record but the last says so. -/
theorem fails_last {env : Env R L} {s s' : TState R} {r : StepOut L} (h : Valid env s r s') :
    ∀ st ∈ r.own.dropLast, Ev.fail ∉ st := by
  have valid := h
  unfold Valid at h
  split at h
  swap
  · exact h.elim
  rename_i g i line
  by_cases hq : i.quiet = true
  · intro st hst hf
    exact Bool.false_ne_true ((valid.quiet line hq).symm.trans (StepOut.fails_iff.2 ⟨st,List.dropLast_subset _ hst,hf⟩))
  replace h := post_of_step h
  rcases h with ⟨-,told,pick,h⟩ | ⟨-,rfl,-⟩
  swap
  · simp
  cases i <;> try exact (hq rfl).elim
  case cpBulk =>
    iterate 9 obtain ⟨_,-,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have hk : ∀ (o : AsyncOp) (us : List (List (Access L Nat .unit))) (b : Bool),
        ∀ st ∈ (if b then (⟨[us.map fun _ => .issue o],us⟩ : StepOut L) else StepOut.fail ⟨[us.map fun _ => .issue o],us⟩).own.dropLast,
          Ev.fail ∉ st := by
      intro o us b
      cases b <;> simp [StepOut.fail]
    exact hk _ _ _
  case brx =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,-,rfl,-⟩ := h
    split <;> simp [StepOut.fail]
  case bar f =>
    cases f <;> simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.bind_some] at h <;>
      cases_type* Exists And <;> refine meet_last ?_ (by assumption) <;> simp [barEvs]
  case alloc =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine tc_last (fun l hl => ?_) ?_ (by assumption)
    · split at hl <;> simp [Option.bind_eq_some_iff] at hl <;> (try cases_type* And Exists) <;> subst_vars <;>
        simp [or_imp,forall_and] <;> (try split) <;> simp
    · simp
  case dealloc =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine tc_last (fun l hl => ?_) (fun st hst => ?_) (by assumption)
    · simp [Option.bind_eq_some_iff] at hl
      cases_type* And Exists
      subst_vars
      simp
    · obtain rfl := Env.mem_peerWait hst; simp
  case relinquish =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine tc_last (fun l hl => ?_) (fun st hst => ?_) (by assumption)
    · cases hl; simp
    · obtain rfl := Env.mem_peerWait hst; simp
  case tcLd | tcSt =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    cases_type* Exists And
    rcases tcIssue_cases (by assumption) with ⟨-,rfl,-⟩ | ⟨-,rfl,-⟩ <;> simp [syncEvs,meetEv]
  case cpFenceProxy =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
    obtain ⟨_,-,_,-,⟨q,_⟩,hm,_,-,h⟩ := h
    have go (cp : List (List (Ev L))) (hc : ∀ st ∈ cp, Ev.fail ∉ st) : ∀ st ∈ (cp ++ q.own).dropLast, Ev.fail ∉ st := by
      rw [List.dropLast_append_of_ne_nil (by rcases meetStep_cases hm with ⟨-,rfl,-⟩ | ⟨-,rfl,-⟩ <;> simp [syncEvs])]
      exact fun st hst => (List.mem_append.1 hst).elim (hc st) (meet_last (by simp) hm st)
    split at h <;> simp only [Option.bind_eq_some_iff,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at h <;>
      cases_type* Exists And <;> subst_vars <;> exact go _ (by simp)
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    try cases_type* Exists And
    first
      | (refine meet_last ?_ (by assumption); simp; done)
      | (rename_i h; split at h <;> refine meet_last ?_ h <;> simp)

/-- **No event done at a stop is a line's failure**: the whole records lie in an answered prefix, and the record that waits
has a stage after those done. -/
theorem Joint.quiet {a : Cut P} {p : Prefix P} {stop : Th → Nat × Nat} (done : Joint a p stop) (hu : ¬P.Undefined)
    (e : Real.Node p.rs) (t : Th) (q : Th × Nat) (k : Nat) (hd : p.done stop e) : p.full.ev e ≠ .own t q k .fail := by
  intro he
  obtain ⟨n,hg⟩ := e
  cases n with
  | init => cases he
  | unit =>
    obtain ⟨_,hx⟩ := Option.isSome_iff_exists.1 hg
    rw [Prefix.full,Real.ev_unit hg hx] at he
    cases he
  | own u i k' j =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.1 hg
    rw [Prefix.full,Real.ev_own hg hx] at he
    cases he
    simp only [ownAt,Option.bind_eq_some_iff] at hx
    obtain ⟨r,hr,st,hs,hf⟩ := hx
    have mem := List.mem_of_getElem? hf
    rcases hd with lt | ⟨rfl,lt⟩
    · obtain ⟨tail,eq⟩ := done.prior t
      change i < (stop t).1 at lt
      rw [← eq,List.getElem?_append_left (done.start t ▸ lt)] at hr
      exact hu (a.toPrefix.undefined a.ok (List.mem_of_getElem? hr) (StepOut.fails_iff.2 ⟨st,List.mem_of_getElem? hs,mem⟩))
    · change k < (stop t).2 at lt
      rcases done.each t with wait | ⟨out,-⟩
      · obtain ⟨⟨b,hb⟩,rfl,-⟩ := wait.wait
        obtain ⟨_,hy⟩ := Option.isSome_iff_exists.1 hb
        simp only [ownAt,hr,Option.bind_some,Option.bind_eq_some_iff] at hy
        obtain ⟨_,hy,-⟩ := hy
        have long := (List.getElem?_eq_some_iff.1 hy).1
        obtain ⟨_,_,hv⟩ := Realizable.run_valid (p.run t) (List.mem_of_getElem? hr)
        refine fails_last hv st (List.mem_of_getElem? (i := k) ?_) mem
        rw [List.getElem?_dropLast,ite_eq_left (by omega),hs]
      · exact absurd (List.getElem?_eq_some_iff.1 hr).1 (by rw [← out]; exact lt_irrefl _)

/-- An answered prefix can resume with its clocks and credits if
no unit has overwritten an allocator or counter. -/
structure Whole (p : Prefix P) : Prop where
  ok : Answers p.full
  resume : p.Intact → (∀ t, PlacedAt (P.env t) (p.s t)) → ∃ a : Cut P, a.toPrefix = p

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

theorem stopCut_nil (fit : Basis P) (next : ∀ t, PlacedAt (P.env t) (P.env t).start) : ∃ s : StopCut P, s.weight = 0 :=
  ⟨.whole (initial fit next).toPrefix ⟨(initial fit next).ok,fun _ _ => ⟨initial fit next,rfl⟩⟩,
    by simp [StopCut.weight,StopCut.prefix,initial,nothing]⟩

/-- At the final cut we only need protection of the cut's own words. -/
theorem StopCut.outcome {s : StopCut P} (hu : ¬P.Undefined) (h : s.Final)
    (clean : Answers s.prefix.full → s.prefix.Intact) :
    (Answers s.prefix.full ∧ ∀ t, Exited (P.env t) (s.prefix.s t)) ∨ P.Hangs := by
  cases s with
  | whole p hp =>
    have exit := Or.resolve_right h (not_not.mpr (clean hp.ok))
    exact .inl ⟨hp.ok,exit⟩
  | joint a p stop done =>
    obtain ⟨hang,out⟩ := p.at_stops stop done.ok done.pending done.each
    exact .inr ⟨p.rs,p.runs.2,_,p.full,p.done stop,_,p.executes,hang,done.quiet hu,fun t =>
      ⟨_,p.run t,fun h => .inl (out t h).no_valid⟩⟩

theorem stopCut_end {s : StopCut P} (hu : ¬P.Undefined) (h : s.Final)
    (clean : Answers s.prefix.full → s.prefix.Intact) : SerialRealizable P ∨ P.Hangs := by
  refine (StopCut.outcome hu h clean).imp_left ?_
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
  obtain ⟨n,h⟩ := safe.1
  exact bound_of_runs ⟨n,fun runs hr E G hx ha => (h runs hr.issued E G hx ha).1⟩

#print axioms stopCut_nil
#print axioms stopCut_end
#print axioms stopCut_bound

end Lachesis.Exist
