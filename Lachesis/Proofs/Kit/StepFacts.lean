import Model.Prog
import Proofs.Kit.One
import Tools.Search

/-!
# What the thread step emits

`Step.lean`'s `Prog.evAt` names unit `u`'s issuer by its record's `u`th event of stage 0; that rests on what the thread
step emits, proved here: a record with unit work begins with its issues, one per unit, alone at stage 0
(`Rec.IssueAlone`, a copy's, a commit's, an MMA's record is its issues alone, a `tcgen05.ld`'s or `st`'s the issue and
then its meeting;
`Instr.step_emits` classifies the issuing instruction and gives `Instr.step_issueAlone`, then `step_issueAlone`, `Valid.issueAlone`,
`Run.issueAlone`), so in an execution of runs of the thread relation every unit event's issuer is an issue
(`Prog.Executes.issuer`).
-/

namespace Lachesis

set_option linter.unusedSectionVars false

/-! ## A record -/

/-- A record that starts units begins with their issues, one per unit, alone at stage 0. -/
def StepOut.IssueAlone {L : Type} (r : StepOut L) : Prop :=
  r.unit ≠ [] → ∃ c rest, r.own = r.unit.map (fun _ => .issue c) :: rest

variable {R L : Type} [DecidableEq R]

/-! ## A CTA barrier: whether its form waits, and its phase, the count of its results (`BarState.phase`) -/

/-- Whether a barrier form waits, as the step reads it (`f != .arrive`). -/
@[simp] theorem BarForm.sync_waits : ((BarForm.sync : BarForm R) != .arrive) = true := rfl

@[simp] theorem BarForm.arrive_waits : ((BarForm.arrive : BarForm R) != .arrive) = false := rfl

@[simp] theorem BarForm.red_waits (o : AluOp) (d : R) (c : Src R) (neg : Bool) :
    ((BarForm.red o d c neg : BarForm R) != .arrive) = true := rfl

@[simp] theorem BarState.phase_nil (a : Nat) (f : Nat × Option AluOp) (x : Nat) :
    (BarState.mk [] a f x).phase = 0 := rfl

@[simp] theorem BarState.phase_same (s : BarState) (a : Nat) (f : Nat × Option AluOp) (x : Nat) :
    (BarState.mk s.done a f x).phase = s.phase := rfl

@[simp] theorem BarState.phase_next (s : BarState) (r a : Nat) (f : Nat × Option AluOp) (x : Nat) :
    (BarState.mk (s.done ++ [r]) a f x).phase = s.phase + 1 := by
  simp [BarState.phase]

@[simp] theorem BarState.phase_replicate (m r a : Nat) (f : Nat × Option AluOp) (x : Nat) :
    (BarState.mk (List.replicate m r) a f x).phase = m := by
  simp [BarState.phase]

/-! ## A scalar access's footprint -/

/-- A scalar access is the one-element case: its footprint is its bytes. -/
theorem Env.elems_one (env : Env R L) (sp : Win) (k n : Nat) :
    env.elems sp k 1 n = (env.bytes sp k k n).map ([·]) := by
  unfold Env.elems Env.bytes
  cases h : (env.locate sp k n).isSome <;> simp only [h, Nat.mul_one, guard, List.range_one, List.mapM_cons,
    List.mapM_nil, Nat.zero_mul, Nat.add_zero] <;> simp <;> cases List.mapM (fun j ↦ env.locate sp 1 (n + j)) (List.range k) <;> rfl

/-! ## An operand read -/

/-- A read that succeeds gives the number the checker reads (`TState.num`). -/
theorem TState.num_of_val {env : Env R L} {s : TState R} {a : Src R} {w : Nat} (h : s.val env a = some w) :
    s.num env a = w := by
  simp [TState.num, h]

/-- A read that succeeds reads the number the checker reads. -/
theorem TState.val_of_isSome {env : Env R L} {s : TState R} {a : Src R} (h : (s.val env a).isSome) :
    s.val env a = some (s.num env a) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
  simp [TState.num, hw]

/-- An unguarded line's step, from a state no meeting failed, is its instruction's. -/
theorem step_unguarded {env : Env R L} {s : TState R} {i : Instr R} {c : Choice i} (hf : s.fault = false) :
    step env s none i c = Instr.step env s i c := by
  simp [step, Guard.eval, hf]

/-- Reads that all succeed give the numbers the checker reads. -/
theorem TState.map_num_of_mapM {env : Env R L} {s : TState R} {xs : List (Src R)} {w : List Nat}
    (h : xs.mapM (s.val env) = some w) : xs.map (s.num env) = w := by
  induction xs generalizing w with
  | nil => simpa using h.symm
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [TState.num_of_val ha, ih hb]

/-! ## The step -/

/-- A store's step, its elements' footprints given. -/
theorem Instr.step_st {env : Env R L} {s s' : TState R} {r : StepOut L} {sem : Strength Wr}
    {sp : Win} {k : Nat} {a : Src R} {xs : List (Src R)} {ls : List (List L)}
    (h : Instr.step env s (.st sem sp k a xs) () = some (r, s'))
    (hE : env.elems sp k xs.length (s.num env a) = some ls) :
    r = ⟨[(ls.zip xs).map fun (l, x) => .acc ⟨l, .write sem (s.num env x % 2 ^ (8 * k))⟩], []⟩ ∧
      s' = s.adv := by
  cases hv : s.val env a with
  | none => simp [Instr.step, hv] at h
  | some v =>
    rw [TState.num_of_val hv] at hE
    simp only [Instr.step, hv, hE, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ys, hys, h⟩ := h
    rw [← TState.map_num_of_mapM hys] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨by simp [List.zip_map_right], rfl⟩

/-- A load's step, its elements' footprints given. -/
theorem Instr.step_ld {env : Env R L} {s s' : TState R} {r : StepOut L} {sem : Strength Rd}
    {sp : Win} {k : Nat} {a : Src R} {ds : List R} {cs : List (Val × Nat)} {ls : List (List L)}
    (h : Instr.step env s (.ld sem sp k ds a) cs = some (r, s'))
    (hE : env.elems sp k ds.length (s.num env a) = some ls) :
    cs.length = ds.length ∧ (∀ c ∈ cs, Loaded k c.1 c.2) ∧
      r = ⟨[(ls.zip cs).map fun (l, v, _) => .acc ⟨l, .read sem .ret v⟩], []⟩ ∧
      s' = ((ds.zip cs).foldl (fun t (d, _, n) => t.set d n) s).adv := by
  cases hv : s.val env a with
  | none => simp [Instr.step, loadStep, hv] at h
  | some v =>
    rw [TState.num_of_val hv] at hE
    simp only [Instr.step, loadStep, hv, hE, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
    by_cases hg : cs.length = ds.length ∧ ∀ c ∈ cs, Loaded k c.1 c.2
    · simp only [guard] at h; rw [if_pos hg] at h
      simp only [Option.bind] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨hg.1, hg.2, rfl, rfl⟩
    · simp only [guard] at h; rw [if_neg hg] at h; simp at h

/-- A rendezvous starts no unit. -/
theorem meetStep_unit {env : Env R L} {s : TState R} {i : Instr R} {x : Nat} {ord : Bool} {mt : Meet}
    {rest : List (List (Ev L))} {t : Option (TState R)} {ok : Bool} {r : StepOut L} {s' : TState R}
    (h : meetStep env s i x ord mt rest t ok = some (r, s')) : r.unit = [] := by
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨_, -, _, -, _, -, h⟩ := h
  simp only [Option.some.injEq] at h
  split at h <;> (cases h; rfl)

/-- A paired allocator instruction's wait (`Env.peerWait`) is one weak read of the peer's allocator. -/
theorem Env.mem_peerWait {env : Env R L} {la : L} {blk : Bool} {c : Cond} {w : Val} {st : List (Ev L)}
    (h : st ∈ env.peerWait la blk c w) : ∃ p, st = [.acc ⟨[p], .read .weak (.wait c) w⟩] := by
  unfold Env.peerWait at h
  split at h
  · simp only [List.mem_map] at h
    obtain ⟨p, -, rfl⟩ := h
    exact ⟨p, rfl⟩
  · cases h

/-- Without a pair (`.cta_group::1`) there is no wait. -/
theorem Env.peerWait_unpaired {env : Env R L} (h : env.pair = none) (la : L) (blk : Bool) (c : Cond) (w : Val) :
    env.peerWait la blk c w = [] := by
  cases blk <;> simp [Env.peerWait, h]

/-- An allocator instruction's step (`tcStep`) starts no unit. -/
theorem tcStep_unit {env : Env R L} {s : TState R} {i : Instr R} {x : Nat} {mt : Meet}
    {rest : Unit → Option (List (List (Ev L)))} {after : List (List (Ev L))} {r : StepOut L} {s' : TState R}
    (h : tcStep env s i x mt rest after = some (r, s')) :
    r.unit = [] := by
  unfold tcStep at h
  dsimp only at h
  split at h
  · cases hre : rest () with
    | none => simp [hre] at h
    | some l => rw [hre] at h; exact meetStep_unit h
  · exact meetStep_unit h

/-- `tensormap.cp_fenceproxy`'s step issues no unit. -/
theorem cpFenceProxy_unit {env : Env R L} {s : TState R} {dst src : Src R} {c : Choice (Instr.cpFenceProxy dst src)}
    {r : StepOut L} {s' : TState R} (h : Instr.step env s (.cpFenceProxy dst src) c = some (r, s')) : r.unit = [] := by
  obtain ⟨mt, v, n⟩ := c
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨_, -, _, -, ⟨_, _⟩, -, h⟩ := h
  split at h <;> simp [Option.bind_eq_some_iff] at h <;> (try cases_type* Exists And) <;> subst_vars <;> rfl

/-- Which asynchronous work this instruction can issue. The shape of
the operation fixes the relevant class even if descriptor values are
unknown. -/
def Instr.emits : Instr R → AsyncOp → Bool
  | .redAsync .., .elem | .stAsync .., .elem
  | .cpBulk _ _ _ _ _ (some _) .., .bulkMb
  | .cpBulk _ _ _ _ _ none .., .bulkGroup | .cpReduce .., .bulkGroup
  | .tryCancel .., .tryCancel _ | .cpAsync .., .cpAsync | .cpArrive .., .cpArrive
  | .mma .., .mma .. | .tcCp .., .tcCp _ | .commit .., .commit
  | .tcLd .., .tcLd | .tcSt .., .tcSt => true
  | _, _ => false

set_option maxHeartbeats 1500000 in
/-- The issue stage and its originating instruction, arm by arm. -/
theorem Instr.step_emits {env : Env R L} {s : TState R} {i : Instr R} {c : Choice i} {r : StepOut L}
    {s' : TState R} (h : Instr.step env s i c = some (r, s')) :
    r.unit ≠ [] → ∃ op rest, r.own = r.unit.map (fun _ => .issue op) :: rest ∧ i.emits op := by
  cases i
  -- Read with `simp only`: the other arms' route on this arm's guard hits the kernel's recursion limit.
  case activemask =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, -, rfl, -⟩ := h
    simp [Instr.emits]
  case trap => simp [Instr.step] at h
  case mmaSync =>
    obtain ⟨_, _⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    exact fun hu => absurd (meetStep_unit (by assumption)) hu
  case bar f =>
    obtain ⟨_, _⟩ := c
    cases f <;> simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.bind_some] at h <;> cases_type* Exists And <;> exact fun hu => absurd (meetStep_unit (by assumption)) hu
  case alloc =>
    obtain ⟨_, _, _, _, _⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    exact fun hu => absurd (tcStep_unit (by assumption)) hu
  case dealloc =>
    obtain ⟨_, _, _, _, _⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    exact fun hu => absurd (tcStep_unit (by assumption)) hu
  case relinquish =>
    obtain ⟨_, _, _, _⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    exact fun hu => absurd (tcStep_unit (by assumption)) hu
  case cpAsync =>
    simp [Instr.step, Option.bind_eq_some_iff] at h
    cases_type* And Exists
    split_ifs at * <;> simp [Option.bind_eq_some_iff] at * <;> cases_type* And Exists <;>
      subst_vars <;> simp [Instr.emits]
  case cpBulk _ _ _ _ _ mb _ _ =>
    cases mb <;> simp [Instr.step, Option.bind_eq_some_iff] at h <;> cases_type* And Exists <;>
      subst_vars <;> simp [Instr.emits]
  case cpFenceProxy => exact fun hu => absurd (cpFenceProxy_unit h) hu
  case cpArrive inc _ =>
    cases inc <;> simp [Instr.step, Option.bind_eq_some_iff] at h <;> cases_type* And Exists <;>
      subst_vars <;> simp [Instr.emits]
  case clcQuery _ _ _ fld =>
    cases fld <;> simp [Instr.step, Option.bind_eq_some_iff] at h <;>
      simp at * <;> cases_type* And Exists <;> subst_vars <;> simp [Instr.emits]
  all_goals
    simp [Instr.step, loadStep, meetStep, meetEv, tcIssue, Instr.mask, full, Option.bind_eq_some_iff] at h
    (try split_ifs at h) <;> (try simp at h) <;> cases_type* And Exists <;> subst_vars
  all_goals simp [Instr.emits]

/-- **Every record an instruction's step emits is `StepOut.IssueAlone`**. -/
theorem Instr.step_issueAlone {env : Env R L} {s : TState R} {i : Instr R} {c : Choice i} {r : StepOut L}
    {s' : TState R} (h : Instr.step env s i c = some (r, s')) : r.IssueAlone := by
  intro ne
  obtain ⟨op,rest,own,_⟩ := Instr.step_emits h ne
  exact ⟨op,rest,own⟩

/-- Every record the step of a line emits is `StepOut.IssueAlone`. -/
theorem step_issueAlone {env : Env R L} {s : TState R} {g : Guard R} {i : Instr R} {c : Choice i} {r : StepOut L}
    {s' : TState R} (h : step env s g i c = some (r, s')) : r.IssueAlone := by
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, h⟩ := h
  split at h
  · exact Instr.step_issueAlone h
  · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp [StepOut.IssueAlone]

/-- Every record of the thread relation is `StepOut.IssueAlone`. -/
theorem Valid.issueAlone {env : Env R L} {s : TState R} {r : StepOut L} {s' : TState R} (h : Valid env s r s') :
    r.IssueAlone := by
  unfold Valid at h
  split at h
  · obtain ⟨_, h⟩ := h
    exact step_issueAlone h
  · exact h.elim

/-- Concatenate consecutive runs. -/
theorem Run.append {env : Env R L} {s u z : TState R} {rs qs : List (StepOut L)}
    (h : Run env s rs u) (g : Run env u qs z) : Run env s (rs ++ qs) z := by
  induction rs generalizing s with
  | nil => simp only [Run] at h; subst s; exact g
  | cons r rs ih =>
    obtain ⟨s', hv, hr⟩ := h
    exact ⟨s', hv, ih hr⟩

/-- Extend a run by one valid step. -/
theorem Run.snoc {env : Env R L} {s u z : TState R} {rs : List (StepOut L)} {r : StepOut L}
    (h : Run env s rs u) (hv : Valid env u r z) : Run env s (rs ++ [r]) z :=
  h.append ⟨z, hv, rfl⟩

/-- Every record of a run is `StepOut.IssueAlone`. -/
theorem Run.issueAlone {env : Env R L} :
    ∀ {s : TState R} {rs : List (StepOut L)} {s'' : TState R}, Run env s rs s'' → ∀ r ∈ rs, r.IssueAlone
  | _, [], _, _, r, hr => by simp at hr
  | _, _ :: _, _, ⟨_, hv, hrun⟩, r, hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hv.issueAlone
    · exact Run.issueAlone hrun r hr

/-! ## `try_cancel`'s issue -/

/-- A record holding no `try_cancel`'s issue (`AsyncOp.tryCancel`). -/
def StepOut.NoCancel {L : Type} (r : StepOut L) : Prop := ∀ st ∈ r.own, ∀ x, Ev.issue (.tryCancel x) ∉ st

/-- A rendezvous whose own stages issue no `try_cancel` issues none. -/
theorem meetStep_noCancel {env : Env R L} {s : TState R} {i : Instr R} {x : Nat} {ord : Bool} {mt : Meet}
    {rest : List (List (Ev L))} {t : Option (TState R)} {ok : Bool} {r : StepOut L} {s' : TState R}
    (hr : ∀ st ∈ rest, ∀ x, Ev.issue (.tryCancel x) ∉ st) (h : meetStep env s i x ord mt rest t ok = some (r, s')) :
    r.NoCancel := by
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨_, -, _, -, _, -, h⟩ := h
  simp only [Option.some.injEq] at h
  split at h <;> cases h <;> simp only [StepOut.NoCancel, syncEvs, meetEv, List.mem_append, List.mem_cons,
    List.not_mem_nil] <;> intro st hst <;> rcases hst with ((rfl | rfl | h) | h) <;> simp_all

/-- An allocator instruction's step (`tcStep`) whose stages issue no `try_cancel` issues none. -/
theorem tcStep_noCancel {env : Env R L} {s : TState R} {i : Instr R} {x : Nat} {mt : Meet}
    {rest : Unit → Option (List (List (Ev L)))} {after : List (List (Ev L))} {r : StepOut L} {s' : TState R}
    (hr : ∀ l, rest () = some l → ∀ st ∈ l, ∀ x, Ev.issue (.tryCancel x) ∉ st)
    (ha : ∀ st ∈ after, ∀ x, Ev.issue (.tryCancel x) ∉ st)
    (h : tcStep env s i x mt rest after = some (r, s')) : r.NoCancel := by
  unfold tcStep at h
  dsimp only at h
  split at h
  · cases hre : rest () with
    | none => simp [hre] at h
    | some l =>
      rw [hre] at h
      refine meetStep_noCancel ?_ h
      intro st hst
      rcases List.mem_append.1 hst with hst | hst
      · exact hr l hre st hst
      · exact ha st hst
  · refine meetStep_noCancel ?_ h
    intro st hst
    exact ha st (by simpa using hst)

set_option maxHeartbeats 1000000 in
/-- **A step of an instruction other than `try_cancel` issues no `try_cancel`**, arm by arm (as
`Instr.step_issueAlone`). -/
theorem Instr.step_noCancel {env : Env R L} {s : TState R} {i : Instr R} {c : Choice i} {r : StepOut L}
    {s' : TState R} (hi : ∀ a mb cm, i ≠ .tryCancel a mb cm) (h : Instr.step env s i c = some (r, s')) :
    r.NoCancel := by
  cases i
  case tryCancel a mb cm => exact absurd rfl (hi a mb cm)
  case activemask =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, -, rfl, -⟩ := h
    simp [StepOut.NoCancel]
  case trap => simp [Instr.step] at h
  case mmaSync =>
    obtain ⟨_, _⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine meetStep_noCancel ?_ (by assumption)
    simp
  case bar f =>
    obtain ⟨_, _⟩ := c
    cases f <;> simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.bind_some] at h <;> cases_type* Exists And <;> refine meetStep_noCancel ?_ (by assumption) <;> simp [barEvs]
  case alloc =>
    obtain ⟨_, _, _, _, _, _, _, blk⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine tcStep_noCancel (fun l hl => ?_) ?_ (by assumption)
    · split at hl <;> simp [Option.bind_eq_some_iff] at hl <;> (try cases_type* And Exists) <;> (try subst_vars) <;>
        cases blk <;> simp <;> intro st hst x hx <;> cases_type* Or Exists And <;> subst_vars <;> simp at hx
    · simp
  case dealloc =>
    obtain ⟨_, _, _, _, _⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine tcStep_noCancel (fun l hl => ?_) ?_ (by assumption)
    · simp [Option.bind_eq_some_iff] at hl
      (try cases_type* And Exists) <;> (try subst_vars) <;> simp
    · intro st hst; obtain ⟨_, rfl⟩ := Env.mem_peerWait hst; simp
  case relinquish =>
    obtain ⟨_, _, _, _⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine tcStep_noCancel (fun l hl => ?_) ?_ (by assumption)
    · cases hl; simp
    · intro st hst; obtain ⟨_, rfl⟩ := Env.mem_peerWait hst; simp
  case cpAsync =>
    simp [Instr.step, Option.bind_eq_some_iff] at h
    cases_type* And Exists
    (try split_ifs at *) <;> (try simp [Option.bind_eq_some_iff] at *) <;> (try cases_type* And Exists) <;>
      (try subst_vars) <;> simp [StepOut.NoCancel]
  case cpBulk _ _ _ _ _ mb _ _ =>
    cases mb <;> simp [Instr.step, Option.bind_eq_some_iff] at h <;> (try cases_type* And Exists) <;>
      (try subst_vars) <;> simp [StepOut.NoCancel]
  case cpFenceProxy =>
    obtain ⟨mt, v, n⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨_, -, _, -, ⟨_, _⟩, hm, h⟩ := h
    have hn := meetStep_noCancel (by simp) hm
    split at h <;> simp [Option.bind_eq_some_iff] at h <;> (try cases_type* Exists And) <;> subst_vars <;>
      simpa [StepOut.NoCancel, or_imp, forall_and] using hn
  case cpArrive inc _ =>
    cases inc <;> simp [Instr.step, Option.bind_eq_some_iff] at h <;> (try cases_type* And Exists) <;>
      (try subst_vars) <;> simp [StepOut.NoCancel]
  case clcQuery _ _ _ fld =>
    cases fld <;> simp [Instr.step, Option.bind_eq_some_iff] at h <;> (try split_ifs at *) <;>
      (try simp at *) <;> (try cases_type* And Exists) <;> (try subst_vars) <;> simp [StepOut.NoCancel]
  all_goals
    simp [Instr.step, loadStep, meetStep, meetEv, barEvs, tcStep, tcIssue, Instr.mask, full, Option.bind_eq_some_iff] at h
    (try cases_type* And Exists) <;> (try split_ifs at *) <;> (try simp only [Prod.mk.injEq] at *) <;>
      (try cases_type* And Exists) <;> (try subst_vars)
  all_goals (try split) <;> simp [StepOut.NoCancel, syncEvs, meetEv, barEvs]

/-- A step of a line other than `try_cancel`'s issues no `try_cancel`. -/
theorem step_noCancel {env : Env R L} {s : TState R} {g : Guard R} {i : Instr R} {c : Choice i} {r : StepOut L}
    {s' : TState R} (hi : ∀ a mb cm, i ≠ .tryCancel a mb cm) (h : step env s g i c = some (r, s')) : r.NoCancel := by
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, h⟩ := h
  split at h
  · exact Instr.step_noCancel hi h
  · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp [StepOut.NoCancel]

/-- Code holding no `try_cancel`. -/
def Env.NoCancel (env : Env R L) : Prop := ∀ g a mb cm, (g, Instr.tryCancel a mb cm) ∉ env.code

/-- A record of the thread relation over code holding no `try_cancel` issues none. -/
theorem Valid.noCancel {env : Env R L} {s : TState R} {r : StepOut L} {s' : TState R} (hn : env.NoCancel)
    (h : Valid env s r s') : r.NoCancel := by
  unfold Valid at h
  split at h
  · rename_i g i hl
    obtain ⟨_, h⟩ := h
    exact step_noCancel (fun a mb cm he => hn g a mb cm (he ▸ List.mem_of_getElem? hl)) h
  · exact h.elim

/-- **A run over code holding no `try_cancel` issues none.** -/
theorem Run.noCancel {env : Env R L} (hn : env.NoCancel) :
    ∀ {s : TState R} {rs : List (StepOut L)} {s'' : TState R}, Run env s rs s'' → ∀ r ∈ rs, r.NoCancel
  | _, [], _, _, r, hr => by simp at hr
  | _, _ :: _, _, ⟨_, hv, hrun⟩, r, hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hv.noCancel hn
    · exact Run.noCancel hn hrun r hr

/-! ## Executions of a program -/

namespace Prog

variable {Th Cta Clu : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [Inhabited Cta]
  [Inhabited Clu] [Inhabited L] {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)} {E : Type}
  {G : Exec (ids Th Cta Clu L) E}

/-- **Every unit event's issuer is an issue** in an execution of runs of the thread relation. -/
theorem Executes.issuer (hR : ∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s) (hE : P.Executes runs G) :
    ∀ u i, G.issueOf u = some i → ∃ c, G.asyncOp i = some c := by
  intro u i hu
  have hrec : ∀ t, ∀ q ∈ runs t, q.IssueAlone := fun t => (hR t).elim fun _ h => h.issueAlone
  obtain ⟨name, -, -, hev, -⟩ := hE
  obtain ⟨b, hb⟩ : ∃ b, G.ev u = .unit i b := by
    unfold Exec.issueOf at hu
    split at hu <;> simp_all
  have he := hev u
  rw [hb] at he
  rcases hn : name u with l | ⟨t', j, k', m⟩ | ⟨t', j, v, m⟩ <;>
    simp [hn, Prog.evAt, ownAt, Event.mapE, Option.bind_eq_some_iff] at he
  obtain ⟨q, hq, bs, hbs, b', hb', hi, -⟩ := he
  obtain ⟨c, _, hc⟩ := (hrec t' q (List.mem_of_getElem? hq)) (List.ne_nil_of_mem (List.mem_of_getElem? hbs))
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hbs
  have hv : (List.replicate q.unit.length (Ev.issue c : Ev L))[v]? = some (.issue c) := by simp [hlt]
  have hi' := hev i
  rw [← hi] at hi'
  simp [Prog.evAt, ownAt, hq, hc, hv] at hi'
  refine ⟨c, ?_⟩
  rcases hgi : G.ev i with ⟨l, v⟩ | ⟨t, r, k, x⟩ | ⟨i', b⟩ <;> simp [hgi, Event.mapE] at hi'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hi'
  simp [Exec.asyncOp, hgi]

/-- In runs of the thread relation over code holding no `try_cancel`, no record issues one. -/
theorem noCancel_of (hn : ∀ t, (P.env t).NoCancel) (hR : ∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s)
    {k : Nat} (t : Th) (i j : Nat) (r : Nat) : ownAt runs t i k j ≠ some (.issue (.tryCancel r)) := by
  intro he
  obtain ⟨s, hs⟩ := hR t
  simp only [ownAt, Option.bind_eq_some_iff] at he
  obtain ⟨q, hq, st, hst, he⟩ := he
  exact Run.noCancel (hn t) hs q (List.mem_of_getElem? hq) st (List.mem_of_getElem? hst) r (List.mem_of_getElem? he)

/-- Every thread of a complete run has a run. -/
theorem Complete.valid (hc : P.Complete runs) (t : Th) : ∃ s, Run (P.env t) (P.env t).start (runs t) s :=
  (hc t).imp fun _ => And.left

/-- A program whose threads' code holds no `try_cancel` cancels nothing in a complete run. -/
theorem Complete.not_cancels (hc : P.Complete runs) (hn : ∀ t, (P.env t).NoCancel) (t : Th) (i : Nat) (c : Clu) :
    ¬P.Cancels runs t i c :=
  fun ⟨r, j, he, _⟩ => noCancel_of hn hc.valid t i j r he

/-- A program answering no response cancels nothing. -/
theorem not_cancels (h : ∀ r, P.answer r = none) (t : Th) (i : Nat) (c : Clu) : ¬P.Cancels runs t i c :=
  fun ⟨r, _, _, he⟩ => by simp [h r] at he

/-- **A complete run of a program cancelling nothing completes every thread.** -/
theorem Complete.run (hc : P.Complete runs) (hn : ∀ t i c, ¬P.Cancels runs t i c) (t : Th) :
    ∃ s, Run (P.env t) (P.env t).start (runs t) s ∧ Exited (P.env t) s :=
  (hc t).imp fun _ h => ⟨h.1, h.2.resolve_right fun ⟨t', i, h⟩ => hn t' i _ h⟩

/-- Runs of the thread relation over code holding no `try_cancel` are scheduled. -/
theorem scheduled_of (hn : ∀ t, (P.env t).NoCancel) (hR : ∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s) :
    P.Scheduled runs :=
  have hno := noCancel_of hn hR
  ⟨fun t i j r he => absurd he (hno t i j r), fun _ _ _ _ => rfl, fun t i _ ⟨r, j, he, _⟩ => absurd he (hno t i j r)⟩

/-- **Runs completing every thread are complete.** -/
theorem complete_of (h : ∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s ∧ Exited (P.env t) s) : P.Complete runs :=
  fun t => (h t).imp fun _ h => ⟨h.1, .inl h.2⟩

/-- **Runs of the threads of a program whose code holds no `try_cancel`** (`Prog.Runs`): each from its start, their
meetings reading the instances read off them; scheduled, since nothing is cancelled (`scheduled_of`). -/
theorem runs_of (hn : ∀ t, (P.env t).NoCancel) (hR : ∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s)
    (hm : P.Met runs) : P.Runs runs :=
  ⟨hR, hm, scheduled_of hn hR⟩

/-- **In an execution of runs over code holding no `try_cancel`, no event is a `try_cancel`'s issue**: so a hang's
thread whose events are all done has exited, no done request having cancelled its cluster (`Prog.Hangs`). -/
theorem Executes.noCancel {E : Type} {G : Exec (ids Th Cta Clu L) E} (hx : P.Executes runs G)
    (hn : ∀ t, (P.env t).NoCancel) (hR : ∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s)
    {k : Nat} (e : E) (t : Th) (q : Th × Nat) (r : Nat) : G.ev e ≠ .own t q k (.issue (.tryCancel r)) := by
  intro he
  obtain ⟨name, -, -, hev, -⟩ := hx
  have h := hev e
  rw [he] at h
  rcases hne : name e with l | ⟨t', i, k', j⟩ | ⟨t', i, u, j⟩ <;> rw [hne] at h <;>
    simp only [evAt, Event.mapE, Option.some.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  · cases h
  · obtain ⟨x, hx, hxe⟩ := h
    cases hxe
    exact noCancel_of hn hR _ i j r hx
  · obtain ⟨_, -, _, -, h⟩ := h
    cases h

/-- **A program whose code holds no `try_cancel` never issues one after an observed failure** (`Exec.RetryCancel`,
`Exec.Wrong`). -/
theorem Executes.noRetryCancel {E : Type} {G : Exec (ids Th Cta Clu L) E} (hx : P.Executes runs G)
    (hn : ∀ t, (P.env t).NoCancel) (hR : ∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s) :
    ¬G.RetryCancel :=
  fun ⟨i₁, _, _, _, _, _, _, _, _, _, _, t₁, q₁, _, r₁, _, _, _, _, hi₁, _⟩ => hx.noCancel hn hR i₁ t₁ q₁ r₁ hi₁

/-- **A program whose code holds no `try_cancel` has no `try_cancel` unit** (`Exec.CancelIn`), so its lifetime faults
are remote accesses alone (`Exec.OutsideLifetime`). -/
theorem Executes.noCancelIn {E : Type} {G : Exec (ids Th Cta Clu L) E} (hx : P.Executes runs G)
    (hn : ∀ t, (P.env t).NoCancel) (hR : ∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s) (y : E) (l : L) :
    ¬G.CancelIn y l := by
  rintro ⟨-, i, r, -, ha⟩
  unfold Exec.asyncOp at ha
  split at ha
  · next t q k c he => cases ha; exact hx.noCancel hn hR i t q r he
  · cases ha

/-- **A hang's thread whose events are all done has exited** where no response cancels a cluster (`answer` none, as
a program built by hand gives by default; `Prog.Hangs`' other disjunct needs one that does). -/
theorem exited_of_answer (h : ∀ r, P.answer r = none) {E : Type} {G : Exec (ids Th Cta Clu L) E} {D : E → Prop}
    {t : Th} {s : TState R}
    (hd : Exited (P.env t) s ∨ ∃ e t' q r, D e ∧ G.ev e = .own t' q 0 (.issue (.tryCancel r)) ∧
      P.answer r = some (some (P.clu (P.cta t)))) : Exited (P.env t) s :=
  hd.resolve_right fun ⟨_, _, _, r, _, _, ha⟩ => by simp [h r] at ha

/-- **A hang's thread whose events are all done has exited** where the threads' code holds no `try_cancel`
(`Executes.noCancel`). -/
theorem Executes.exited {E : Type} {G : Exec (ids Th Cta Clu L) E} (hx : P.Executes runs G)
    (hn : ∀ t, (P.env t).NoCancel) (hR : ∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s) {D : E → Prop}
    {t : Th} {s : TState R}
    (hd : Exited (P.env t) s ∨ ∃ e t' q r, D e ∧ G.ev e = .own t' q 0 (.issue (.tryCancel r)) ∧
      P.answer r = some (some (P.clu (P.cta t)))) : Exited (P.env t) s :=
  hd.resolve_right fun ⟨e, t', q, r, _, he, _⟩ => hx.noCancel hn hR e t' q r he

end Prog

#print axioms Instr.step_issueAlone
#print axioms step_issueAlone
#print axioms Valid.issueAlone
#print axioms Run.issueAlone
#print axioms Prog.Executes.issuer
#print axioms Run.noCancel
#print axioms Prog.Executes.noRetryCancel
#print axioms Prog.Executes.noCancelIn
#print axioms Prog.Complete.run
#print axioms Prog.complete_of

/-- A footprint whose every location has width `k` has total width `k * length` (`Exec.Returns`'s number bound). -/
theorem width_sum {L : Type} {sp : L → Space} {fp : List L} {k : Nat}
    (hw : ∀ l ∈ fp, (sp l).bits = k) : (fp.map fun l => (sp l).bits).sum = k * fp.length := by
  induction fp with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, hw a (by simp)]
    rw [ih (fun l hl => hw l (List.mem_cons_of_mem _ hl)), Nat.mul_succ, Nat.add_comm]

/-- Two numbers below `2 ^ (k * len)` whose `k`-bit slices agree at every index below `len` are equal. -/
theorem num_eq_of_parts {k : Nat} : ∀ {len a b : Nat}, a < 2 ^ (k * len) → b < 2 ^ (k * len) →
    (∀ i < len, bits a (k * i) k = bits b (k * i) k) → a = b
  | 0, a, b, ha, hb, _ => by simp only [Nat.mul_zero, pow_zero, Nat.lt_one_iff] at ha hb; omega
  | len + 1, a, b, ha, hb, h => by
    have split : ∀ x : Nat, x < 2 ^ (k * (len + 1)) → x < 2 ^ k * 2 ^ (k * len) := fun x hx => by
      rw [← pow_add, Nat.add_comm, ← Nat.mul_succ]; exact hx
    have h0 := h 0 (by omega)
    simp only [bits, Nat.mul_zero, pow_zero, Nat.div_one] at h0
    have ih := num_eq_of_parts (k := k) (len := len) (a := a / 2 ^ k) (b := b / 2 ^ k)
      (Nat.div_lt_of_lt_mul (split a ha))
      (Nat.div_lt_of_lt_mul (split b hb))
      (fun i hi => by
        have e : ∀ x : Nat, bits (x / 2 ^ k) (k * i) k = bits x (k * (i + 1)) k := fun x => by
          rw [bits, bits, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm k (k * i), ← Nat.mul_succ]
        rw [e, e]; exact h (i + 1) (by omega))
    rw [← Nat.div_add_mod a (2 ^ k), ← Nat.div_add_mod b (2 ^ k), ih, h0]

end Lachesis

#print axioms Lachesis.Instr.step_st
#print axioms Lachesis.Instr.step_ld
