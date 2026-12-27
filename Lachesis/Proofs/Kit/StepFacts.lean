import Model.Prog
import Proofs.Kit.One
import Tools.Operands
import Tools.Issued

/-!
# What the thread step emits

`Step.lean`'s `Prog.evAt` names unit `u`'s issuer by its record's `u`th event of stage 0; that rests on what the thread
step emits, proved here: a record with unit work begins with its issues, one per unit, alone at stage 0
(`Rec.IssueAlone`, a copy's, a commit's, an MMA's record is its issues alone, a `tcgen05.ld`'s or `st`'s the issue and
then its meeting;
`Instr.step_issueAlone`, by a split over the instruction; then `step_issueAlone`, `Valid.issueAlone`,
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

/-- An unguarded line's step is its instruction's. -/
theorem step_unguarded {env : Env R L} {s : TState R} {told : Told} {pick : Pick} {i : Instr R} :
    step env s told pick none i = Instr.step env s told pick i := by
  simp [step, Guard.eval]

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

/-- The numbers a register can hold after a read of `k` bytes gave the value `v` (`Val.loaded`): one for a number, any
for a value that is none. -/
def Loaded (k : Nat) : Val → Nat → Prop
  | .num m, n => n = m % 2 ^ (8 * k)
  | _, _ => True

@[simp] theorem Val.loads (k : Nat) (v : Val) (n : Nat) : Loaded k v (v.loaded k n) := by cases v <;> simp [Loaded, Val.loaded]

/-- Each number a register can hold is what some pick loads. -/
theorem Loaded.pick {k : Nat} {v : Val} {n : Nat} (h : Loaded k v n) : v.loaded k n = n := by
  cases v <;> simp_all [Loaded, Val.loaded]

/-- A store's step, its elements' footprints given. -/
theorem Instr.step_st {env : Env R L} {s s' : TState R} {r : StepOut L} {sem : Strength Wr}
    {sp : Win} {k : Nat} {a : Src R} {xs : List (Src R)} {ls : List (List L)}
    {told : Told} {pick : Pick}
    (h : Instr.step env s told pick (.st sem sp k a xs) = some (r, s'))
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

/-- A load's step, its elements' footprints given: element `j` reads the value the line is told by its `j`th read. -/
theorem Instr.step_ld {env : Env R L} {s s' : TState R} {r : StepOut L} {told : Told} {pick : Pick} {sem : Strength Rd}
    {sp : Win} {k : Nat} {a : Src R} {ds : List R} {ls : List (List L)}
    (h : Instr.step env s told pick (.ld sem sp k ds a) = some (r, s'))
    (hE : env.elems sp k ds.length (s.num env a) = some ls) :
    r = ⟨[ls.zipIdx.map fun (l, j) => .acc ⟨l, .read sem .ret (told.own j)⟩], []⟩ ∧
      s' = (ds.zipIdx.foldl (fun t (d, j) => t.set d ((told.own j).loaded k (pick.num j))) s).adv := by
  cases hv : s.val env a with
  | none => simp [Instr.step, loadStep, hv] at h
  | some v =>
    rw [TState.num_of_val hv] at hE
    simpa [Instr.step, loadStep, hv, hE, eq_comm] using h

@[simp] theorem StepOut.fail_fails (r : StepOut L) : r.fail.fails = true := by simp [StepOut.fail, StepOut.fails]

/-- A record says that its line failed where one of its stages holds the failure. -/
theorem StepOut.fails_iff {r : StepOut L} : r.fails = true ↔ ∃ st ∈ r.own, Ev.fail ∈ st := by
  simp only [StepOut.fails, List.any_eq_true]
  exact exists_congr fun st => and_congr_right fun _ => ⟨fun ⟨e, he, h⟩ => by cases e <;> simp_all, fun h => ⟨_, h, rfl⟩⟩

/-- The membermask of a rendezvous of line `i` from `s`, as its step reads it (`Step.meetStep`): the full one where `i` has none. -/
def Instr.maskAt (env : Env R L) (s : TState R) (i : Instr R) : Nat := ((i.mask.bind (s.val env)).getD full) % 2 ^ 32

omit [DecidableEq R] in
theorem maskAt_full {env : Env R L} {s : TState R} {i : Instr R} (h : i.mask = some (.imm full)) : i.maskAt env s = full := by
  simp [Instr.maskAt, h, TState.val, full]

/-- The full membermask names every lane. -/
theorem full_names (q : Fin 32) : full.testBit q = true := by revert q; decide

omit [DecidableEq R] in
theorem names_full {env : Env R L} {s : TState R} {i : Instr R} (h : i.mask = some (.imm full)) :
    (i.maskAt env s).testBit env.lane := maskAt_full (env := env) (s := s) h ▸ full_names _

/-- Under the full membermask the participants are the lanes the launch holds. -/
theorem Env.peers_full (env : Env R L) : env.peers full = ((List.finRange 32).filter fun k => env.lanes.testBit k.val).length := by
  simp [Env.peers, Env.mates, full_names]

/-- **A rendezvous step, read**: its membermask names the lane, and its record and state are those of the instance under it. -/
theorem meetStep_read {env : Env R L} {s : TState R} {i : Instr R} {x : Nat} {ord : Bool} {told : Told} {pick : Pick}
    {rest : List (List (Ev L))} {t : Option (TState R)} {ok : Bool} {r : StepOut L} {s' : TState R}
    (h : meetStep env s i x ord told pick rest t ok = some (r, s')) :
    (i.maskAt env s).testBit env.lane ∧
      (let r : StepOut L := if MeetOk s told.ins && ok then ⟨syncEvs env s (i.maskAt env s) x ord told ++ rest, []⟩
          else ⟨[[meetEv env s (i.maskAt env s) x told.ins]], []⟩
       let t := if MeetOk s told.ins && ok then t else none
       if t.isSome then r else r.fail) = r ∧
      { (if MeetOk s told.ins && ok then t else none).elim (s.past env i pick) TState.adv with meets := s.meets + 1 } = s' := by
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
    Option.guard_eq_some'] at h
  obtain ⟨m, hm, v, hv, _, hn, hr, hs⟩ := h
  have e : i.maskAt env s = v % 2 ^ 32 := by simp [Instr.maskAt, hm, hv]
  exact ⟨e ▸ hn, e ▸ hr, hs⟩

/-- A rendezvous starts no unit. -/
theorem meetStep_unit {env : Env R L} {s : TState R} {i : Instr R} {x : Nat} {ord : Bool} {told : Told} {pick : Pick}
    {rest : List (List (Ev L))} {t : Option (TState R)} {ok : Bool} {r : StepOut L} {s' : TState R}
    (h : meetStep env s i x ord told pick rest t ok = some (r, s')) : r.unit = [] := by
  obtain ⟨-, rfl, -⟩ := meetStep_read h
  dsimp only
  split <;> split <;> rfl

/-- A paired allocator instruction's wait (`Env.peerWait`) is one weak read of the pair's allocators. -/
theorem Env.mem_peerWait {env : Env R L} {la : L} {blk : Bool} {c : Cond} {w : Val} {st : List (Ev L)}
    (h : st ∈ env.peerWait la blk c w) : st = [.acc ⟨[la], .read .weak (.wait c) w⟩] := by
  unfold Env.peerWait at h
  split at h <;> simp_all

/-- Without a pair (`.cta_group::1`) there is no wait. -/
theorem Env.peerWait_unpaired {env : Env R L} (h : env.pair = none) (la : L) (blk : Bool) (c : Cond) (w : Val) :
    env.peerWait la blk c w = [] := by
  cases blk <;> simp [Env.peerWait, h]

/-- An allocator instruction's step (`tcStep`) starts no unit. -/
theorem tcStep_unit {env : Env R L} {s : TState R} {i : Instr R} {x : Nat} {told : Told} {pick : Pick}
    {rest : Unit → Option (List (List (Ev L)))} {after : List (List (Ev L))} {r : StepOut L} {s' : TState R}
    (h : tcStep env s i x told pick rest after = some (r, s')) :
    r.unit = [] := by
  unfold tcStep at h
  dsimp only at h
  split at h
  · cases hre : rest () with
    | none => simp [hre] at h
    | some l => rw [hre] at h; exact meetStep_unit h
  · exact meetStep_unit h

/-- `tensormap.cp_fenceproxy`'s step issues no unit. -/
theorem cpFenceProxy_unit {env : Env R L} {s : TState R} {told : Told} {pick : Pick} {dst src : Src R}
    {r : StepOut L} {s' : TState R} (h : Instr.step env s told pick (.cpFenceProxy dst src) = some (r, s')) : r.unit = [] := by
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨_, -, _, -, ⟨_, _⟩, -, h⟩ := h
  split at h <;> simp [Option.bind_eq_some_iff] at h <;> (try cases_type* Exists And) <;> subst_vars <;> rfl

/-- A bulk copy's record is one issue for each unit, of one operation. -/
theorem cpBulk_own {env : Env R L} {s : TState R} {dw sw : Win} {dst src : Src R} {sz : Span R} {mb cm : Option (Src R)} {g : Bool}
    {told : Told} {pick : Pick} {r : StepOut L} {s' : TState R}
    (h : Instr.step env s told pick (.cpBulk dw sw dst src sz mb cm g) = some (r, s')) :
    (∃ rest, r.own = r.unit.map (fun _ => .issue (if mb.isSome then .bulkMb else .bulkGroup)) :: rest ∧ ∀ st ∈ rest, st = [.fail]) ∧
      s' = s.adv := by
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, hm, h⟩ := Option.bind_eq_some_iff.mp h
  iterate 6 obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  refine ⟨?_, rfl⟩
  have hk : ∀ (o : AsyncOp) (us : List (List (Access L Nat .unit))) (b : Bool), ∃ rest,
      (if b then (⟨[us.map fun _ => .issue o], us⟩ : StepOut L) else StepOut.fail ⟨[us.map fun _ => .issue o], us⟩).own =
        (if b then (⟨[us.map fun _ => .issue o], us⟩ : StepOut L) else StepOut.fail ⟨[us.map fun _ => .issue o], us⟩).unit.map (fun _ => .issue o) :: rest ∧
        ∀ st ∈ rest, st = [.fail] := by
    intro o us b
    cases b
    · exact ⟨[[.fail]], rfl, by simp⟩
    · exact ⟨[], rfl, by simp⟩
  cases mb with
  | none => cases hm; exact hk ..
  | some m =>
    simp only [Option.mapM_some, Option.map_eq_map, Option.map_eq_some_iff] at hm
    obtain ⟨_, -, rfl⟩ := hm; exact hk ..

/-- What a `multimem` instruction does at each memory. -/
def MultiOp.Does (k : Nat) : MultiOp R → Op Empty .thread → Prop
  | .st sem _, x => ∃ n, x = .write sem n
  | .red sem o _, x => ∃ b v, x = .rmw sem (.atom (.alu o) [b] k) none v
  | .ldReduce sem _ _, x => ∃ v, x = .read sem .ret v

/-- A `multimem` instruction's step is one stage of accesses, in a launch with multimem addresses alone (`Env.multi`); it
writes a register only where it loads. -/
theorem multimem_read {env : Env R L} {s : TState R} {told : Told} {pick : Pick} {k m : Nat} {a : Src R} {op : MultiOp R}
    {r : StepOut L} {s' : TState R} (h : Instr.step env s told pick (.multimem k m a op) = some (r, s')) :
    env.multi ≠ [] ∧ (∃ as : List (Access L Empty .thread), r = ⟨[as.map .acc], []⟩ ∧ ∀ b ∈ as, op.Does k b.op) ∧
      (s' = s.adv ∨ ∃ sem o d x, op = .ldReduce sem o d ∧ s' = (s.set d x).adv) := by
  cases op <;> simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_some, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq, Option.guard_eq_some'] at h
  case ldReduce =>
    obtain ⟨n, -, _, hn, -, -, rfl, rfl⟩ := h
    exact ⟨fun e => hn (by simp [e]), ⟨_, congrArg (fun l => (⟨[l], []⟩ : StepOut L)) (List.map_map ..).symm, by simp [MultiOp.Does]⟩,
      .inr ⟨_, _, _, _, rfl, rfl⟩⟩
  all_goals
    obtain ⟨n, -, _, hn, _, -, rfl, rfl⟩ := h
    exact ⟨fun e => hn (by simp [e]), ⟨_, congrArg (fun l => (⟨[l], []⟩ : StepOut L)) (List.map_map ..).symm, by simp [MultiOp.Does]⟩,
      .inl rfl⟩

set_option maxHeartbeats 1000000 in
/-- **Every record an instruction's step emits is `StepOut.IssueAlone`**, arm by arm. -/
theorem Instr.step_issueAlone {env : Env R L} {s : TState R} {told : Told} {pick : Pick} {i : Instr R} {r : StepOut L}
    {s' : TState R} (h : Instr.step env s told pick i = some (r, s')) : r.IssueAlone := by
  cases i
  -- Read with `simp only`: the other arms' route on this arm's guard hits the kernel's recursion limit.
  case activemask =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, -, rfl, -⟩ := h
    simp [StepOut.IssueAlone]
  case trap => simp [Instr.step] at h
  case mmaSync =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    exact fun hu => absurd (meetStep_unit (by assumption)) hu
  case bar f =>
    cases f <;> simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.bind_some] at h <;> cases_type* Exists And <;> exact fun hu => absurd (meetStep_unit (by assumption)) hu
  case alloc =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    exact fun hu => absurd (tcStep_unit (by assumption)) hu
  case dealloc =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    exact fun hu => absurd (tcStep_unit (by assumption)) hu
  case relinquish =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    exact fun hu => absurd (tcStep_unit (by assumption)) hu
  case cpAsync =>
    simp [Instr.step, Option.bind_eq_some_iff] at h
    cases_type* And Exists
    (try split_ifs at *) <;> (try simp [Option.bind_eq_some_iff] at *) <;> (try cases_type* And Exists) <;>
      (try subst_vars) <;> simp [StepOut.IssueAlone]
  case cpBulk => exact fun _ => ⟨_, (cpBulk_own h).1.imp fun _ h => h.1⟩
  case multimem => obtain ⟨-, ⟨_, rfl, -⟩, -⟩ := multimem_read h; simp [StepOut.IssueAlone]
  case brx =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, rfl, -⟩ := h
    split <;> simp [StepOut.IssueAlone, StepOut.fail]
  case cpFenceProxy => exact fun hu => absurd (cpFenceProxy_unit h) hu
  case cpArrive inc _ =>
    cases inc <;> simp [Instr.step, Option.bind_eq_some_iff] at h <;> (try cases_type* And Exists) <;>
      (try subst_vars) <;> simp [StepOut.IssueAlone]
  case clcQuery _ _ _ fld =>
    cases fld <;> simp [Instr.step, Option.bind_eq_some_iff] at h <;> (try split_ifs at *) <;>
      (try simp at *) <;> (try cases_type* And Exists) <;> (try subst_vars) <;> simp [StepOut.IssueAlone]
  all_goals
    simp [Instr.step, loadStep, meetStep, meetEv, barEvs, tcIssue, Instr.mask, full, Option.bind_eq_some_iff] at h
    (try split_ifs at h) <;> (try simp at h) <;> (try cases_type* And Exists) <;> (try subst_vars)
  all_goals try split_ifs
  all_goals simp [StepOut.IssueAlone, StepOut.fail]

/-- Every record the step of a line emits is `StepOut.IssueAlone`. -/
theorem step_issueAlone {env : Env R L} {s : TState R} {g : Guard R} {told : Told} {pick : Pick} {i : Instr R} {r : StepOut L}
    {s' : TState R} (h : step env s told pick g i = some (r, s')) : r.IssueAlone := by
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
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
  · obtain ⟨_, _, h⟩ := h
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

/-! ## `try_cancel`'s issue, and a failure -/

/-- A record holding no `try_cancel`'s issue (`AsyncOp.tryCancel`). -/
def StepOut.NoCancel {L : Type} (r : StepOut L) : Prop := ∀ st ∈ r.own, ∀ x, Ev.issue (.tryCancel x) ∉ st

/-- A `try_cancel`'s issue or an exit. -/
@[simp] def Ev.rare {L : Type} : Ev L → Bool
  | .exit | .issue (.tryCancel _) => true
  | _ => false

/-- A record holding none of them. -/
def StepOut.Common {L : Type} (r : StepOut L) : Prop := ∀ st ∈ r.own, ∀ e ∈ st, e.rare = false

theorem StepOut.Common.fail {r : StepOut L} (h : r.Common) : r.fail.Common := by
  intro st hst
  rcases List.mem_append.1 hst with hst | hst
  · exact h st hst
  · simp_all

/-- A rendezvous whose own stages issue neither issues neither. -/
theorem meetStep_common {env : Env R L} {s : TState R} {i : Instr R} {x : Nat} {ord : Bool} {told : Told} {pick : Pick}
    {rest : List (List (Ev L))} {t : Option (TState R)} {ok : Bool} {r : StepOut L} {s' : TState R}
    (hr : ∀ st ∈ rest, ∀ e ∈ st, e.rare = false) (h : meetStep env s i x ord told pick rest t ok = some (r, s')) :
    r.Common := by
  obtain ⟨-, rfl, -⟩ := meetStep_read h
  have base : (if (MeetOk s told.ins && ok) = true then ⟨syncEvs env s (i.maskAt env s) x ord told ++ rest, []⟩
      else ⟨[[meetEv env s (i.maskAt env s) x told.ins]], []⟩ : StepOut L).Common := by
    split
    · intro st hst
      rcases List.mem_append.1 hst with hst | hst
      · simp only [syncEvs, List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl <;> simp [meetEv]
      · exact hr st hst
    · simp [StepOut.Common, meetEv]
  have either : ∀ (b : Bool) (q : StepOut L), q.Common → (if b then q else q.fail).Common := by
    rintro (_ | _) q hq <;> [exact hq.fail; exact hq]
  exact either _ _ base

/-- An allocator instruction's step (`tcStep`) whose stages issue no `try_cancel` issues none. -/
theorem tcStep_common {env : Env R L} {s : TState R} {i : Instr R} {x : Nat} {told : Told} {pick : Pick}
    {rest : Unit → Option (List (List (Ev L)))} {after : List (List (Ev L))} {r : StepOut L} {s' : TState R}
    (hr : ∀ l, rest () = some l → ∀ st ∈ l, ∀ e ∈ st, e.rare = false)
    (ha : ∀ st ∈ after, ∀ e ∈ st, e.rare = false)
    (h : tcStep env s i x told pick rest after = some (r, s')) : r.Common := by
  unfold tcStep at h
  dsimp only at h
  split at h
  · cases hre : rest () with
    | none => simp [hre] at h
    | some l =>
      rw [hre] at h
      refine meetStep_common ?_ h
      intro st hst
      rcases List.mem_append.1 hst with hst | hst
      · exact hr l hre st hst
      · exact ha st hst
  · refine meetStep_common ?_ h
    intro st hst
    exact ha st (by simpa using hst)

set_option maxHeartbeats 1000000 in
/-- **A step of an instruction other than `try_cancel` and `exit` issues no `try_cancel` and no exit**, arm by arm (as
`Instr.step_issueAlone`). -/
theorem Instr.step_common {env : Env R L} {s : TState R} {told : Told} {pick : Pick} {i : Instr R} {r : StepOut L}
    {s' : TState R} (hi : ∀ a mb cm, i ≠ .tryCancel a mb cm) (he : i ≠ .exit) (h : Instr.step env s told pick i = some (r, s')) :
    r.Common := by
  cases i
  case tryCancel a mb cm => exact absurd rfl (hi a mb cm)
  case exit => exact absurd rfl he
  case activemask =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, -, rfl, -⟩ := h
    simp [Ev.rare, StepOut.Common]
  case trap => simp [Instr.step] at h
  case mmaSync =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine meetStep_common ?_ (by assumption)
    simp
  case bar f =>
    cases f <;> simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.bind_some] at h <;> cases_type* Exists And <;> refine meetStep_common ?_ (by assumption) <;> simp [barEvs]
  case alloc =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine tcStep_common (fun l hl => ?_) ?_ (by assumption)
    · split at hl <;> simp [Option.bind_eq_some_iff] at hl <;> (try cases_type* And Exists) <;> (try subst_vars) <;>
        simp <;> (try split) <;> (try simp) <;> intro st hst x hx <;> cases_type* Or Exists And <;> subst_vars <;> simp at hx <;> simp [hx]
    · simp
  case dealloc =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine tcStep_common (fun l hl => ?_) ?_ (by assumption)
    · simp [Option.bind_eq_some_iff] at hl
      (try cases_type* And Exists) <;> (try subst_vars) <;> simp
    · intro st hst; obtain rfl := Env.mem_peerWait hst; simp
  case relinquish =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine tcStep_common (fun l hl => ?_) ?_ (by assumption)
    · cases hl; simp
    · intro st hst; obtain rfl := Env.mem_peerWait hst; simp
  case cpAsync =>
    simp [Instr.step, Option.bind_eq_some_iff] at h
    cases_type* And Exists
    (try split_ifs at *) <;> (try simp [Option.bind_eq_some_iff] at *) <;> (try cases_type* And Exists) <;>
      (try subst_vars) <;> simp [Ev.rare, StepOut.Common]
  case multimem => obtain ⟨-, ⟨_, rfl, -⟩, -⟩ := multimem_read h; simp [StepOut.Common]
  case cpBulk mb _ _ =>
    obtain ⟨rest, ho, hf⟩ := (cpBulk_own h).1
    intro st hst
    rw [ho] at hst
    rcases List.mem_cons.1 hst with rfl | hst
    · cases mb <;> simp
    · simp [hf st hst]
  case brx =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, rfl, -⟩ := h
    split <;> simp [StepOut.Common, StepOut.fail]
  case cpFenceProxy =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨_, -, _, -, ⟨_, _⟩, hm, h⟩ := h
    have hn := meetStep_common (by simp) hm
    split at h <;> simp [Option.bind_eq_some_iff] at h <;> (try cases_type* Exists And) <;> subst_vars <;>
      simpa [Ev.rare, StepOut.Common, or_imp, forall_and] using hn
  case cpArrive inc _ =>
    cases inc <;> simp [Instr.step, Option.bind_eq_some_iff] at h <;> (try cases_type* And Exists) <;>
      (try subst_vars) <;> simp [Ev.rare, StepOut.Common]
  case clcQuery _ _ _ fld =>
    cases fld <;> simp [Instr.step, Option.bind_eq_some_iff] at h <;> (try split_ifs at *) <;>
      (try simp at *) <;> (try cases_type* And Exists) <;> (try subst_vars) <;> simp [Ev.rare, StepOut.Common]
  all_goals
    simp [Instr.step, loadStep, meetStep, meetEv, barEvs, tcStep, tcIssue, Instr.mask, full, Option.bind_eq_some_iff] at h
    (try cases_type* And Exists) <;> (try split_ifs at *) <;> (try simp only [Prod.mk.injEq] at *) <;>
      (try cases_type* And Exists) <;> (try subst_vars)
  all_goals (try split) <;> simp [Mma.issue, Ev.rare, StepOut.Common, StepOut.fail, syncEvs, meetEv, barEvs]

/-- A step of a line other than a `try_cancel` or an `exit` issues no `try_cancel` and no exit. -/
theorem step_common {env : Env R L} {s : TState R} {g : Guard R} {told : Told} {pick : Pick} {i : Instr R} {r : StepOut L}
    {s' : TState R} (hi : ∀ a mb cm, i ≠ .tryCancel a mb cm) (he : i ≠ .exit) (h : step env s told pick g i = some (r, s')) : r.Common := by
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  split at h
  · exact Instr.step_common hi he h
  · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp [Ev.rare, StepOut.Common]

/-- Whether no step of the instruction says that its line failed: it meets nowhere, reads no table of branches and copies
by no map. -/
def Instr.quiet : Instr R → Bool
  | .brx .. | .cpBulk .. => false
  | i => i.mask.isNone

set_option maxHeartbeats 1000000 in
/-- A step of a line whose instruction is `quiet` does not fail. -/
theorem Valid.quiet {env : Env R L} {s s' : TState R} {r : StepOut L} {g : Guard R} {i : Instr R} (h : Valid env s r s')
    (hc : env.code[s.pc]? = some (g, i)) (hi : i.quiet = true) : r.fails = false := by
  simp only [Valid, hc] at h
  obtain ⟨told, pick, h⟩ := h
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨b, -, h⟩ := h
  cases b with
  | false => cases h; rfl
  | true =>
    simp only [if_true] at h
    cases i <;> try (cases hi; done)
    case cpAsync =>
      simp [Instr.step, Option.bind_eq_some_iff] at h
      cases_type* And Exists
      split_ifs at * <;> simp [Option.bind_eq_some_iff] at * <;> cases_type* And Exists <;> subst_vars <;> simp [StepOut.fails]
    all_goals
      simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      try split at h
      all_goals try simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      all_goals (repeat obtain ⟨_, h⟩ := h) <;> subst_vars
      all_goals first | rfl | (simp [StepOut.fails]; done) | (split <;> simp [StepOut.fails])

/-- A run over code whose every instruction is `quiet` holds no record of a failure. -/
theorem Run.quiet {env : Env R L} (hc : ∀ gi ∈ env.code, gi.2.quiet = true) : ∀ {rs : List (StepOut L)} {s u : TState R}, Run env s rs u →
    ∀ r ∈ rs, r.fails = false
  | [], _, _, _ => nofun
  | r :: rs, s, _, ⟨_, hv, h⟩ => List.forall_mem_cons.2 ⟨by
      cases k : env.code[s.pc]? with
      | none => simp [Valid, k] at hv
      | some gi => exact hv.quiet k (hc gi (List.mem_of_getElem? k)), Run.quiet hc h⟩

/-- An `exit` line's step records an exit and leaves the thread exited, or, its guard false, records nothing. -/
theorem step_exit {env : Env R L} {s : TState R} {told : Told} {pick : Pick} {g : Guard R} {r : StepOut L}
    {s' : TState R} (h : step env s told pick g .exit = some (r, s')) : r = ⟨[[.exit]], []⟩ ∧ Exited env s' ∨ r = ⟨[], []⟩ := by
  simp only [step, Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨_, -, h⟩ := h
  split at h <;> cases h
  · exact .inl ⟨rfl, by simp [Exited]⟩
  · exact .inr rfl

/-- Code holding no `try_cancel`. -/
def Env.NoCancel (env : Env R L) : Prop := ∀ g a mb cm, (g, Instr.tryCancel a mb cm) ∉ env.code

/-- A record of the thread relation over code holding no `try_cancel` issues none. -/
theorem Valid.noCancel {env : Env R L} {s : TState R} {r : StepOut L} {s' : TState R} (hn : env.NoCancel)
    (h : Valid env s r s') : r.NoCancel := by
  unfold Valid at h
  split at h
  · rename_i g i hl
    obtain ⟨_, _, h⟩ := h
    by_cases he : i = .exit
    · subst he
      rcases step_exit h with ⟨rfl, -⟩ | rfl <;> simp [StepOut.NoCancel]
    have c := step_common (fun a mb cm he => hn g a mb cm (he ▸ List.mem_of_getElem? hl)) he h
    exact fun st hst x hx => by simpa using c st hst _ hx
  · exact h.elim

/-- **A run over code holding no `try_cancel` issues none.** -/
theorem Run.noCancel {env : Env R L} (hn : env.NoCancel) :
    ∀ {s : TState R} {rs : List (StepOut L)} {s'' : TState R}, Run env s rs s'' → ∀ r ∈ rs, r.NoCancel
  | _, [], _, _, r, hr => by simp at hr
  | _, _ :: _, _, ⟨_, hv, hrun⟩, r, hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hv.noCancel hn
    · exact Run.noCancel hn hrun r hr

/-- What a step does with the rare events: one that emits an exit leaves the thread exited; and a `try_cancel` is issued at stage 0. -/
theorem Valid.rare {env : Env R L} {s : TState R} {r : StepOut L} {s' : TState R} (h : Valid env s r s') {k : Nat}
    {st : List (Ev L)} (hk : r.own[k]? = some st) :
    (Ev.exit ∈ st → Exited env s') ∧ ∀ x, Ev.issue (.tryCancel x) ∈ st → k = 0 := by
  unfold Valid at h
  split at h
  · rename_i g i hl
    obtain ⟨_, _, h⟩ := h
    by_cases he : i = .exit
    · subst he
      rcases step_exit h with ⟨rfl, k⟩ | rfl <;> simp [List.getElem?_singleton] at hk
      obtain ⟨rfl, rfl⟩ := hk; simpa using k
    by_cases hi : ∀ a mb cm, i ≠ .tryCancel a mb cm
    · have c := step_common hi he h st (List.mem_of_getElem? hk)
      exact ⟨fun hx => by simpa using c _ hx, fun x hx => by simpa using c _ hx⟩
    · push_neg at hi
      obtain ⟨a, mb, cm, rfl⟩ := hi
      simp only [step, Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
      obtain ⟨_, -, h⟩ := h
      split at h <;> simp [Option.bind_eq_some_iff] at h <;> cases_type* Exists And <;> subst_vars <;>
        simp [List.getElem?_singleton] at hk
      obtain ⟨rfl, rfl⟩ := hk; simp
  · exact h.elim

/-- A run that records an exit ends exited, and its `try_cancel`s are issued at stage 0. -/
theorem Run.rare {env : Env R L} : ∀ {rs : List (StepOut L)} {s u : TState R}, Run env s rs u → ∀ r ∈ rs, ∀ {k st}, r.own[k]? = some st →
    (Ev.exit ∈ st → Exited env u) ∧ ∀ x, Ev.issue (.tryCancel x) ∈ st → k = 0
  | [], _, _, _, _, hr => nomatch hr
  | _ :: rs, _, _, ⟨_, hv, h⟩, r, hr => fun hk => (List.mem_cons.1 hr).elim (fun e => by
      subst e
      refine ⟨fun hx => ?_, (hv.rare hk).2⟩
      have k := (hv.rare hk).1 hx
      cases rs with
      | nil => cases h; exact k
      | cons => obtain ⟨_, hv, -⟩ := h; simp [Valid, show env.code[_]? = none from k] at hv) fun hr => Run.rare h r hr hk

/-! ## Executions of a program -/

namespace Prog

variable {Th Cta Clu : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [Inhabited Cta]
  [Inhabited Clu] [Inhabited L] {host : HostProgram Clu L} {P : Prog Th Cta Clu L R host} {runs : Th → List (StepOut L)} {E : Type}
  {G : Exec (ids Th Cta Clu L host) E}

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
  ⟨fun t i j r he => absurd he (hno t i j r), fun t i _ ⟨r, j, he, _⟩ => absurd he (hno t i j r), fun t i _ ⟨r, j, he, _⟩ => absurd he (hno t i j r)⟩

section
variable {host : HostProgram Clu L} {P : Prog Th Cta Clu L R host} {rs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L host) E}
omit [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [Inhabited Clu] [Inhabited L]

/-- An execution's records hold a failure exactly where a line of it failed. -/
theorem Executes.failed_iff (hx : P.Executes rs G) : G.Failed ↔ ∃ t, ∃ r ∈ rs t, ∃ evs ∈ r.own, Ev.fail ∈ evs := by
  obtain ⟨name, -, all, ev, -⟩ := hx
  constructor
  · rintro ⟨e, t, q, k, he⟩
    have h := ev e
    rw [he] at h
    cases hn : name e with
    | init l => simp [hn, evAt, Event.mapE] at h
    | unit t i u j => simp [hn, evAt, Event.mapE, Option.bind_eq_some_iff] at h
    | own t i k' j =>
      simp only [hn, evAt, ownAt, Event.mapE, Option.map_eq_some_iff, Option.bind_eq_some_iff, Event.own.injEq] at h
      obtain ⟨x, ⟨r, hr, st, hs, hj⟩, -, -, -, rfl⟩ := h
      exact ⟨t, r, List.mem_of_getElem? hr, st, List.mem_of_getElem? hs, List.mem_of_getElem? hj⟩
  · rintro ⟨t, r, hr, st, hs, hf⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hs
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hf
    have at' : P.evAt rs (.own t i k j) = some (.own t (t, i) k .fail) := by simp [evAt, ownAt, hi, hk, hj]
    obtain ⟨e, hne⟩ := all (.own t i k j) (by simp [at'])
    have h := ev e
    rw [hne, at'] at h
    refine ⟨e, t, (t, i), k, ?_⟩
    cases hv : G.ev e <;> rw [hv] at h <;> cases h
    rfl

/-- No record of an execution without a failed line says that its line failed. -/
theorem Executes.quiet (hx : P.Executes rs G) (ok : ¬G.Failed) (t : Th) : ∀ r ∈ rs t, r.fails = false :=
  fun r hr => Bool.eq_false_iff.2 fun hf => ok (hx.failed_iff.2 ⟨t, r, hr, StepOut.fails_iff.1 hf⟩)

end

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
theorem Executes.noCancel {E : Type} {G : Exec (ids Th Cta Clu L host) E} (hx : P.Executes runs G)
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
theorem Executes.noRetryCancel {E : Type} {G : Exec (ids Th Cta Clu L host) E} (hx : P.Executes runs G)
    (hn : ∀ t, (P.env t).NoCancel) (hR : ∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s) :
    ¬G.RetryCancel :=
  fun ⟨i₁, _, _, _, _, _, _, _, _, _, _, t₁, q₁, _, r₁, _, _, _, _, hi₁, _⟩ => hx.noCancel hn hR i₁ t₁ q₁ r₁ hi₁

/-- **A program whose code holds no `try_cancel` has no `try_cancel` unit** (`Exec.CancelIn`), so its lifetime faults
are remote accesses alone (`Exec.OutsideLifetime`). -/
theorem Executes.noCancelIn {E : Type} {G : Exec (ids Th Cta Clu L host) E} (hx : P.Executes runs G)
    (hn : ∀ t, (P.env t).NoCancel) (hR : ∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s) (y : E) (l : L) :
    ¬G.CancelIn y l := by
  rintro ⟨-, i, r, -, ha⟩
  unfold Exec.asyncOp at ha
  split at ha
  · next t q k c he => cases ha; exact hx.noCancel hn hR i t q r he
  · cases ha

/-- **A hang's thread whose events are all done has exited** where no response cancels a cluster (`answer` none, as
a program built by hand gives by default; `Prog.Hangs`' other disjunct needs one that does). -/
theorem exited_of_answer (h : ∀ r, P.answer r = none) {E : Type} {G : Exec (ids Th Cta Clu L host) E} {D : E → Prop}
    {t : Th} {s : TState R}
    (hd : Exited (P.env t) s ∨ ∃ e t' q r, D e ∧ G.ev e = .own t' q 0 (.issue (.tryCancel r)) ∧
      P.answer r = some (some (P.clu (P.cta t)))) : Exited (P.env t) s :=
  hd.resolve_right fun ⟨_, _, _, r, _, _, ha⟩ => by simp [h r] at ha

/-- **A hang's thread whose events are all done has exited** where the threads' code holds no `try_cancel`
(`Executes.noCancel`). -/
theorem Executes.exited {E : Type} {G : Exec (ids Th Cta Clu L host) E} (hx : P.Executes runs G)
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
