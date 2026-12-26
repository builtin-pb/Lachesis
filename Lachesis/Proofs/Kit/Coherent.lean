import Proofs.Kit.Events
import Proofs.Kit.StepFacts

/-!
# Sources of non-coherent reads and competing read operations

The property depends only on the decoded body. In particular it holds before using any memory order and in the presence of failed meetings.
-/

namespace Lachesis

variable {R L : Type} [DecidableEq R]

/-- Every numerical thread read operation (`Op.readOp`) supplying a result, including
the answering read of a numeric poll, is a weak data read. With `queries`, exclude one-shot queries as well. -/
def Instr.weakReads (i : Instr R) (queries := false) : Bool := match i with
  | .test .. => !queries
  | .ld (.strong ..) .. | .spin (.strong ..) .. | .atom (.strong ..) .. | .casSpin (.strong ..) ..
  | .multimem _ _ _ (.ldReduce (.strong ..) ..) => false
  | _ => true

/-- The two instruction checks are independent. Internal probes followed by a blocking object read do not return data. -/
private def Ev.inClass (nc weak queries : Bool) : Ev L → Prop
  | .acc ⟨_, .nc _⟩ => nc = false
  | .acc a => weak → a.op.readOp → (a.op.obj = false ∨ queries ∧ a.op.query ∧ a.op.blocks = false) → a.op.scope? = none
  | _ => True

private def StepOut.Classified (nc weak queries : Bool) (r : StepOut L) : Prop :=
  (∀ st ∈ r.own, ∀ x ∈ st, Ev.inClass nc weak queries x) ∨
  weak ∧ ∃ pre, ∃ a : Access L Empty .thread, r.own = pre ++ [[.acc a]] ∧ a.op.blocks ∧ a.op.obj

variable {nc weak queries : Bool}

private theorem meet_inClass {env : Env R L} {s : TState R} {i : Instr R} {x : Nat} {ord : Bool} {told : Told} {pick : Pick}
    {rest : List (List (Ev L))} {t : Option (TState R)} {ok : Bool} {r : StepOut L} {s' : TState R}
    (hr : ∀ st ∈ rest, ∀ x ∈ st, Ev.inClass nc weak queries x)
    (h : meetStep env s i x ord told pick rest t ok = some (r, s')) : ∀ st ∈ r.own, ∀ x ∈ st, Ev.inClass nc weak queries x := by
  obtain ⟨-, rfl, -⟩ := meetStep_read h
  dsimp only
  split <;> split <;> simpa [StepOut.fail, Ev.inClass, syncEvs, meetEv, Op.readOp, Op.obj, Op.query, Op.blocks, Cond.obj, or_imp, forall_and] using hr

private theorem tc_coherent {env : Env R L} {s : TState R} {i : Instr R} {x : Nat} {told : Told} {pick : Pick}
    {rest : Unit → Option (List (List (Ev L)))} {after : List (List (Ev L))} {r : StepOut L} {s' : TState R}
    (hr : ∀ l, rest () = some l → ∀ st ∈ l, ∀ x ∈ st, Ev.inClass nc weak queries x)
    (ha : ∀ st ∈ after, ∀ x ∈ st, Ev.inClass nc weak queries x)
    (h : tcStep env s i x told pick rest after = some (r, s')) : r.Classified nc weak queries := by
  unfold tcStep at h
  dsimp only at h
  split at h
  · cases hre : rest () with
    | none => simp [hre] at h
    | some l =>
      rw [hre] at h
      refine .inl (meet_inClass ?_ h)
      intro st hst
      rcases List.mem_append.1 hst with hst | hst
      · exact hr l hre st hst
      · exact ha st hst
  · refine .inl (meet_inClass ?_ h)
    intro st hst
    exact ha st (by simpa using hst)

private theorem tc_ends {env : Env R L} {s : TState R} {i : Instr R} {x : Nat} {told : Told} {pick : Pick}
    {rest : Unit → Option (List (List (Ev L)))} {a : Access L Empty .thread} {r : StepOut L} {s' : TState R}
    (h : tcStep env s i x told pick rest [[.acc a]] = some (r, s')) (hb : a.op.blocks) (ho : a.op.obj) :
    r.Classified nc true queries := by
  have hm : ∃ pre, meetStep env s i x false told pick (pre ++ [[.acc a]]) (some s) (ArgOk x told.ins) = some (r, s') := by
    unfold tcStep at h
    dsimp only at h
    split at h
    · cases hr : rest () with
      | none => simp [hr] at h
      | some l => rw [hr] at h; exact ⟨l, h⟩
    · exact ⟨[], h⟩
  obtain ⟨pre, h⟩ := hm
  obtain ⟨-, rfl, -⟩ := meetStep_read h
  cases MeetOk s told.ins && ArgOk x told.ins
  · left; simp [Ev.inClass, meetEv, StepOut.fail]
  · right; exact ⟨rfl, syncEvs env s (i.maskAt env s) x false told ++ pre, a, List.append_assoc .. |>.symm, hb, ho⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem coherent_of_step {env : Env R L} {s : TState R} {i : Instr R} {told : Told} {pick : Pick}
    {r : StepOut L} {s' : TState R} (hi : nc → ∀ k ds a, i ≠ .ldNc k ds a) (hw : weak → i.weakReads queries)
    (h : Instr.step env s told pick i = some (r, s')) : r.Classified nc weak queries := by
  cases i
  case waitLoop =>
    simp [Instr.step, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    subst_vars
    cases weak
    · left; simp [Ev.inClass]
    · right; exact ⟨rfl, [_], _, rfl, rfl, rfl⟩
  case activemask =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, -, rfl, -⟩ := h
    left; simp [Ev.inClass, Op.readOp, Op.obj, Op.query, Op.blocks, Cond.obj, Upd.obj]
  case trap => simp [Instr.step] at h
  case cpFenceProxy =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨_, -, _, -, ⟨r0, s0⟩, hm, h⟩ := h
    have h0 := meet_inClass (nc := nc) (weak := weak) (queries := queries) (by simp) hm
    left
    split at h <;> simp [Option.bind_eq_some_iff] at h <;> (try cases_type* Exists And) <;> subst_vars <;>
      simpa [Ev.inClass, Op.readOp, Op.obj, Op.query, Op.blocks, Op.scope?, or_imp, forall_and] using h0
  case mmaSync =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine .inl (meet_inClass ?_ (by assumption))
    simp
  case bar f =>
    cases f <;> simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.bind_some] at h <;> cases_type* Exists And <;> refine .inl (meet_inClass ?_ (by assumption)) <;>
      simp [barEvs, Ev.inClass, Op.readOp, Op.obj, Op.query, Op.blocks, Cond.obj]
  case alloc =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    cases weak
    · refine tc_coherent (fun l hl => ?_) ?_ (by assumption)
      · split at hl <;> simp [Option.bind_eq_some_iff] at hl <;> (try cases_type* And Exists) <;> (try subst_vars) <;>
          simp [Ev.inClass] <;> (try split) <;> (try simp) <;> intro st hst <;> cases_type* Or Exists And <;> subst_vars <;> simp
      · simp [Ev.inClass]
    · refine tc_ends (by assumption) rfl rfl
  case dealloc =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine tc_coherent (fun l hl => ?_) ?_ (by assumption)
    · simp [Option.bind_eq_some_iff] at hl
      (try cases_type* And Exists); (try subst_vars); simp [Ev.inClass, Op.readOp, Op.obj, Op.query, Op.blocks, Cond.obj, Upd.obj]
    · intro st hst; obtain rfl := Env.mem_peerWait hst; simp [Ev.inClass, Op.readOp, Op.obj, Op.query, Op.blocks, Cond.obj]
  case relinquish =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine tc_coherent (fun l hl => ?_) ?_ (by assumption)
    · cases hl; simp [Ev.inClass, Op.readOp, Op.obj, Op.query, Op.blocks, Cond.obj, Upd.obj]
    · intro st hst; obtain rfl := Env.mem_peerWait hst; simp [Ev.inClass, Op.readOp, Op.obj, Op.query, Op.blocks, Cond.obj]
  case multimem op =>
    obtain ⟨-, ⟨as, rfl, does⟩, -⟩ := multimem_read h
    refine .inl fun st hst x hx => ?_
    obtain rfl := List.mem_singleton.1 hst
    obtain ⟨⟨fp, b⟩, hb, rfl⟩ := List.mem_map.1 hx
    rcases op with _ | _ | ⟨_ | _⟩
    · obtain ⟨_, rfl⟩ := does _ hb; simp [Ev.inClass, Op.readOp]
    · obtain ⟨_, _, rfl⟩ := does _ hb; simp [Ev.inClass, Op.readOp]
    · obtain ⟨_, rfl⟩ := does _ hb; simp [Ev.inClass, Op.scope?]
    · obtain ⟨_, rfl⟩ := does _ hb; exact fun w => by simpa [Instr.weakReads] using hw w
  case cpAsync =>
    simp [Instr.step, Option.bind_eq_some_iff] at h
    cases_type* And Exists
    (try split_ifs at *) <;> (try simp [Option.bind_eq_some_iff] at *) <;> (try cases_type* And Exists) <;>
      (try subst_vars) <;> left <;> simp [Ev.inClass, Op.readOp, Op.obj, Op.query, Op.blocks, Cond.obj, Upd.obj]
  case cpBulk mb _ _ =>
    obtain ⟨rest, ho, hf⟩ := (cpBulk_own h).1
    left
    rw [ho]
    intro st hst
    rcases List.mem_cons.1 hst with rfl | hst
    · simp [Ev.inClass]
    · simp [hf st hst, Ev.inClass]
  case brx =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, rfl, -⟩ := h
    left; split <;> simp [Ev.inClass, StepOut.fail]
  case cpArrive inc _ =>
    cases inc <;> simp [Instr.step, Option.bind_eq_some_iff] at h <;> (try cases_type* And Exists) <;>
      (try subst_vars) <;> left <;> simp [Ev.inClass, Op.readOp, Op.obj, Op.query, Op.blocks, Cond.obj, Upd.obj]
  case clcQuery _ _ _ fld =>
    cases fld <;> simp [Instr.step, Option.bind_eq_some_iff] at h <;>
      (try simp at *) <;> (try cases_type* And Exists) <;> (try subst_vars) <;> left <;> simp [Ev.inClass, Op.readOp, Op.obj, Op.query, Op.blocks, Cond.obj, Upd.obj]
  all_goals
    simp [Instr.step, loadStep, meetStep, meetEv, tcIssue, Instr.mask, full, Option.bind_eq_some_iff] at h
    (try cases_type* And Exists); (try split_ifs at *) <;> (try simp only [Prod.mk.injEq] at *) <;>
      (try cases_type* And Exists) <;> (try subst_vars)
  all_goals (try split) <;> (try split) <;> left <;>
    simp [Ev.inClass, StepOut.fail, syncEvs, meetEv, Op.readOp, Op.obj, Op.query, Op.blocks, Cond.obj, Upd.obj, Op.scope?]
  all_goals try simp [Instr.weakReads] at hw
  all_goals try simp at hi
  all_goals intros; subst_vars
  all_goals try simp
  all_goals try cases_type* Strength <;> simp_all
  all_goals exact hw rfl

private theorem Valid.coherent {env : Env R L} {s : TState R} {r : StepOut L} {s' : TState R}
    (h : Valid env s r s') (hn : nc → ∀ g k ds a, (g, Instr.ldNc k ds a) ∉ env.code)
    (hw : weak → ∀ p ∈ env.code, p.2.weakReads queries) : r.Classified nc weak queries := by
  unfold Valid at h
  split at h
  · rename_i g i hget
    obtain ⟨_, _, h⟩ := h
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    split at h
    · exact coherent_of_step (fun hnc k ds a he => hn hnc g k ds a (he ▸ List.mem_of_getElem? hget))
        (fun w => hw w _ (List.mem_of_getElem? hget)) h
    · cases h
      left; simp [Ev.inClass, Op.readOp, Op.obj, Op.query, Op.blocks, Cond.obj, Upd.obj]
  · exact h.elim

private theorem Run.coherent {env : Env R L} (hn : nc → ∀ g k ds a, (g, Instr.ldNc k ds a) ∉ env.code)
    (hw : weak → ∀ p ∈ env.code, p.2.weakReads queries) :
    ∀ {s : TState R} {rs : List (StepOut L)} {s' : TState R}, Run env s rs s' → ∀ r ∈ rs, r.Classified nc weak queries
  | _, [], _, _, _, hr => by cases hr
  | _, _ :: _, _, ⟨_, hv, h⟩, r, hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hv.coherent hn hw
    · exact Run.coherent hn hw h r hr

theorem Prog.Executes.coherent {Th Cta Clu : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
    [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L] {P : Prog Th Cta Clu L R}
    {runs : Th → List (StepOut L)} {E : Type} {G : Exec (ids Th Cta Clu L) E} (he : P.Executes runs G)
    (hr : P.Runs runs) (hn : ∀ t g k ds a, (g, Instr.ldNc k ds a) ∉ (P.env t).code) (e : E) : G.proxy e ≠ .texture := by
  intro tex
  obtain ⟨t, q, k, fp, v, h⟩ := Exec.texture tex
  obtain ⟨name, _, _, ev, _⟩ := he
  obtain ⟨i, j, -, -, hx⟩ := Prog.own_name ev h
  simp only [ownAt, Option.bind_eq_some_iff] at hx
  obtain ⟨r, hri, st, hk, hj⟩ := hx
  obtain ⟨s, hs⟩ := hr.1 t
  rcases hs.coherent (nc := true) (weak := false) (queries := false) (fun _ => hn t) (by simp) r (List.mem_of_getElem? hri)
    with h | ⟨e, _⟩
  · have f : true = false := h st (List.mem_of_getElem? hk) _ (List.mem_of_getElem? hj)
    contradiction
  · contradiction

private theorem weak_of_class {a : Access L Empty .thread} (h : (Ev.acc a).inClass false true queries)
    (hr : a.op.readOp) (ho : a.op.obj = false ∨ queries ∧ a.op.query ∧ a.op.blocks = false) : a.op.scope? = none := by
  rcases a with ⟨fp, op⟩
  cases op <;> first | exact h rfl hr ho | contradiction

/-- A numerical answer of a weak-only body has no strong scope. The internal probes in
an allocator or wait record have a blocking object access after them. -/
theorem Prog.Executes.weak_read {Th Cta Clu : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
    [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L] {P : Prog Th Cta Clu L R}
    {runs : Th → List (StepOut L)} {E : Type} {G : Exec (ids Th Cta Clu L) E} (he : P.Executes runs G)
    (hr : P.Runs runs) (hn : ∀ t, ∀ p ∈ (P.env t).code, p.2.weakReads queries)
    {t : Th} {i k : Nat} {a : Access L Empty .thread} {r : E}
    (ev : G.ev r = .own t (t, i) k (.acc a)) (read : a.op.readOp) (no : a.op.obj = false ∨ queries ∧ a.op.query ∧ a.op.blocks = false)
    (ready : ∀ b k' x, G.ev b = .own t (t, i) k' x → k ≤ k' → G.blocks b → b = r) :
    G.strong r = false := by
  obtain ⟨name, _, _, lookup, _⟩ := id he
  obtain ⟨n, j, eq, _, hx⟩ := Prog.own_name lookup ev
  cases eq
  simp only [ownAt, Option.bind_eq_some_iff] at hx
  obtain ⟨q, hi, st, hk, hj⟩ := hx
  obtain ⟨s, hs⟩ := hr.1 t
  rcases hs.coherent (nc := false) (weak := true) (by simp) (fun _ => hn t) q (List.mem_of_getElem? hi)
    with h | ⟨_, pre, last, hq, block, obj⟩
  · have scope := weak_of_class (h _ (List.mem_of_getElem? hk) _ (List.mem_of_getElem? hj)) read no
    simp [Exec.strong, Exec.scope?, Exec.acc?, ev, scope]
  · have hl := (List.getElem?_eq_some_iff.1 hk).1
    rw [hq] at hl
    have hwait : ownAt runs t i pre.length 0 = some (.acc last) := by simp [ownAt, hi, hq]
    obtain ⟨b, eb⟩ := he.own_event hwait
    have same := ready b _ _ eb (by simpa using hl) (by simpa [Exec.blocks, Exec.acc?, eb] using block)
    rw [same, ev] at eb
    cases eb
    simp [obj,block] at no

end Lachesis
