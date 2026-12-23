import Proofs.Snapshot.Sampling.Lockstep.Machine

/-! # What one line of a plain kernel leaves in its thread's record -/
namespace Lachesis.Lockstep
open Front Project

/-- A byte a thread of CTA `c` reaches: of global memory or a parameter, or of its CTA's shared memory. -/
def Near (c : Nat) (l : Loc) : Prop := l.ByteAt none ∨ ∃ nm b, l = .byte nm (some (c, none)) b

/-- A weak load or store, or an atomic at grid scope, of bytes within reach. -/
inductive Datum (V : Vars) (c : Nat) : Ev Loc → Prop
  | read {fp v} : (∀ l ∈ fp, Near c l) → Datum V c (.acc ⟨fp, .read .weak .ret v⟩)
  | write {fp n} : (∀ l ∈ fp, Near c l) → (∀ l ∈ fp, V.spaceOf l ≠ .param) → n < 2 ^ (8 * fp.length) → Datum V c (.acc ⟨fp, .write .weak n⟩)
  | atom {fp o xs k u} : (∀ l ∈ fp, Near c l) → (∀ l ∈ fp, V.spaceOf l ≠ .param) → fp.length = k →
      Datum V c (.acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom o xs k) (some .ret) u⟩)

/-- The record of a collective that is no barrier. -/
def meetRec (env : Env Reg Loc) (m pc x : Nat) (ins : Offers) (u w : Val) : StepOut Loc :=
  ⟨[[.meet (env.meet m) ⟨pc, x⟩ ins, .acc ⟨[env.meet m], .rmw .weak .rendezvousArrive none u⟩],
    [.acc ⟨[env.meet m], .read .weak (.wait (.reached env.peers)) w⟩]], []⟩

/-- The records a thread of CTA `c` with `m` meetings behind it can leave at line `pc`. -/
inductive Shape (V : Vars) (env : Env Reg Loc) (c m pc : Nat) : StepOut Loc → Prop
  | quiet : Shape V env c m pc ⟨[], []⟩
  | exit : Shape V env c m pc ⟨[[.exit]], []⟩
  | data {es} : (∀ e ∈ es, Datum V c e) → Shape V env c m pc ⟨[es], []⟩
  | meet (x ins u w) : Shape V env c m pc (meetRec env m pc x ins u w)
  | bar (ins u0 w0 u w) : (∃ g, env.code[pc]? = some (g, .bar (.imm 0) (.imm 0) .sync)) → Shape V env c m pc (barRec env m pc ins u0 w0 u w)
  | bad (x ins) : Shape V env c m pc ⟨[[.meet (env.meet m) ⟨pc, x⟩ ins]], []⟩

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {s z : TState Reg} {r : StepOut Loc}

theorem mem_mapM {A B : Type} {f : A → Option B} {xs : List A} {ys : List B} (h : xs.mapM f = some ys) {y : B}
    (hy : y ∈ ys) : ∃ x ∈ xs, f x = some y := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hy
  have hl := (mapM_getElem? h).1
  have lt : j < xs.length := hl ▸ (List.getElem?_eq_some_iff.mp hj).1
  have := (mapM_getElem? h).2 j
  rw [List.getElem?_eq_getElem lt, hj] at this
  exact ⟨xs[j], List.getElem_mem _, this⟩

theorem mapM_mem {A B : Type} {f : A → Option B} {xs : List A} {ys : List B} (h : xs.mapM f = some ys) {x : A}
    (hx : x ∈ xs) : ∃ y ∈ ys, f x = some y := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
  have lt : j < ys.length := (mapM_getElem? h).1 ▸ (List.getElem?_eq_some_iff.mp hj).1
  exact ⟨ys[j], List.getElem_mem _, by simpa [hj, List.getElem?_eq_getElem lt] using (mapM_getElem? h).2 j⟩

/-- A byte of the CTA's shared memory lies there, one of another window in no CTA; and none outside the parameters is one. -/
theorem near_locate {w : Win} {al n : Nat} {l : Loc} (ok : winOk w = true) (h : (ℓ.env d c t).locate w al n = some l) :
    (if w = .sp .shared then ∃ nm b, l = .byte nm (some (c, none)) b else l.ByteAt none) ∧
      ((d.V.vars.map (·.name)).Nodup → w ≠ .sp .param → d.V.spaceOf l ≠ .param) := by
  change ℓ.locate d c t w al n = some l at h
  have var {sp al n l} (hsp : sp ≠ .local) (h : (d.vars ℓ.dyn).locate c t sp al n = some l) :
      (if sp = .shared then ∃ nm b, l = .byte nm (some (c, none)) b else l.ByteAt none) ∧
      ((d.V.vars.map (·.name)).Nodup → sp ≠ .param → d.V.spaceOf l ≠ .param) := by
    unfold Vars.locate at h
    obtain ⟨v, hv, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h
    cases h
    obtain ⟨mem, space⟩ := List.mem_filter.mp hv
    have space : v.space = sp := by simpa using space
    obtain ⟨v0, mem0, rfl⟩ := List.mem_map.mp mem
    have name : (if v0.space = .shared ∧ d.ext = some v0.name then { v0 with size := ℓ.dyn } else v0).name = v0.name := by
      split <;> rfl
    have space0 : (if v0.space = .shared ∧ d.ext = some v0.name then { v0 with size := ℓ.dyn } else v0).space = v0.space := by
      split <;> rfl
    rw [space, name]
    rw [space0] at space
    constructor
    · cases sp <;> first | exact absurd rfl hsp | exact ⟨_, _, rfl⟩ | rfl
    · intro nodup np
      cases sp <;> simp only [Vars.spaceOf] <;> try simp
      all_goals first | exact absurd rfl hsp | exact absurd rfl np | skip
      all_goals
        intro x hx hn hs
        have := List.inj_on_of_nodup_map nodup hx mem0 hn
        subst this
        rw [space] at hs; cases hs
  unfold winOk at ok
  split at ok <;> simp only [KLaunch.locate, Vars.locateIn, reduceCtorEq] at h ok
  · split_ifs at h
    simpa using var (sp := .shared) (by decide) h
  · split at h
    · cases h; simpa using var (sp := .global) (by decide) ‹_›
    obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h
    simp [Loc.ByteAt, Vars.spaceOf]
  · simpa using var (sp := .param) (by decide) h

theorem near_elems {w : Win} {k m n : Nat} {ls : List (List Loc)} (ok : winOk w = true)
    (h : (ℓ.env d c t).elems w k m n = some ls) : ∀ fp ∈ ls, (∀ l ∈ fp, Near c l) ∧ fp.length = k ∧
      ((d.V.vars.map (·.name)).Nodup → w ≠ .sp .param → ∀ l ∈ fp, d.V.spaceOf l ≠ .param) := by
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨-, -, h⟩ := h
  intro fp hf
  obtain ⟨j, -, h⟩ := mem_mapM h hf
  refine ⟨fun l hl => ?_, by simpa using (mapM_getElem? h).1, fun nd np l hl => ?_⟩ <;> obtain ⟨j, -, h⟩ := mem_mapM h hl
  · have := (near_locate ok h).1
    split at this <;> [exact .inr this; exact .inl this]
  · exact (near_locate ok h).2 nd np

theorem met {env : Env Reg Loc} {i : Instr Reg} {x : Nat} {o ok : Bool} {mt : Meet} {rest : List (List (Ev Loc))}
    {s' : Option (TState Reg)} (h : meetStep env s i x o mt rest s' ok = some (r, z)) :
    r = ⟨syncEvs env s x o mt ++ rest, []⟩ ∨ r = ⟨[[meetEv env s x mt.1]], []⟩ := by
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, -, h⟩ := h
  split at h <;> cases h <;> simp

theorem acc_empty {fp : List Loc} {k : Kind} : ¬Acc ⟨[], []⟩ fp k := by cases k <;> simp [Acc]

/-- What a line leaves: its instruction's step where the guard holds, nothing where it does not. -/
theorem ran {env : Env Reg Loc} {g : Guard Reg} {i : Instr Reg} (site : env.code[s.pc]? = some (g, i)) (v : Valid env s r z) :
    (g.eval env s = some true ∧ ∃ ch, Instr.step env s i ch = some (r, z)) ∨
      (g.eval env s = some false ∧ r = ⟨[], []⟩ ∧ z = s.adv) :=
  post_of_step (by unfold Valid at v; rwa [site] at v)

/-- A thread with a step stands at a line. -/
theorem stands {env : Env Reg Loc} (v : Valid env s r z) : ∃ g i, env.code[s.pc]? = some (g, i) :=
  let ⟨_, g, i, site, _⟩ := Warp.stepFacts v; ⟨g, i, site⟩

theorem Plain.at_ (plain : Plain d) {pc : Nat} {g : Guard Reg} {i : Instr Reg} (site : d.body[pc]? = some (g, i)) : lineOk i = true :=
  List.all_eq_true.mp plain.lines (g, i) (List.mem_of_getElem? site)

/-- **A valid step of a plain line leaves one of the shapes.** -/
theorem shape (plain : Plain d) (h : Valid (ℓ.env d c t) s r z) : Shape d.V (ℓ.env d c t) c s.meets s.pc r := by
  obtain ⟨g, i, site⟩ := stands h
  have ok := plain.at_ site
  rcases ran site h with ⟨-, ch, h⟩ | ⟨-, rfl, -⟩
  swap
  · exact .quiet
  cases i <;> simp only [lineOk, Bool.false_eq_true] at ok
  case alu => simp [Instr.step, Option.bind_eq_some_iff] at h; obtain ⟨_, _, _, h, -⟩ := h; rw [← h]; exact .quiet
  case unpack => simp [Instr.step, Option.bind_eq_some_iff] at h; obtain ⟨_, _, h, -⟩ := h; rw [← h]; exact .quiet
  case approx => simp [Instr.step, Option.bind_eq_some_iff] at h; obtain ⟨_, _, _, _, _, h, -⟩ := h; rw [← h]; exact .quiet
  case bra => simp [Instr.step] at h; rw [← h.1]; exact .quiet
  case exit => simp [Instr.step] at h; rw [← h.1]; exact .exit
  case ld sem w k ds a =>
    split at ok <;> simp_all only [Instr.ld.injEq, reduceCtorEq, Bool.false_eq_true]
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ‹_ ∧ _›
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, -, ls, hl, _, -, rfl, -⟩ := h
    refine .data fun e he => ?_
    obtain ⟨⟨fp, v, n⟩, m, rfl⟩ := List.mem_map.mp he
    exact .read (near_elems (d := d) ok hl fp (List.of_mem_zip m).1).1
  case st sem w k a xs =>
    split at ok <;> simp_all only [Instr.st.injEq, reduceCtorEq, Bool.false_eq_true]
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ‹_ ∧ _›
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, -, ls, hl, _, -, rfl, -⟩ := h
    refine .data fun e he => ?_
    obtain ⟨⟨fp, n⟩, m, rfl⟩ := List.mem_map.mp he
    simp only [Bool.and_eq_true, bne_iff_ne] at ok
    obtain ⟨near, len, np⟩ := near_elems ok.1 hl fp (List.of_mem_zip m).1
    exact .write near (np plain.names ok.2) (by rw [len]; exact Nat.mod_lt _ (by positivity))
  case atom sem w k o dst a srcs =>
    split at ok <;> simp_all only [Instr.atom.injEq, reduceCtorEq, Bool.false_eq_true]
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ‹_ ∧ _›
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, -, ls, hl, _, -, _, -, rfl, -⟩ := h
    refine .data fun e he => ?_
    cases List.mem_singleton.mp he
    simp only [Bool.and_eq_true, bne_iff_ne] at ok
    obtain ⟨near, len, np⟩ := near_elems ok.1 (by rw [Env.elems_one, hl]; rfl) ls (List.mem_singleton_self _)
    exact .atom near (np plain.names ok.2) len
  case bar b n f =>
    split at ok <;> simp_all only [Instr.bar.injEq, reduceCtorEq, Bool.false_eq_true]
    obtain ⟨rfl, rfl, rfl⟩ := ‹_ ∧ _›
    have hid : s.barId (ℓ.env d c t) (.imm 0) = some 0 := by simp [TState.barId, TState.val]
    have hcnt : (ℓ.env d c t).barCount 0 true = some (ℓ.env d c t).ctaSize := by simp [Env.barCount]
    simp only [Instr.step, hid, TState.val, Nat.zero_mod, BarForm.sync_waits, hcnt, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def] at h
    rcases met h with rfl | rfl
    · exact .bar _ _ _ _ _ ⟨g, site⟩
    · exact .bad _ _
  case shfl md dst p a b c m =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, _, -, h⟩ := h
    rcases met h with rfl | rfl
    · exact .meet _ _ _ _
    · exact .bad _ _
  case redux o e dst a m =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    rcases met h with rfl | rfl
    · exact .meet _ _ _ _
    · exact .bad _ _

/-- An instruction accesses the bytes `fp` so, its operands' numbers given by `v`. -/
def touches (env : Env Reg Loc) (v : Src Reg → Nat) : Instr Reg → List Loc → Kind → Prop
  | .ld _ w k xs a, fp, kd => kd = .read ∧ ∃ fps, env.elems w k xs.length (v a) = some fps ∧ fp ∈ fps
  | .st _ w k a xs, fp, kd => ∃ fps, env.elems w k xs.length (v a) = some fps ∧
      ∃ (i : Nat) (x : Src Reg), fps[i]? = some fp ∧ xs[i]? = some x ∧ kd = .write (v x % 2 ^ (8 * k))
  | .atom _ w k o _ a xs, fp, kd => env.bytes w k k (v a) = some fp ∧
      ∃ x, Update.of o (xs.map (v · % 2 ^ (8 * k))) = some x ∧ kd = .atom x k
  | _, _, _ => False

/-- What gives each operand's number gives all. -/
theorem vals_of {env : Env Reg Loc} {v : Src Reg → Nat} {xs : List (Src Reg)} (num : ∀ a ∈ xs, ∀ n, s.val env a = some n → v a = n)
    {ns : List Nat} (h : xs.mapM (s.val env) = some ns) : xs.map v = ns := by
  induction xs generalizing ns with
  | nil => simpa using h.symm
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, as, has, rfl⟩ := h
    rw [List.map_cons, num x (List.mem_cons_self ..) a ha, ih (fun y hy => num y (List.mem_cons_of_mem _ hy)) has]

/-- **The accesses of an executed line** are those its operands name, whatever gives their numbers. -/
theorem acc_val {env : Env Reg Loc} {v : Src Reg → Nat} (num : ∀ a n, s.val env a = some n → v a = n) {i : Instr Reg}
    (ok : lineOk i = true) (h : ∃ ch, Instr.step env s i ch = some (r, z)) (fp : List Loc) (k : Kind) : Acc r fp k ↔ touches env v i fp k := by
  obtain ⟨ch, h⟩ := h
  cases i <;> simp only [lineOk, Bool.false_eq_true] at ok
  case alu =>
    simp [Instr.step, Option.bind_eq_some_iff] at h; obtain ⟨_, _, _, h, -⟩ := h; rw [← h]; cases k <;> simp [Acc, touches]
  case unpack =>
    simp [Instr.step, Option.bind_eq_some_iff] at h; obtain ⟨_, _, h, -⟩ := h; rw [← h]; cases k <;> simp [Acc, touches]
  case approx =>
    simp [Instr.step, Option.bind_eq_some_iff] at h; obtain ⟨_, _, _, _, _, h, -⟩ := h; rw [← h]; cases k <;> simp [Acc, touches]
  case bra => simp [Instr.step] at h; rw [← h.1]; cases k <;> simp [Acc, touches]
  case exit => simp [Instr.step] at h; rw [← h.1]; cases k <;> simp [Acc, touches]
  case ld sem w j xs a =>
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨n, hn, fps, hf, _, hg, rfl, -⟩ := h
    have len := ((Option.guard_eq_some' _).mp hg).1
    have size := Warp.elems_length hf
    have mem : fp ∈ fps ↔ ∃ v n, (fp, v, n) ∈ fps.zip ch := by
      refine ⟨fun m => ?_, fun ⟨_, _, m⟩ => (List.of_mem_zip m).1⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp m
      have lt := (List.getElem?_eq_some_iff.mp hi).1
      exact ⟨_, _, List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨hi, List.getElem?_eq_getElem (by omega)⟩⟩⟩
    cases k <;> simp [Acc, touches, num _ _ hn, hf, mem]
  case st sem w j a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨n, hn, fps, hf, ns, hx, rfl, -⟩ := h
    have vals := vals_of (fun a _ => num a) hx
    subst vals
    have mem : (∃ n, (fp, n) ∈ fps.zip (xs.map v) ∧ k = .write (n % 2 ^ (8 * j))) ↔
        ∃ (i : Nat) (x : Src Reg), fps[i]? = some fp ∧ xs[i]? = some x ∧ k = .write (v x % 2 ^ (8 * j)) := by
      constructor
      · rintro ⟨_, m, rfl⟩
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp m
        obtain ⟨hl, hx⟩ := List.getElem?_zip_eq_some.mp hi
        rw [List.getElem?_map] at hx
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
        exact ⟨i, y, hl, hy, rfl⟩
      rintro ⟨i, x, hl, hx, rfl⟩
      exact ⟨_, List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨hl, by rw [List.getElem?_map, hx]; rfl⟩⟩, rfl⟩
    simp only [touches, num _ _ hn, hf, Option.some.injEq, exists_eq_left', ← mem]
    cases k <;> simp [Acc, eq_comm]
  case atom sem w j o x a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨n, hn, l, hl, ns, hx, _, hg, rfl, -⟩ := h
    have vals := vals_of (fun a _ => num a) hx
    subst vals
    have hy := ((Option.guard_eq_some' _).mp hg).1
    simp only [List.length_map] at hy
    simp only [List.map_map]
    simp only [touches, num _ _ hn, hl, Option.some.injEq]
    have : Update.of o (xs.map (v · % 2 ^ (8 * j))) = some (o, xs.map (v · % 2 ^ (8 * j))) := by simp [Update.of, hy]
    cases k <;> simp only [Acc, List.mem_singleton, exists_eq_left, this, Option.some.injEq, exists_eq_left', reduceCtorEq,
      and_false, Ev.acc.injEq, Access.mk.injEq, Op.rmw.injEq, Upd.atom.injEq, Kind.atom.injEq, exists_false]
    all_goals aesop
  case bar b n f =>
    split at ok <;> simp_all only [Instr.bar.injEq, reduceCtorEq, Bool.false_eq_true]
    obtain ⟨rfl, rfl, rfl⟩ := ‹_ ∧ _›
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, _, -, _, hs, h⟩ := h
    cases hs
    rcases met h with rfl | rfl <;> cases k <;> simp [Acc, touches, syncEvs, meetEv, barEvs, BarForm.sync_waits]
  case shfl md dst p a b c m =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, _, -, h⟩ := h
    rcases met h with rfl | rfl <;> cases k <;> simp [Acc, touches, syncEvs, meetEv]
  case redux o e dst a m =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    rcases met h with rfl | rfl <;> cases k <;> simp [Acc, touches, syncEvs, meetEv]

end Lachesis.Lockstep
