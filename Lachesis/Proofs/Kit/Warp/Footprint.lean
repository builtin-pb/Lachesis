import Proofs.Kit.Warp.Lanes
import Proofs.Kit.Kit

/-! Every step's accesses are placed locations (window, barrier, allocator, warpgroup, paired CTA)
or rendezvous events. This shared classification serves both parameter immutability
and the warp rendezvous counter. -/

namespace Lachesis.Warp

open Lachesis Lachesis.Front

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ## Where a step's accesses lie -/

section Fp

variable {L : Type} [DecidableEq L] {env : Env Reg L} {s s' : TState Reg} {i : Instr Reg} {r : StepOut L}

theorem mem_flatMapM {α β : Type} {f : α → Option (List β)} : ∀ {xs : List α} {ys : List β},
    xs.flatMapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, ∃ zs, f x = some zs ∧ y ∈ zs
  | [], ys, h, y, hy => by simp at h; subst h; simp at hy
  | a :: xs, ys, h, y, hy => by
    simp only [List.flatMapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_append.1 hy with hy | hy
    · exact ⟨a, by simp, b, hb, hy⟩
    · obtain ⟨x, hx, zs, hz, hyz⟩ := mem_flatMapM hbs y hy
      exact ⟨x, by simp [hx], zs, hz, hyz⟩

/-- **A location an access of a step of `i` may hold**, `wr` where it writes: a location a window names (`Env.locate`: a
variable's byte, a Tensor Memory cell, an allocation's byte), through `.param` only to read or where `i`'s own window is
`.param` (`writesParam`); or one of the step's own words besides its meeting word: its CTA's barriers (`Env.bar`), its
cluster barrier's rounds (`Env.round`), its CTA's allocator (`Env.alloc`), its warpgroup's word (`Env.wg`),
or its pair's allocator handoff and peer locations. -/
def Placed (env : Env Reg L) (i : Instr Reg) (wr : Bool) (l : L) : Prop :=
  (∃ w al n, env.locate w al n = some l ∧ (wr = true → w = .sp .param → writesParam i = true)) ∨
    (∃ b, l = env.bar b) ∨ (∃ m, l = env.round m) ∨ env.alloc = some l ∨ env.wg = some l ∨
    ∃ p, env.pair = some p ∧ (p.hand = l ∨ ∃ a, p.peer a = some l)

/-- **An event of a step beside its rendezvous** (`syncEvs`, where the step has one, `sync`): an access to placed
locations, or, after the rendezvous (`late`), an arrival or a rendezvous wait at the step's meeting word (a
`tcgen05.alloc`'s leading lane's second arrival, its lanes' wait for it); a meeting only in a step with no rendezvous (a
failed meeting's record). -/
def Beside (env : Env Reg L) (s : TState Reg) (i : Instr Reg) (sync late : Bool) : Ev L → Prop
  | .acc b => (∀ l ∈ b.fp, Placed env i b.op.writes l) ∨
      (late = true ∧ sync = true ∧ b.fp = [env.meet s.meets] ∧
        ((∃ sm u, b.op = .rmw sm .rendezvousArrive none u) ∨ ∃ sm n v, b.op = .read sm (.wait (.reached n)) v))
  | .meet .. => sync = false
  | _ => True

/-- **Where a step's events lie** (`step_fp`): its units' accesses hold placed locations, and its own stages are its
rendezvous' (`syncEvs`, or none) between stages before and after it whose events lie beside it. -/
def Fp (env : Env Reg L) (s : TState Reg) (i : Instr Reg) (r : StepOut L) : Prop :=
  (∀ us ∈ r.unit, ∀ b ∈ us, ∀ l ∈ b.fp, Placed env i b.op.writes l) ∧
    ∃ pre sync post, r.own = pre ++ sync ++ post ∧ (sync = [] ∨ ∃ x ord mt, sync = syncEvs env s x ord mt) ∧
      (∀ st ∈ pre, ∀ e ∈ st, Beside env s i (!sync.isEmpty) false e) ∧
      ∀ st ∈ post, ∀ e ∈ st, Beside env s i (!sync.isEmpty) true e

theorem Placed.loc {w : Win} {al n : Nat} {l : L} (h : env.locate w al n = some l) {wr : Bool}
    (hw : wr = true → w = .sp .param → writesParam i = true) : Placed env i wr l := .inl ⟨w, al, n, h, hw⟩

theorem placed_bytes {w : Win} {al k n : Nat} {ls : List L} (h : env.bytes w al k n = some ls) {wr : Bool}
    (hw : wr = true → w = .sp .param → writesParam i = true) : ∀ l ∈ ls, Placed env i wr l := by
  intro l hl
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  obtain ⟨_, -, h⟩ := mapM_mem h l hl
  exact .loc h hw

theorem placed_elems {w : Win} {k m n : Nat} {ls : List (List L)} (h : env.elems w k m n = some ls) {wr : Bool}
    (hw : wr = true → w = .sp .param → writesParam i = true) : ∀ fp ∈ ls, ∀ l ∈ fp, Placed env i wr l := by
  intro fp hfp l hl
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  obtain ⟨_, -, h⟩ := mapM_mem h fp hfp
  obtain ⟨_, -, h⟩ := mapM_mem h l hl
  exact .loc h hw

theorem placed_tcCells {sh : TcShape} {pk : Bool} {n a h : Nat} {ls : List L} (hc : env.tcCells sh pk n a h = some ls)
    {wr : Bool} :
    ∀ l ∈ ls, Placed env i wr l := by
  intro l hl
  unfold Env.tcCells at hc
  obtain ⟨_, -, hj⟩ := mapM_mem hc l hl
  split at hj
  · exact .loc hj (by simp)
  · cases hj

theorem placed_span {a m c : Nat} {ls : List L} (hc : env.span a m c = some ls) {wr : Bool} :
    ∀ l ∈ ls, Placed env i wr l := by
  intro l hl
  unfold Env.span at hc
  obtain ⟨_, -, hj⟩ := mapM_mem hc l hl
  exact .loc hj (by simp)

theorem placed_matrixCells {k : Nat} {tr : Bool} {n : Nat} {ins : Offers} {ls : List (List L)}
    (hc : env.matrixCells k tr n ins = some ls) {wr : Bool} : ∀ fp ∈ ls, ∀ l ∈ fp, Placed env i wr l := by
  intro fp hfp l hl
  unfold Env.matrixCells at hc
  obtain ⟨_, -, zs, hz, hfz⟩ := mem_flatMapM hc fp hfp
  obtain ⟨_, -, hj⟩ := mapM_mem hz fp hfz
  split at hj
  split at hj
  · simp only [Option.bind_eq_some_iff] at hj
    obtain ⟨_, -, hb⟩ := hj
    exact placed_bytes hb (by simp) l hl
  · cases hj

theorem Placed.pair {p : Pair L} {wr : Bool} {l : L} (hp : env.pair = some p)
    (h : p.hand = l ∨ ∃ a, p.peer a = some l) : Placed env i wr l :=
  .inr (.inr (.inr (.inr (.inr ⟨p,hp,h⟩))))

/-- An address routed to the other CTA still names shared memory. The
tensor mapping is identity or the launch's peer map. -/
private theorem side {ss : List (Side L)} {c : Side L}
    (hs : env.sides = some ss) (hc : c ∈ ss) :
    (∀ a b w, c.sh a = some (w,b) → w ≠ .sp .param) ∧
    (∀ {i wr x y}, c.tm x = some y → Placed env i wr x → Placed env i wr y) := by
  cases hp : env.pair with
  | none =>
    simp [Env.sides,hp] at hs
    subst ss
    simp at hc
    subst c
    simp
  | some p =>
    simp only [Env.sides,hp,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hs
    obtain ⟨r,_,rfl⟩ := hs
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp hc
    constructor
    · intro a b w hit
      simp only [Option.map_eq_some_iff,Prod.mk.injEq] at hit
      obtain ⟨_,_,rfl,_⟩ := hit
      simp
    intro i wr x y eq hx
    dsimp only at eq
    split at eq
    · cases eq; exact hx
    exact .pair hp (.inr ⟨_,eq⟩)

theorem placed_mmaCells {x : Mma} {k h : Nat} {ds : List L} {ss : List (Side L)} {c : Side L}
    (hs : env.sides = some ss) (hc : c ∈ ss) (hm : env.mmaCells x c.tm k h = some ds) {wr : Bool} :
    ∀ l ∈ ds, Placed env i wr l := by
  intro l hl
  obtain ⟨_, -, hit⟩ := mapM_mem hm l hl
  obtain ⟨_, hloc, eq⟩ := Option.bind_eq_some_iff.mp hit
  exact (side hs hc).2 eq (.loc hloc (by simp))

theorem placed_mmaReads {x : Mma} {h : Nat} {rs : List (List L × AsyncOperand)}
    {ss : List (Side L)} (hs : env.sides = some ss)
    (hm : env.mmaReads x ss h = some rs) {wr : Bool} : ∀ p ∈ rs, ∀ l ∈ p.1, Placed env i wr l := by
  unfold Env.mmaReads at hm
  simp only [Option.bind_eq_bind] at hm
  obtain ⟨c, hc, hm⟩ := Option.bind_eq_some_iff.1 hm
  have own := side hs (List.mem_of_getElem? hc)
  have hsh : ∀ {c : Side L}, c ∈ ss → ∀ {d : Nat} {tr : Bool} {m : Nat} {fp : List L} {f : Nat → Nat → Nat → Nat} {ks : List Nat},
      ((Desc.of d).bind fun dc => ((List.range m).flatMap fun r => ks.flatMap fun k =>
        (List.range x.kind.bytes).map fun j => f (dc.address tr x.kind.bytes r k) j k).mapM
          fun a => (c.sh a).bind fun p => env.locate p.1 1 p.2) = some fp →
      ∀ l ∈ fp, Placed env i wr l := by
    intro c hc d tr m fp f ks h l hl
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := mapM_mem h l hl
    obtain ⟨⟨w,a⟩,hw,loc⟩ := Option.bind_eq_some_iff.mp h
    exact .loc loc (fun _ eq => ((side hs hc).1 _ _ _ hw eq).elim)
  have tm : ∀ {ts : List Nat} {fp : List L},
      ((ts.mapM (env.locate (.sp .tmem) 1)).bind fun a => a.mapM c.tm) = some fp → ∀ l ∈ fp, Placed env i wr l := by
    intro ts fp h l hl
    obtain ⟨cs, hcs, hm⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_,here,eq⟩ := mapM_mem hm l hl
    obtain ⟨_, -, hloc⟩ := mapM_mem hcs _ here
    exact own.2 eq (.loc hloc (by simp))
  intro p hp l hl
  split at hm
  all_goals
    obtain ⟨as, has, hm⟩ := Option.bind_eq_some_iff.1 hm
    obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.1 hm
    split at hm
  all_goals
    obtain ⟨cs, hcs, hm⟩ := Option.bind_eq_some_iff.1 hm
    obtain ⟨fs, hfs, hm⟩ : ∃ fs, (∀ q ∈ fs, ∀ l ∈ q.1, Placed env i wr l) ∧ some (as :: bs ++ cs ++ fs) = some rs := by
      split at hm
      · exact ⟨[], by simp, by simpa using hm⟩
      · obtain ⟨fa, hfa, hm⟩ := Option.bind_eq_some_iff.1 hm
        obtain ⟨fb, hfb, hm⟩ := Option.bind_eq_some_iff.1 hm
        refine ⟨_, ?_, by simpa only [Option.pure_def, Option.bind_some] using hm⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
        rintro q (rfl | rfl)
        exacts [tm hfa, tm hfb]
    simp only [Option.some.injEq] at hm
    subst hm
    rcases List.mem_append.1 hp with hp | hp
    swap
    · exact hfs p hp l hl
    rcases List.mem_cons.1 hp with rfl | hp
    · first
      | (simp only [Option.map_eq_some_iff] at has
         obtain ⟨sl, hsl, rfl⟩ := has
         obtain ⟨sp, hsp, hsl⟩ := Option.bind_eq_some_iff.1 hsl
         obtain ⟨_, hl', he⟩ := mapM_mem hsl l hl
         exact own.2 he (placed_span hsp _ hl'))
      | (simp only [Option.map_eq_some_iff] at has
         obtain ⟨fp, hfp, rfl⟩ := has
         exact hsh (f := fun a j k => env.window + a + j) (List.mem_of_getElem? hc) hfp l hl)
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨c, hc, hpc⟩ := mapM_mem hbs p hp
      simp only [Option.map_eq_some_iff] at hpc
      obtain ⟨fp, hfp, rfl⟩ := hpc
      exact hsh (f := fun a j k => env.window + a + j) hc hfp l hl
    · first
      | (simp only [Option.map_eq_some_iff] at hcs
         obtain ⟨ds, hds, rfl⟩ := hcs
         split at hp
         · simp at hp
         · simp only [List.mem_singleton] at hp; subst hp
           exact placed_mmaCells hs (List.mem_of_getElem? hc) hds l hl)
      | (simp only [Option.pure_def, Option.some.injEq] at hcs; subst hcs; simp at hp)

/-- An MMA reads no map: its operands are Tensor Memory, shared memory and its accumulator. -/
theorem mmaReads_not_map {x : Mma} {ss : List (Side L)} {h : Nat} {rs : List (List L × AsyncOperand)}
    (hm : env.mmaReads x ss h = some rs) : ∀ p ∈ rs, ∀ a ok, p.2 ≠ .map a ok := by
  unfold Env.mmaReads at hm
  simp only [Option.bind_eq_bind] at hm
  obtain ⟨c, -, hm⟩ := Option.bind_eq_some_iff.1 hm
  suffices ∀ p ∈ rs, p.2 = .tmem ∨ p.2 = .src ∨ p.2 = .acc by
    intro p hp a ok
    rcases this p hp with h | h | h <;> rw [h] <;> nofun
  intro p hp
  split at hm
  all_goals
    obtain ⟨as, has, hm⟩ := Option.bind_eq_some_iff.1 hm
    obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.1 hm
    split at hm
  all_goals
    obtain ⟨cs, hcs, hm⟩ := Option.bind_eq_some_iff.1 hm
    obtain ⟨fs, hfs, hm⟩ : ∃ fs, (∀ q ∈ fs, q.2 = .tmem) ∧ some (as :: bs ++ cs ++ fs) = some rs := by
      split at hm
      · exact ⟨[], by simp, by simpa using hm⟩
      · obtain ⟨fa, hfa, hm⟩ := Option.bind_eq_some_iff.1 hm
        obtain ⟨fb, hfb, hm⟩ := Option.bind_eq_some_iff.1 hm
        refine ⟨_, ?_, by simpa only [Option.pure_def, Option.bind_some] using hm⟩
        simp
    obtain rfl := Option.some.inj hm
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 has
    simp only [List.mem_cons, List.mem_append] at hp
    rcases hp with ((rfl | hp) | hp) | hp
    · simp
    · obtain ⟨_, -, h⟩ := mapM_mem hbs p hp
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
      simp
    · first
        | obtain rfl := Option.some.inj hcs; cases hp
        | obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hcs
          split at hp
          · cases hp
          · obtain rfl := List.mem_singleton.mp hp; simp
    · simp [hfs p hp]

theorem Placed.bar {wr : Bool} (b : BarId) : Placed env i wr (env.bar b) := .inr (.inl ⟨b, rfl⟩)

theorem Placed.round {wr : Bool} (m : Nat) : Placed env i wr (env.round m) := .inr (.inr (.inl ⟨m, rfl⟩))

theorem Placed.alloc {wr : Bool} {l : L} (h : env.alloc = some l) : Placed env i wr l := .inr (.inr (.inr (.inl h)))

theorem Placed.wg {wr : Bool} {l : L} (h : env.wg = some l) : Placed env i wr l := .inr (.inr (.inr (.inr (.inl h))))

/-- A multicast's destination windows are its own or `.cluster` (`Env.dests`). -/
theorem dests_win {w : Win} {c : Option Nat} : ∀ p ∈ env.dests w c, p.1 = w ∨ p.1 = .cluster := by
  intro p hp
  cases c with
  | none => simp only [Env.dests, List.mem_singleton] at hp; exact .inl (by rw [hp])
  | some m => simp only [Env.dests, List.mem_map] at hp; obtain ⟨_, -, rfl⟩ := hp; exact .inr rfl

/-- A step with no rendezvous whose units' and own accesses hold placed locations. -/
theorem Fp.plain (hu : ∀ us ∈ r.unit, ∀ b ∈ us, ∀ l ∈ b.fp, Placed env i b.op.writes l)
    (ho : ∀ st ∈ r.own, ∀ e ∈ st, Beside env s i false false e) : Fp env s i r :=
  ⟨hu, r.own, [], [], by simp, .inl rfl, by simpa using ho, by simp⟩

/-- **A rendezvous step**: `syncEvs`, then its own stages `rest`, beside it (or the failed meeting alone). -/
theorem meetStep_fp {x : Nat} {ord ok : Bool} {mt : Meet} {rest : List (List (Ev L))} {so : Option (TState Reg)}
    (hrest : ∀ st ∈ rest, ∀ e ∈ st, Beside env s i true true e)
    (h : meetStep env s i x ord mt rest so ok = some (r, s')) : Fp env s i r := by
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, -, h⟩ := h
  split at h <;> obtain ⟨rfl, -⟩ := Prod.mk.inj h
  · exact ⟨by simp, [], syncEvs env s x ord mt, rest, by simp, .inr ⟨x, ord, mt, rfl⟩, by simp,
      by simpa [syncEvs] using hrest⟩
  · exact ⟨by simp, [[meetEv env s x mt.1]], [], [], by simp, .inl rfl, by simp [Beside, meetEv], by simp⟩

/-- A `tcgen05` rendezvous (`tcStep`): its leading lane's stages and every lane's `after`, beside it. -/
theorem tcStep_fp {x : Nat} {mt : Meet} {rest : Unit → Option (List (List (Ev L)))} {after : List (List (Ev L))}
    (hrest : ∀ rs, rest () = some rs → ∀ st ∈ rs, ∀ e ∈ st, Beside env s i true true e)
    (hafter : ∀ st ∈ after, ∀ e ∈ st, Beside env s i true true e)
    (h : tcStep env s i x mt rest after = some (r, s')) : Fp env s i r := by
  unfold tcStep at h
  by_cases hl : env.leads = true
  · simp only [hl, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rs, hrs, h⟩ := h
    exact meetStep_fp (fun st hst => (List.mem_append.1 hst).elim (hrest rs hrs st) (hafter st)) h
  · simp only [hl, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, List.nil_append] at h
    exact meetStep_fp hafter h

/-- A `tcgen05.ld`'s or `st`'s step (`tcIssue`): its issue, then its rendezvous; its unit `u`'s accesses placed. -/
theorem tcIssue_fp {x : Nat} {mt : Meet} {c : AsyncOp} {u : List (Access L Nat .unit)} {s0 : TState Reg}
    (hu : ∀ b ∈ u, ∀ l ∈ b.fp, Placed env i b.op.writes l) (h : tcIssue env s i x mt c u s0 = some (r, s')) :
    Fp env s i r := by
  simp only [tcIssue, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨⟨r0, s1⟩, hm, h⟩ := h
  cases h
  obtain ⟨-, pre, sync, post, he, hs, hpre, hpost⟩ := meetStep_fp (by simp) hm
  refine ⟨by simpa using hu, [.issue c] :: pre, sync, post, by simp [he], hs, ?_, hpost⟩
  simp only [List.mem_cons, forall_eq_or_imp]
  exact ⟨by simp [Beside], hpre⟩

/-- A window lemma closes a `Placed` goal. -/
local macro "placed_fp" : tactic => `(tactic| first
  | exact placed_bytes ‹_› (by simp [Op.writes, writesParam])
  | (constructor <;> exact placed_bytes ‹_› (by simp [Op.writes, writesParam]))
  | exact ⟨placed_bytes ‹_› (by simp [Op.writes, writesParam]), fun _ _ _ _ hl =>
      placed_bytes ‹env.bytes (.sp .global) _ _ _ = some _› (by simp [Op.writes, writesParam]) _
        (List.mem_of_mem_drop (List.mem_of_mem_take hl))⟩
  | exact placed_elems ‹_› (by simp [Op.writes, writesParam]) _ (List.of_mem_zip ‹_›).1
  | exact placed_elems ‹_› (by simp [Op.writes, writesParam]) _ (List.of_mem_zip (List.of_mem_zip ‹_›).1).1
  | exact placed_elems ‹_› (by simp [Op.writes, writesParam]) _ (List.of_mem_zip ‹_›).1 _ ‹_›
  | exact placed_elems ‹_› (by simp [Op.writes, writesParam]) _ (List.of_mem_zip (List.fst_mem_of_mem_zipIdx ‹_›)).1 _ ‹_›
  | exact placed_tcCells ‹_› _ (List.of_mem_zip ‹_›).1
  | exact placed_matrixCells ‹_› _ (List.of_mem_zip ‹_›).1
  | exact placed_matrixCells ‹_› _ (List.of_mem_zip ‹_›).1 _ ‹_›
  | exact placed_span ‹_› _ ‹_›)

private theorem peer_wait (env : Env Reg L) (la : L) (blk : Bool) (c : Cond) (w : Val) :
    ∀ st ∈ env.peerWait la blk c w, ∀ e ∈ st, Beside env s i true true e := by
  intro st h e he
  unfold Env.peerWait at h
  split at h
  swap
  · contradiction
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
  obtain ⟨p,hp,eq⟩ := Option.bind_eq_some_iff.mp (Option.mem_toList.mp hl)
  cases List.mem_singleton.mp he
  exact .inl fun x h => by
    cases List.mem_singleton.mp h
    exact .pair hp (.inr ⟨_,eq⟩)

set_option maxHeartbeats 1000000 in
/-- **Where an instruction's events lie** for one CTA or a pair. Five arms have nested footprints or special
allocation events. The rest reduce to the four step constructors and the placement lemmas above. -/
theorem instr_fp {c : Choice i} (h : Instr.step env s i c = some (r, s')) : Fp env s i r := by
  cases i
  case trap => simp [Instr.step] at h
  case cpAsync dst src k n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨_, -, _, -, _, -, ld, hld, _, -, h⟩ := h
    have hd := placed_bytes (i := .cpAsync dst src k n) hld (wr := true) (by simp)
    split at h
    all_goals
      simp only [Option.bind_eq_some_iff,
        Option.some.injEq, Prod.mk.injEq, exists_eq_left'] at h
      first | obtain ⟨rfl, -⟩ := h | obtain ⟨ls, hls, rfl, -⟩ := h
      refine Fp.plain (fun us hus b hb l hl => ?_) (by simp [Beside])
      simp only [List.mem_singleton] at hus; subst hus
      rcases List.mem_append.1 hb with hb | hb
      · first
        | (simp at hb; done)
        | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
           rcases hb with rfl | rfl
           · exact placed_bytes hls (by simp) l hl
           · exact hd l (List.mem_of_mem_take hl))
      · split at hb
        · simp at hb; subst hb; exact hd l (List.mem_of_mem_drop hl)
        · simp at hb
  case cpFenceProxy dst src =>
    obtain ⟨mt, v, n⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨d', -, _, -, ⟨r0, s0⟩, hm, ls, hls, h⟩ := h
    obtain ⟨-, pre, sync, post, he, hs, hpre, hpost⟩ := meetStep_fp (by simp) hm
    have hrd := placed_bytes (i := .cpFenceProxy dst src) hls (wr := false) (by simp)
    split at h <;> simp only [Option.bind_eq_some_iff, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
    · obtain ⟨-, -, lw, hlw, rfl, -⟩ := h
      refine ⟨by simp, [.acc ⟨ls, .read .weak .ret v⟩] :: [.acc ⟨lw, .write .weak n⟩] ::
        [.fence (.tmapRelease (some d'))] :: pre, sync, post, by simp [he], hs, ?_, hpost⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa [Beside, Op.writes] using hrd,
        by simpa [Beside, Op.writes] using placed_bytes (i := .cpFenceProxy dst src) hlw (wr := true) (by simp),
        by simp [Beside], hpre⟩
    · obtain ⟨rfl, -⟩ := h
      refine ⟨by simp, [.acc ⟨ls, .read .weak .ret v⟩] :: pre, sync, post, by simp [he], hs, ?_, hpost⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa [Beside, Op.writes] using hrd, hpre⟩
  case cpBulk dw sw dst src sz mb cm g =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, mb', -, _, -, _, -, _, -, lm, hlm, _, -, _, -, ls, hls, _, -, _, -, us, hus, rfl, -⟩ := h
    refine Fp.plain (fun u hu b hb l hl => ?_) (by simp [Beside])
    obtain ⟨⟨⟨dw', ad⟩, v, w⟩, hx, he⟩ := mapM_mem hus u hu
    have hdw : ∀ {wr : Bool}, wr = true → dw' = .sp .param → writesParam (.cpBulk dw sw dst src sz mb cm g) = true :=
      fun _ h => by rcases dests_win _ (List.of_mem_zip hx).1 with h' | h' <;> simp_all [writesParam]
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨ld, hld, lf, hlf, sg, hsg, rfl⟩ := he
    have hloc : ∀ {qs : List (Option Nat × Nat)} {fp : List L} {wr : Bool},
        qs.mapM (fun p => (ad p.2).bind (env.locate dw' 1)) = some fp → ∀ l ∈ fp,
          Placed env (.cpBulk dw sw dst src sz mb cm g) wr l := by
      intro qs fp wr h l hl
      obtain ⟨_, -, hp⟩ := mapM_mem h l hl
      simp only [Option.bind_eq_some_iff] at hp
      obtain ⟨_, -, hp⟩ := hp
      exact .loc hp hdw
    rcases List.mem_append.1 hb with hb | hb
    · simp only [Option.mem_toList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hb
      obtain ⟨l', rfl, _, -, rfl⟩ := hb
      split_ifs at hlm <;> first
        | (simp only [Option.map_eq_map, Option.map_eq_some_iff, Option.some.injEq, exists_eq_right] at hlm
           exact placed_bytes hlm (by simp [Op.writes]) l hl)
        | simp at hlm
    obtain ⟨-, hb⟩ := List.mem_ite_nil_right.1 hb
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with ((rfl | rfl) | hb) | hb
    · obtain ⟨_, -, hp⟩ := mapM_mem hls l hl
      exact .loc hp (by simp [Op.writes])
    · exact hloc hld l hl
    · rcases mb' with _ | m
      · simp at hsg; subst hsg; simp at hb
      · simp only [Option.mapM_some, Option.map_eq_map, Option.map_eq_some_iff] at hsg
        obtain ⟨b', hb', rfl⟩ := hsg
        simp at hb; subst hb
        simp only [Option.bind_eq_some_iff] at hb'
        obtain ⟨a, -, hb'⟩ := hb'
        split at hb'
        all_goals
          simp only [Option.bind_eq_some_iff, Option.some.injEq,
            exists_eq_left'] at hb'
          first
          | (obtain ⟨_, -, _, -, _, -, lm, hlm, rfl⟩ := hb'; exact placed_bytes hlm hdw l hl)
          | (obtain ⟨lm, hlm, rfl⟩ := hb'; exact placed_bytes hlm hdw l hl)
    · split at hb
      · simp at hb
      · simp at hb; subst hb; exact hloc hlf l hl
  case redAsync _ _ _ _ _ mb =>
    obtain ⟨_, _⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨_, -, ls, hls, _, -, _, -, lm, hlm, h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    refine Fp.plain (fun u hu b hb l hl => ?_) (by simp [Beside])
    simp only [List.mem_singleton] at hu; subst hu
    rcases List.mem_cons.1 hb with rfl | hb
    · exact placed_bytes hls (fun _ hw => by split at hw <;> cases hw) l hl
    · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hb
      rcases mb with _ | m
      · simp at hlm; subst hlm; simp at hl'
      · simp only [Option.mapM_some, Option.map_eq_map, Option.map_eq_some_iff] at hlm
        obtain ⟨b', hb', rfl⟩ := hlm
        simp at hl'; subst hl'
        simp only [Option.bind_eq_some_iff] at hb'
        obtain ⟨_, -, _, -, hm⟩ := hb'
        exact placed_bytes hm (by simp) l hl
  case stAsync =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨_, -, _, -, _, -, ls, hls, _, -, lm, hlm, h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    refine Fp.plain (fun u hu b hb l hl => ?_) (by simp [Beside])
    simp only [List.mem_singleton] at hu; subst hu
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨⟨fp, _⟩, hz, rfl⟩ := List.mem_map.1 hb
      exact placed_elems hls (by simp) fp (List.of_mem_zip hz).1 l hl
    · simp only [List.mem_singleton] at hb; subst hb
      exact placed_bytes hlm (by simp) l hl
  case mma =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, -, ss, hss', _, -, _, -, us, hus, rfl, -⟩ := h
    refine Fp.plain (fun u hu b hb l hl => ?_) (by simp [Beside])
    obtain ⟨⟨_, _, _⟩, -, he⟩ := mapM_mem hus u hu
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨rs, hrs, c, hc, ds, hds, _, -, rfl⟩ := he
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨⟨⟨fp, _⟩, _⟩, hm, rfl⟩ := List.mem_map.1 hb
      exact placed_mmaReads hss' hrs _ (List.of_mem_zip hm).1 l hl
    · split at hb
      · simp at hb
      · simp at hb; subst hb; exact placed_mmaCells hss' (List.mem_of_getElem? hc) hds l hl
  case tcCp =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, _, -, ss, hss', _, -, us, hus, rfl, -⟩ := h
    refine Fp.plain (fun u hu b hb l hl => ?_) (by simp [Beside])
    obtain ⟨⟨⟨c, _⟩, _⟩, hx, he⟩ := mapM_mem hus u hu
    have hc := (List.of_mem_zip hx).1
    obtain ⟨c',member,hit⟩ := List.mem_flatMap.mp hc
    obtain ⟨_,_,pair⟩ := List.mem_map.mp hit
    obtain rfl := (Prod.mk.inj pair).1
    have own := side hss' member
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨ls, hls, sp, hsp, cs, hcs, rfl⟩ := he
    simp at hb; rcases hb with rfl | rfl
    · simp only [Option.map_eq_some_iff] at hls
      obtain ⟨lss, hlss, rfl⟩ := hls
      obtain ⟨row, hrow, hlr⟩ := List.mem_flatten.1 hl
      obtain ⟨⟨_, _⟩, -, hr⟩ := mapM_mem hlss row hrow
      simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨⟨w2, a2⟩, hw2, hr⟩ := hr
      exact placed_bytes hr (fun _ eq => (own.1 _ _ _ hw2 eq).elim) l hlr
    · obtain ⟨l', hl', he⟩ := mapM_mem hcs _ hl
      obtain ⟨_, -, hj⟩ := mapM_mem hsp _ hl'
      exact own.2 he (.loc hj (by simp))

  case alloc a n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, la, hla, _, -, ld, hld, ss, hss', h⟩ := h
    have hl := placed_bytes (i := .alloc a n) (wr := true) hld (by simp)
    refine tcStep_fp (fun rs hrs st hst e he => ?_)
      (fun st hst e he => by
        simp only [List.mem_singleton] at hst; subst hst
        simp only [List.mem_singleton] at he; subst he
        exact .inr ⟨rfl, rfl, rfl, .inr ⟨_, _, _, rfl⟩⟩) h
    have hand {f : Pair L → Op Empty .thread} (m : st ∈ env.pair.toList.map
        (fun p => [.acc ⟨[p.hand], f p⟩])) : Beside env s (.alloc a n) true true e := by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
      simp only [List.mem_singleton] at he; subst e
      exact .inl fun l hl => Placed.pair (Option.mem_toList.mp hp) (.inl (List.mem_singleton.mp hl).symm)
    have own {b : Nat} (m : st = [.acc ⟨ld, .write .weak b⟩]) : Beside env s (.alloc a n) true true e := by
      rw [m,List.mem_singleton] at he; subst e
      exact .inl hl
    have last {v : Val} (m : st = [.acc ⟨[env.meet s.meets], .rmw .weak .rendezvousArrive none v⟩]) :
        Beside env s (.alloc a n) true true e := by
      rw [m,List.mem_singleton] at he; subst e
      exact .inr ⟨rfl,rfl,rfl,.inl ⟨_,_,rfl⟩⟩
    split at hrs
    · cases hrs
      simp only [List.mem_append,List.mem_singleton] at hst
      rcases hst with ((m|m)|m)|m
      exacts [hand m,own m,hand m,last m]
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrs
    obtain ⟨_, -, ls, hls, cs, hcs, rfl⟩ := hrs
    simp only [List.mem_append,List.mem_singleton] at hst
    rcases hst with (((((m|m)|m)|m)|m)|m)|m
    · obtain ⟨⟨l', _⟩, hm, rfl⟩ := List.mem_map.1 m
      simp only [List.mem_singleton] at he; subst e
      obtain ⟨c,hc,eq⟩ := mapM_mem hls _ (List.of_mem_zip hm).1
      exact .inl fun l mem => by
        cases List.mem_singleton.mp mem
        exact (side hss' hc).2 eq (.alloc hla)
    · subst st
      simp only [List.mem_singleton] at he; subst e
      refine .inl fun l hl => ?_
      obtain ⟨row, hrow, hlr⟩ := List.mem_flatten.1 hl
      obtain ⟨c, hc, hrw⟩ := mapM_mem hcs row hrow
      obtain ⟨sp, hsp, hrw⟩ := Option.bind_eq_some_iff.mp hrw
      obtain ⟨_, hl', eq⟩ := mapM_mem hrw l hlr
      exact (side hss' hc).2 eq (placed_span hsp _ hl')
    · exact hand m
    · exact hand m
    · exact own m
    · split at m
      · exact hand m
      contradiction
    · exact last m
  case' clcQuery fld => cases fld
  case' bar f => cases f
  all_goals
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    try cases_type* And Exists
    try subst_vars
  all_goals first
    | refine meetStep_fp ?_ ‹_›
    | refine tcIssue_fp ?_ ‹_›
    | (refine tcStep_fp ?_ ?_ ‹_›; rotate_left; apply peer_wait)
    | refine Fp.plain ?_ ?_
  all_goals (try split) <;> try simp_all [Beside, barEvs, Placed.round, Placed.bar, Placed.wg, Placed.alloc,
    Option.bind_eq_some_iff]
  all_goals try placed_fp
  all_goals try
    intro u hu b hb l hl
    obtain ⟨⟨⟨_, _⟩, _⟩, hx, he⟩ := mapM_mem ‹_› u hu
    have hdw := dests_win _ (List.of_mem_zip hx).1
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at he; cases_type* Exists And; subst_vars
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; (try cases_type* Or) <;> subst_vars <;>
      exact placed_bytes ‹_› (by rcases hdw with h | h <;> simp_all) l hl
  all_goals try
    refine ⟨placed_bytes ‹_› (by simp [Op.writes]), fun b hb l hl => ?_⟩
    obtain ⟨_, -, he⟩ := mapM_mem ‹_› b hb
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at he; cases_type* Exists And; subst_vars
    exact placed_bytes ‹_› (by simp [Op.writes, writesParam]) l (List.mem_of_mem_drop (List.mem_of_mem_take hl))
  all_goals try (intros; (try subst_vars); (try simp only [List.mem_singleton] at *); (try subst_vars))
  all_goals try first | placed_fp | (refine .inl ?_; placed_fp)

/-- **Where a valid step's events lie** (`Fp`). -/
theorem step_fp (hv : Valid env s r s') :
    ∃ g i, env.code[s.pc]? = some (g, i) ∧ Fp env s i r := by
  unfold Valid at hv
  split at hv
  next g i hc =>
    refine ⟨g, i, hc, ?_⟩
    rcases post_of_step hv with ⟨-, c, h⟩ | ⟨-, rfl, -⟩
    · exact instr_fp h
    · exact Fp.plain (by simp) (by simp)
  next => exact hv.elim

theorem bind_getElem_mem {α : Type} {xss : List (List α)} {k j : Nat} {x : α} (h : (xss[k]?).bind (·[j]?) = some x) :
    ∃ xs, xss[k]? = some xs ∧ xs[j]? = some x := by
  cases hk : xss[k]? with
  | none => simp [hk] at h
  | some xs => exact ⟨xs, rfl, by simpa [hk] using h⟩

/-- **An access at a word no access places** (`Placed`; a meeting word) lies in its step's rendezvous (`syncEvs`): the
arrival beside the record's one meeting, or the wait after it, or, after both, an arrival or a rendezvous wait. -/
theorem Fp.meetAt (hF : Fp env s i r) {x : L} (hx : ∀ wr, ¬Placed env i wr x) {k j : Nat}
    {b : Access L Empty .thread} (hb : (r.own[k]?).bind (·[j]?) = some (.acc b)) (hl : x ∈ b.fp) :
    ∃ pre y ord mt post, r.own = pre ++ syncEvs env s y ord mt ++ post ∧ env.meet s.meets = x ∧ b.fp = [x] ∧
      (∀ k' j' l o ins, (r.own[k']?).bind (·[j']?) = some (.meet l o ins) → k' = pre.length ∧ j' = 0) ∧
      ((k = pre.length ∧ j = 1 ∧ ∃ sm u, b.op = .rmw sm .rendezvousArrive none u) ∨
        (pre.length + 1 < k ∧ ∃ sm u, b.op = .rmw sm .rendezvousArrive none u) ∨
        ∃ sm n v, b.op = .read sm (.wait (.reached n)) v) := by
  obtain ⟨-, pre, sync, post, he, hs, hpre, hpost⟩ := hF
  obtain ⟨st, hst, hj⟩ := bind_getElem_mem hb
  have hpl : ∀ {sy la : Bool}, Beside env s i sy la (.acc b) → la = true ∧ sy = true ∧ b.fp = [env.meet s.meets] ∧
      ((∃ sm u, b.op = .rmw sm .rendezvousArrive none u) ∨ ∃ sm n v, b.op = .read sm (.wait (.reached n)) v) := by
    rintro sy la (h | h)
    · exact (hx _ (h x hl)).elim
    · exact h
  rw [he] at hst
  -- the record's stage `k`: before the rendezvous, in it, or after it
  by_cases hk1 : k < pre.length
  · rw [List.append_assoc, List.getElem?_append_left hk1] at hst
    exact absurd (hpl (hpre st (List.mem_of_getElem? hst) _ (List.mem_of_getElem? hj))).1 (by simp)
  rw [List.append_assoc, List.getElem?_append_right (by omega)] at hst
  rcases hs with rfl | ⟨y, ord, mt, rfl⟩
  · simp only [List.nil_append] at hst
    exact absurd (hpl (hpost st (List.mem_of_getElem? hst) _ (List.mem_of_getElem? hj))).2.1 (by simp)
  have hmeet : ∀ k' j' l o ins, (r.own[k']?).bind (·[j']?) = some (.meet l o ins) → k' = pre.length ∧ j' = 0 := by
    intro k' j' l o ins h
    rw [he] at h
    obtain ⟨st', hst', hj'⟩ := bind_getElem_mem h
    by_cases hk' : k' < pre.length
    · rw [List.append_assoc, List.getElem?_append_left hk'] at hst'
      have := hpre st' (List.mem_of_getElem? hst') _ (List.mem_of_getElem? hj')
      simp [Beside, syncEvs] at this
    rw [List.append_assoc, List.getElem?_append_right (by omega)] at hst'
    obtain ⟨q, rfl⟩ : ∃ q, k' = pre.length + q := ⟨k' - pre.length, by omega⟩
    simp only [Nat.add_sub_cancel_left] at hst'
    rcases q with _ | _ | q
    · simp only [syncEvs, meetEv, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hst'
      subst hst'
      rcases j' with _ | _ | j' <;> simp at hj'
      exact ⟨rfl, rfl⟩
    · simp only [syncEvs, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hst'
      subst hst'; rcases j' with _ | j' <;> simp at hj'
    · simp only [syncEvs, List.cons_append, List.getElem?_cons_succ, List.nil_append] at hst'
      have := hpost st' (List.mem_of_getElem? hst') _ (List.mem_of_getElem? hj')
      simp [Beside, syncEvs] at this
  obtain ⟨q, rfl⟩ : ∃ q, k = pre.length + q := ⟨k - pre.length, by omega⟩
  simp only [Nat.add_sub_cancel_left] at hst
  rcases q with _ | _ | q
  · simp only [syncEvs, meetEv, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hst
    subst hst
    rcases j with _ | _ | j <;> simp at hj
    subst hj
    simp only [List.mem_singleton] at hl; subst hl
    exact ⟨pre, y, ord, mt, post, he, rfl, rfl, hmeet, .inl ⟨rfl, rfl, _, _, rfl⟩⟩
  · simp only [syncEvs, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hst
    subst hst
    rcases j with _ | j <;> simp at hj
    subst hj
    simp only [List.mem_singleton] at hl; subst hl
    exact ⟨pre, y, ord, mt, post, he, rfl, rfl, hmeet, .inr (.inr ⟨_, _, _, rfl⟩)⟩
  · simp only [syncEvs, List.cons_append, List.getElem?_cons_succ, List.nil_append] at hst
    obtain ⟨-, -, hfp, hop⟩ := hpl (hpost st (List.mem_of_getElem? hst) _ (List.mem_of_getElem? hj))
    rw [hfp, List.mem_singleton] at hl
    refine ⟨pre, y, ord, mt, post, he, hl.symm, hl ▸ hfp, hmeet, ?_⟩
    rcases hop with hop | hop
    · exact .inr (.inl ⟨by omega, hop⟩)
    · exact .inr (.inr hop)

end Fp

end Lachesis.Warp
