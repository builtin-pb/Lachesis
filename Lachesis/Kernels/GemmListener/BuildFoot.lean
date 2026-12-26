import Kernels.GemmListener.MeetsTmem
import Proofs.Kit.Warp.Order

/-! # Only a meeting's own accesses are at a meeting's word, and nobody writes the parameter

Read off the text, whatever a thread has heard. The kit has this for kernels whose blocks are not paired (`Warp.Apart.unpaired`); here four instructions reach into the other block of the pair.
-/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {ev : Env Reg Loc} {s z : State} {i : Instr Reg} {r : Rec}

/-- Where a line's accesses may lie, and its writes (`wr`). -/
def Lies (wr : Bool) (l : Loc) : Prop := (∀ c w μ m, l ≠ .meet c w μ m) ∧ (wr = true → ∀ j, l ≠ .byte par.name none j)

theorem Lies.other {wr : Bool} {l : Loc} (h : ∀ v p b, l ≠ .byte v p b) (hm : ∀ c w μ m, l ≠ .meet c w μ m) : Lies wr l := ⟨hm, fun _ _ => h _ _ _⟩
theorem Lies.cell {wr : Bool} {c a b : Nat} : Lies wr (.cell c a b) := .other nofun nofun

/-- The lines that do not look at the other block. -/
def easy (i : Instr Reg) : Bool := !(i matches .mma .. | .tcCp .. | .alloc .. | .dealloc .. | .relinquish | .spin .. | .casSpin ..) && !Warp.writesParam i
/-- And those that do. -/
def reaches (i : Instr Reg) : Bool := i matches .mma .. | .alloc .. | .dealloc .. | .relinquish
def alone (env : Env Reg Loc) : Env Reg Loc := { env with pair := none }

set_option maxHeartbeats 1000000 in
theorem step_alone (hi : easy i = true) {told : Told} {pick : Pick} : Instr.step (alone ev) s told pick i = Instr.step ev s told pick i := by
  cases i <;> first | (cases hi; done) | rfl

theorem locate_low (h : Setup k d) {w : Win} {al n : Nat} {l : Loc} (hl : (env k d t).locate w al n = some l) (wr : Bool) (hw : wr = true → w ≠ .sp .param) : Lies wr l := by
  obtain ⟨h1, h2⟩ := Warp.locate_np (d := d) (ℓ := k) t hl
  refine ⟨h1, fun e j hj => h2 (by rw [h.dec.vars]; decide) (hw e) ?_⟩
  subst hj
  exact Warp.param_space (v := par) (by rw [h.params]; exact .head _) j
theorem read_low (h : Setup k d) {w : Win} {al n : Nat} {l : Loc} (hl : (env k d t).locate w al n = some l) : Lies false l := locate_low h hl _ nofun
theorem bytes_low (h : Setup k d) {w : Win} {al m n : Nat} {ls : Fp} (hw : w ≠ .sp .param) (hl : (env k d t).bytes w al m n = some ls) (wr : Bool) : ∀ l ∈ ls, Lies wr l := fun l hm => by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨_, -, hl⟩ := hl
  obtain ⟨_, -, hl⟩ := mapM_mem hl l hm
  exact locate_low h hl wr fun _ => hw

theorem placed_low (h : Setup k d) (hi : easy i = true) (wr : Bool) (l : Loc) (hl : Warp.Placed (alone (env k d t)) i wr l) : Lies wr l := by
  rcases hl with ⟨w, al, n, hl, hw⟩ | ⟨b, rfl⟩ | ⟨m, rfl⟩ | hl | hl
  · exact locate_low h hl wr fun e h' => by
      have := hw e h'
      simp only [easy, this, Bool.not_true, Bool.and_false] at hi; cases hi
  · exact .other nofun nofun
  · exact .other nofun nofun
  · rw [show (alone (env k d t)).alloc = _ from pool_eq h] at hl; cases hl; exact .other nofun nofun
  · cases hl; exact .other nofun nofun

/-- What the other block's places are. -/
theorem sides_low (h : Setup k d) {ss : List (Side Loc)} (hs : (env k d t).sides = some ss) : ∀ c ∈ ss, ∀ r q l, c.tm (.cell t.1 r q) = some l → ∃ c', l = .cell c' r q := by
  unfold Env.sides at hs
  rw [pair_eq h] at hs
  simp only [rank_window h, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hs
  subst hs
  intro c hc
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc
  intro r q l hl
  simp only at hl; split at hl
  · cases hl; exact ⟨_, rfl⟩
  · rw [peer_cell h] at hl; cases hl; exact ⟨_, rfl⟩

/-- Every cell that an operation spans is a cell. -/
theorem span_low {P : Loc → Prop} (hc0 : ∀ c r q, P (.cell c r q)) (h : Setup k d) {ss : List (Side Loc)} (hs : (env k d t).sides = some ss) {c : Side Loc} (hc : c ∈ ss) {ts : List Nat} {ls : Fp}
    (hl : ((ts.mapM ((env k d t).locate (.sp .tmem) 1)).bind fun a => a.mapM c.tm) = some ls) : ∀ l ∈ ls, P l := fun l hm => by
  obtain ⟨as, h1, h2⟩ := Option.bind_eq_some_iff.1 hl
  obtain ⟨a, ha, h3⟩ := mapM_mem h2 l hm
  obtain ⟨n, -, h4⟩ := mapM_mem h1 a ha
  obtain ⟨r, q, rfl⟩ := tmem_cell h4
  obtain ⟨c', rfl⟩ := sides_low h hs c hc r q l h3
  exact hc0 _ _ _

theorem mmaCells_low {P : Loc → Prop} (hc0 : ∀ c r q, P (.cell c r q)) (h : Setup k d) {ss : List (Side Loc)} (hs : (env k d t).sides = some ss) {c : Side Loc} (hc : c ∈ ss) {x : Mma} {j i' : Nat} {ls : Fp} (hl : (env k d t).mmaCells x c.tm j i' = some ls) : ∀ l ∈ ls, P l := fun l hm => by
  unfold Env.mmaCells at hl
  obtain ⟨_, -, h1⟩ := mapM_mem hl l hm
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
  obtain ⟨a, h2, h3⟩ := h1
  obtain ⟨r, q, rfl⟩ := tmem_cell h2
  obtain ⟨c', rfl⟩ := sides_low h hs c hc r q l h3
  exact hc0 _ _ _

theorem mmaReads_low {P : Loc → Prop} (hc0 : ∀ c r q, P (.cell c r q)) (hl0 : ∀ {w : Win} {al n : Nat} {l : Loc}, (env k d t).locate w al n = some l → P l) (h : Setup k d) {ss : List (Side Loc)} (hs : (env k d t).sides = some ss) {x : Mma} {j : Nat} {rs : List (Fp × AsyncOperand)} (hm : (env k d t).mmaReads x ss j = some rs) : ∀ p ∈ rs, ∀ l ∈ p.1, P l := by
  unfold Env.mmaReads at hm
  simp only [Option.bind_eq_bind] at hm
  obtain ⟨c, hc, hm⟩ := Option.bind_eq_some_iff.1 hm
  have hc := List.mem_of_getElem? hc
  have hsh : ∀ {c : Side Loc} {ds : Option (List Nat)} {fp : Fp}, (ds.bind fun as => as.mapM fun a => (c.sh a).bind fun p => (env k d t).locate p.1 1 p.2) = some fp → ∀ l ∈ fp, P l := by
    intro c ds fp h9 l hl
    obtain ⟨_, -, h9⟩ := Option.bind_eq_some_iff.1 h9
    obtain ⟨_, -, h9⟩ := mapM_mem h9 l hl
    obtain ⟨_, -, h9⟩ := Option.bind_eq_some_iff.1 h9
    exact hl0 h9
  have tm : ∀ {ts : List Nat} {fp : Fp}, ((ts.mapM ((env k d t).locate (.sp .tmem) 1)).bind fun a => a.mapM c.tm) = some fp → ∀ l ∈ fp, P l := fun h' => span_low hc0 h hs hc h'
  have src : ∀ {c : Side Loc} {ds : Option Desc} {g : Desc → List Nat} {q : Fp × AsyncOperand}, ((ds.bind fun dc => (g dc).mapM fun a => (c.sh a).bind fun p => (env k d t).locate p.1 1 p.2).map (·, .src)) = some q → ∀ l ∈ q.1, P l := by
    intro c ds g q h9 l hl
    obtain ⟨sl, hsl, rfl⟩ := Option.map_eq_some_iff.1 h9
    obtain ⟨_, -, hsl⟩ := Option.bind_eq_some_iff.1 hsl
    obtain ⟨_, -, hsl⟩ := mapM_mem hsl l hl
    obtain ⟨_, -, hsl⟩ := Option.bind_eq_some_iff.1 hsl
    exact hl0 hsl
  have last : ∀ {as : Fp × AsyncOperand} {bs cs : List (Fp × AsyncOperand)}, (∀ l ∈ as.1, P l) → (∀ p ∈ bs, ∀ l ∈ p.1, P l) → (∀ p ∈ cs, ∀ l ∈ p.1, P l) →
      (match x.scales with
        | none => (some []).bind fun fs => some (as :: bs ++ cs ++ fs)
        | some s => (((List.range (x.m / ss.length)).map fun r => tmemAt s.a r (r / 32)).mapM ((env k d t).locate (.sp .tmem) 1)).bind (fun a => a.mapM c.tm) |>.bind fun a =>
            ((((List.range 4).flatMap fun p => (List.range x.n).map fun j => tmemAt s.b (32 * p + j % 32) (j / 32)).mapM ((env k d t).locate (.sp .tmem) 1)).bind fun a => a.mapM c.tm).bind fun b =>
              (some [(a, AsyncOperand.tmem), (b, .tmem)]).bind fun fs => some (as :: bs ++ cs ++ fs)) = some rs → ∀ p ∈ rs, ∀ l ∈ p.1, P l := by
    intro as bs cs ha hb hc' hm p hp l hl
    have key {fs : List (Fp × AsyncOperand)} (hf : ∀ p ∈ fs, ∀ l ∈ p.1, P l) (e : some (as :: bs ++ cs ++ fs) = some rs) : P l := by
      cases e
      rcases List.mem_append.1 hp with hp | hp
      · rcases List.mem_append.1 hp with hp | hp
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact ha l hl
          · exact hb p hp l hl
        · exact hc' p hp l hl
      · exact hf p hp l hl
    split at hm
    · exact key (by simp) hm
    · obtain ⟨a, ha, hm⟩ := Option.bind_eq_some_iff.1 hm
      obtain ⟨b, hb, hm⟩ := Option.bind_eq_some_iff.1 hm
      refine key (fs := [(a, .tmem), (b, .tmem)]) (fun p hp => ?_) hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact tm ha
      · exact tm hb
  have acc : ∀ {cs : List (Fp × AsyncOperand)}, ((env k d t).mmaCells x c.tm ss.length j).map (fun ds => if ds.isEmpty then [] else [(ds, AsyncOperand.acc)]) = some cs → ∀ p ∈ cs, ∀ l ∈ p.1, P l := by
    intro cs h' p hp l hl
    obtain ⟨ds, hds, rfl⟩ := Option.map_eq_some_iff.1 h'
    split at hp
    · cases hp
    · obtain rfl := List.mem_singleton.1 hp; exact mmaCells_low hc0 h hs hc hds l hl
  split at hm <;> obtain ⟨as, has, hm⟩ := Option.bind_eq_some_iff.1 hm <;> obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.1 hm <;> split at hm <;> obtain ⟨cs, hcs, hm⟩ := Option.bind_eq_some_iff.1 hm
  · obtain ⟨sl, hsl, rfl⟩ := Option.map_eq_some_iff.1 has
    unfold Env.span at hsl; exact last (tm hsl) (fun p hp => let ⟨_, _, e⟩ := mapM_mem hbs p hp; src e) (acc hcs) hm
  · obtain ⟨sl, hsl, rfl⟩ := Option.map_eq_some_iff.1 has
    cases hcs
    unfold Env.span at hsl; exact last (tm hsl) (fun p hp => let ⟨_, _, e⟩ := mapM_mem hbs p hp; src e) (by simp) hm
  · exact last (src has) (fun p hp => let ⟨_, _, e⟩ := mapM_mem hbs p hp; src e) (acc hcs) hm
  · cases hcs
    exact last (src has) (fun p hp => let ⟨_, _, e⟩ := mapM_mem hbs p hp; src e) (by simp) hm

/-! ## Every line -/

theorem foot_step (h : Setup k d) {told : Told} {pick : Pick} (hk : easy i = true ∨ reaches i = true) (hs : Instr.step (env k d t) s told pick i = some (r, z)) : Warp.Fp Lies (env k d t) s (i.maskAt (env k d t) s) r := by
  by_cases he : easy i = true
  · rw [← step_alone he] at hs
    exact (Warp.instr_fp rfl hs).mono rfl rfl (placed_low h he)
  replace hk := hk.resolve_left he
  have peer {la : Loc} (hla : (env k d t).alloc = some la) {b : Bool} {c : Cond} {w : Val} : ∀ st ∈ (env k d t).peerWait la b c w, ∀ e ∈ st, Warp.Beside Lies (env k d t) s (i.maskAt (env k d t) s) true true e := fun st hst e he => by
    rw [pool_eq h] at hla; cases hla
    unfold Env.peerWait at hst
    split at hst
    · obtain rfl := List.mem_singleton.1 hst
      obtain rfl := List.mem_singleton.1 he
      refine .inl fun l hl => ?_
      obtain rfl := List.mem_singleton.1 hl
      exact .other nofun nofun
    · cases hst
  cases i <;> first | (cases hk; done) | skip
  case mma =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, -, ss, hss, _, -, _, -, us, hus, rfl, -⟩ := hs
    refine .plain (fun u hu b hb l hl => ?_) (by simp [Warp.Beside])
    obtain ⟨_, -, he⟩ := mapM_mem hus u hu
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨rs, hrs, c, hc, ds, hds, rfl⟩ := he
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨⟨⟨fp, _⟩, _⟩, hm, rfl⟩ := List.mem_map.1 hb
      exact mmaReads_low (fun _ _ _ => .cell) (read_low h) h hss hrs _ (List.fst_mem_of_mem_zipIdx hm) l hl
    · split at hb
      · simp at hb
      · simp at hb; subst hb; exact mmaCells_low (fun _ _ _ => .cell) h hss (List.mem_of_getElem? hc) hds l hl
  case alloc a n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨_, -, _, -, la, hla, _, -, fp, hfp, ss, hss, hs⟩ := hs
    rw [pool_eq h] at hla; cases hla
    have one {l : Loc} {b : Access Loc Empty .thread} {sy : Bool} (hb : b.fp = [l]) (hl : ∀ wr, Lies wr l) : Warp.Beside Lies (env k d t) s full sy true (.acc b) := .inl fun l' h' => by rw [hb] at h'; obtain rfl := List.mem_singleton.1 h'; exact hl _
    have hand {o : Op Empty .thread} : ∀ st ∈ (env k d t).pair.toList.map (fun p => [Ev.acc ⟨[p.hand], o⟩]), ∀ e ∈ st, Warp.Beside Lies (env k d t) s full true true e := fun st hst e he => by
      rw [pair_eq h] at hst
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at hst
      subst hst; obtain rfl := List.mem_singleton.1 he
      exact one rfl fun wr => by rw [hand_eq]; exact .other nofun nofun
    have again {b : Access Loc Empty .thread} (hb : b.fp = [(env k d t).meet full s.meets]) (ho : (∃ sm u, b.op = .rmw sm .rendezvousArrive none u) ∨ ∃ sm n v, b.op = .read sm (.wait (.reached n)) v) : ∀ e ∈ [Ev.acc b], Warp.Beside Lies (env k d t) s full true true e := fun e he => by
      obtain rfl := List.mem_singleton.1 he; exact .inr ⟨rfl, rfl, hb, ho⟩
    have mine {b : Access Loc Empty .thread} (hb : b.fp = fp) : ∀ e ∈ [Ev.acc b], Warp.Beside Lies (env k d t) s full true true e := fun e he => by
      obtain rfl := List.mem_singleton.1 he; exact .inl fun l hl => bytes_low h (by decide) hfp _ l (hb ▸ hl)
    refine Warp.tcStep_fp (fun rs hrs st hst => ?_) (fun st hst => by obtain rfl := List.mem_singleton.1 hst; exact again rfl (.inr ⟨_, _, _, rfl⟩)) hs
    split at hrs
    · cases hrs
      simp only [List.mem_append, List.mem_singleton] at hst
      rcases hst with ((hst | rfl) | hst) | rfl
      · exact hand st hst
      · exact mine rfl
      · exact hand st hst
      · exact again rfl (.inl ⟨_, _, rfl⟩)
    · obtain ⟨_, -, hrs⟩ := Option.bind_eq_some_iff.1 hrs
      obtain ⟨cs, hcs, hrs⟩ := Option.bind_eq_some_iff.1 hrs
      cases hrs
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with (((((rfl | rfl) | hst) | hst) | rfl) | hst) | rfl
      · intro e he; obtain rfl := List.mem_singleton.1 he
        exact one rfl fun wr => .other nofun nofun
      · intro e he; obtain rfl := List.mem_singleton.1 he
        refine .inl fun l hl => ?_
        obtain ⟨row, hr, hl⟩ := List.mem_flatten.1 hl
        obtain ⟨c, hc, hr⟩ := mapM_mem hcs row hr
        exact span_low (fun _ _ _ => .cell) h hss hc hr l hl
      · exact hand st hst
      · exact hand st hst
      · exact mine rfl
      · split at hst
        · cases hst
        · exact hand st hst
      · exact again rfl (.inl ⟨_, _, rfl⟩)
  case dealloc a n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨_, -, _, -, _, -, la, hla, hs⟩ := hs
    refine Warp.tcStep_fp (fun rs hrs st hst e he => ?_) (peer hla) hs
    rw [pool_eq h] at hla; cases hla
    obtain ⟨cs, hcs, hrs⟩ := Option.bind_eq_some_iff.1 hrs
    cases hrs
    obtain rfl := List.mem_singleton.1 hst
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine .inl fun l hl => ?_
      obtain rfl := List.mem_singleton.1 hl; exact .other nofun nofun
    · refine .inl fun l hl => ?_
      obtain ⟨n, -, h4⟩ := mapM_mem hcs l hl
      obtain ⟨r, q, rfl⟩ := tmem_cell h4
      exact .cell
  case relinquish =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨la, hla, hs⟩ := hs
    refine Warp.tcStep_fp (fun rs hrs st hst e he => ?_) (peer hla) hs
    rw [pool_eq h] at hla; cases hla
    cases hrs
    obtain rfl := List.mem_singleton.1 hst
    obtain rfl := List.mem_singleton.1 he
    refine .inl fun l hl => ?_
    obtain rfl := List.mem_singleton.1 hl
    exact .other nofun nofun

theorem foot (h : Setup k d) (hv : Valid (env k d t) s r z) : ∃ μ, Warp.Fp Lies (env k d t) s μ r := by
  have kinds : ((List.range 1952).map text.line).all (fun gi => easy gi.2 || reaches gi.2) = true := by decide +kernel
  unfold Valid at hv
  split at hv
  next g i hc =>
    have hk := List.all_eq_true.1 kinds (g, i) (by rw [← h.dec.body]; exact List.mem_of_getElem? hc)
    rcases post_of_step hv with ⟨-, told, pick, hs⟩ | ⟨-, rfl, -⟩
    · exact ⟨_, foot_step h (by simpa only [Bool.or_eq_true] using hk) hs⟩
    · exact ⟨0, .plain (by simp) (by simp)⟩
  next => exact hv.elim

/-- Each record that a thread issues, whatever has failed, is a step's, but for a failure. -/
theorem Setup.made (h : Setup k d) {rs : List Rec} (hL : Prog.Later (env k d t) (env k d t).start rs) {i : Nat} (hr : rs[i]? = some r) :
    (∃ q s μ, Warp.Fp Lies (env k d t) s μ q ∧ r.unit = q.unit ∧ ∀ {k' j : Nat} {e : Ev Loc}, e ≠ .fail → ((r.own[k']?).bind (·[j]?) = some e ↔ (q.own[k']?).bind (·[j]?) = some e)) ∨ r = .fail ⟨[], []⟩ :=
  (Warp.later_at hL hr).imp_left fun ⟨q, s, _, hv, hu, hq⟩ => let ⟨μ, hF⟩ := foot h hv; ⟨q, s, μ, hF, hu, hq⟩

theorem Setup.apart (h : Setup k d) : Warp.Apart k d := fun _ _ hL _ _ hr =>
  (h.made hL hr).imp_left fun ⟨q, s, μ, hF, hu, hq⟩ => ⟨q, s, μ, hF.mono rfl rfl fun _ _ h => h.1, hu, hq⟩

/-- **Nobody writes the parameter.** -/
theorem Setup.param_init (h : Setup k d) {runs : Thread k → List Rec} (hL : ∀ t, Prog.Later (env k d t) (env k d t).start (runs t)) {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} (he : (k.prog d).ExecutesUpTo runs H) {e : E} (hw : H.Writes e) {j₀ : Nat} (hl : H.In e (.byte par.name none j₀)) : H.IsInit e := by
  obtain ⟨name, -, -, hn, -⟩ := he
  cases hev : H.ev e with
  | init l v => exact ⟨l, v, hev⟩
  | own th rr k' x =>
    exfalso
    obtain ⟨n, j, rfl, -, hj⟩ := Prog.own_name hn hev
    cases x with
    | acc b =>
      obtain ⟨r, hr, hj⟩ := Option.bind_eq_some_iff.1 hj
      rcases h.made (hL th) hr with ⟨q, s0, _, ⟨-, pre, sync, post, he, hs, hp, hp'⟩, -, hq⟩ | rfl
      swap; · simp [Warp.fail_at] at hj
      obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 ((hq (by simp)).1 hj)
      have h1 := List.mem_of_getElem? h1
      have h2 := List.mem_of_getElem? h2
      have hw' : b.op.writes = true := by simpa [Exec.Writes, Exec.acc?, hev] using hw
      have hl' := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl
      have side {μ : Nat} {sy la : Bool} (h : Warp.Beside Lies (env k d th) s0 μ sy la (.acc b)) : False := by
        rcases h with h | ⟨-, -, h, -⟩
        · exact (h _ hl').2 hw' _ rfl
        · rw [h, List.mem_singleton] at hl'; cases hl'
      rw [he] at h1
      rcases List.mem_append.1 h1 with h1 | h1
      · rcases List.mem_append.1 h1 with h1 | h1
        · exact side (hp st h1 _ h2)
        · rcases hs with rfl | ⟨x, ord, told, rfl⟩
          · cases h1
          · simp only [syncEvs, List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl <;> simp [meetEv] at h2 <;> subst h2 <;> cases List.mem_singleton.1 hl'
      · exact side (hp' st h1 _ h2)
    | _ => simp [Exec.Writes, Exec.acc?, hev] at hw
  | unit i b =>
    exfalso
    obtain ⟨th, n, u, j, r, b0, -, hrn, hb0, -, heq⟩ := Prog.unit_name hn hev
    have hl' : Loc.byte par.name none j₀ ∈ b0.fp := by rw [← congrArg Access.fp heq]; simpa [Exec.In, Exec.fp, hev] using hl
    have hw' : b0.op.writes = true := by
      have h1 : b.op.writes = true := by simpa [Exec.Writes, Exec.acc?, hev] using hw
      have h2 := congrArg (fun a => Op.writes a.op) heq
      simp only [Warp.writes_mapR] at h2
      rw [← h2]; exact h1
    rcases h.made (hL th) hrn with ⟨q, s0, _, hf, hq, -⟩ | rfl
    · rw [hq] at hb0
      obtain ⟨us, hus, hb⟩ := Warp.bind_getElem_mem hb0
      exact (hf.1 us (List.mem_of_getElem? hus) b0 (List.mem_of_getElem? hb) _ hl').2 hw' _ rfl
    · simp [StepOut.fail] at hb0

/-! ## Units touch bytes and cells -/

/-- A byte, or a cell of Tensor Memory: no barrier, and none of the words of a block. -/
def Datum (l : Loc) : Prop := (∃ v p o, l = .byte v p o) ∨ (∃ i o, l = .heap i o) ∨ ∃ c r q, l = .cell c r q

theorem locate_plain {w : Win} {al n : Nat} {l : Loc} (hl : (env k d t).locate w al n = some l) : Datum l := by
  have v {V : Vars} {c u al n : Nat} {sp : Space} (h : V.locate c u sp al n = some l) : Datum l := by
    unfold Vars.locate at h
    obtain ⟨a, -, h⟩ := List.exists_of_findSome?_eq_some h
    split at h <;> cases h
    exact .inl ⟨_, _, _, rfl⟩
  have vi (h : (d.vars k.dyn).locateIn k.clusters t.1 t.2 w al n = some l) : Datum l := by
    by_cases hw : w = .generic
    · subst hw; rw [Vars.locateIn_generic] at h; split at h <;> [skip; split at h] <;> exact v h
    unfold Vars.locateIn at h
    split at h
    · exact absurd rfl hw
    · split at h <;> [exact v h; cases h]
    · split at h <;> cases h; exact .inr (.inr ⟨_, _, _, rfl⟩)
    · exact v h
    · split at h <;> [exact v h; cases h]
  have va (h : k.allocLoc al n = some l) : Datum l := by obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte h; exact .inr (.inl ⟨_, _, h⟩)
  change k.locate d t.1 t.2 w al n = some l at hl
  unfold KLaunch.locate at hl
  dsimp only at hl
  split at hl
  · split at hl <;> [(cases hl; exact vi ‹_›); exact va hl]
  · split at hl <;> [(cases hl; exact vi ‹_›); exact va hl]
  · exact vi hl

/-- What the lines without units, and those that make them, do not use. -/
def bare (env : Env Reg Loc) : Env Reg Loc := { env with pair := none, bar := fun _ => .heap 0 0, round := fun _ => .heap 0 0, alloc := none, wg := none }
def words (i : Instr Reg) : Bool := i matches .bar .. | .cluArrive .. | .cluWait
def lone (i : Instr Reg) : Bool := easy i && !words i && !(i matches .setmaxnreg)

set_option maxHeartbeats 1000000 in
theorem step_bare (hi : lone i = true) {told : Told} {pick : Pick} : Instr.step (bare ev) s told pick i = Instr.step ev s told pick i := by
  cases i <;> first | (cases hi; done) | rfl

theorem meet_unit {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} (h : meetStep ev s i x ord told pick rest so ok = some (r, z)) : r.unit = [] := by
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, -, _, -, _, -, rfl, -⟩ := h
  split <;> split <;> rfl
theorem tc_unit {x : Nat} {told : Told} {pick : Pick} {rest : Unit → Option (List (List (Ev Loc)))} {after : List (List (Ev Loc))} (h : tcStep ev s i x told pick rest after = some (r, z)) : r.unit = [] := by
  unfold tcStep at h
  split at h <;> obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h <;> exact meet_unit h

theorem unit_step (h : Setup k d) {told : Told} {pick : Pick} (hk : lone i = true ∨ words i = true ∨ reaches i = true) (hs : Instr.step (env k d t) s told pick i = some (r, z)) : ∀ us ∈ r.unit, ∀ b ∈ us, ∀ l ∈ b.fp, Datum l := by
  rcases hk with he | hk | hk
  · rw [← step_bare he] at hs
    intro us hu b hb l hl
    rcases (Warp.instr_fp rfl hs).1 us hu b hb l hl with ⟨w, al, n, hl, -⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hl | hl
    · exact locate_plain hl
    · exact .inr (.inl ⟨_, _, rfl⟩)
    · exact .inr (.inl ⟨_, _, rfl⟩)
    · cases hl
    · cases hl
  · suffices r.unit = [] by rw [this]; exact nofun
    cases i <;> first | (cases hk; done) | skip
    case bar f =>
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨_, -, _, -, _, -, hs⟩ := hs
      split at hs <;> simp only [Option.bind_eq_some_iff] at hs
      · obtain ⟨_, -, _, -, hs⟩ := hs; exact meet_unit hs
      · obtain ⟨_, -, hs⟩ := hs; exact meet_unit hs
    case cluArrive | cluWait =>
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨_, -, hs⟩ := hs; exact meet_unit hs
  · cases i <;> first | (cases hk; done) | skip
    case mma =>
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨_, -, ss, hss, _, -, _, -, us, hus, rfl, -⟩ := hs
      intro u hu b hb l hl
      obtain ⟨_, -, he⟩ := mapM_mem hus u hu
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at he
      obtain ⟨rs, hrs, c, hc, ds, hds, rfl⟩ := he
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨⟨⟨fp, _⟩, _⟩, hm, rfl⟩ := List.mem_map.1 hb
        exact mmaReads_low (fun _ _ _ => .inr (.inr ⟨_, _, _, rfl⟩)) locate_plain h hss hrs _ (List.fst_mem_of_mem_zipIdx hm) l hl
      · split at hb
        · simp at hb
        · simp at hb; subst hb; exact mmaCells_low (fun _ _ _ => .inr (.inr ⟨_, _, _, rfl⟩)) h hss (List.mem_of_getElem? hc) hds l hl
    all_goals
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      repeat obtain ⟨_, -, hs⟩ := hs
      rw [tc_unit hs]; exact nofun

theorem unit_plain (h : Setup k d) (hv : Valid (env k d t) s r z) : ∀ us ∈ r.unit, ∀ b ∈ us, ∀ l ∈ b.fp, Datum l := by
  have kinds : ((List.range 1952).map text.line).all (fun gi => lone gi.2 || (words gi.2 || reaches gi.2)) = true := by decide +kernel
  unfold Valid at hv
  split at hv
  next g i hc =>
    have hk := List.all_eq_true.1 kinds (g, i) (by rw [← h.dec.body]; exact List.mem_of_getElem? hc)
    rcases post_of_step hv with ⟨-, told, pick, hs⟩ | ⟨-, rfl, -⟩
    · exact unit_step h (by simpa only [Bool.or_eq_true] using hk) hs
    · exact nofun
  next => exact hv.elim

/-- **No unit touches a barrier, or a word of a block.** -/
theorem Setup.unit_plain (h : Setup k d) {runs : Thread k → List Rec} (hL : ∀ t, Prog.Later (env k d t) (env k d t).start (runs t)) {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} (he : (k.prog d).ExecutesUpTo runs H) {e i0 : E} {b : Access Loc E .unit} (hev : H.ev e = .unit i0 b) :
    ∀ l ∈ b.fp, Datum l := by
  obtain ⟨name, -, -, hn, -⟩ := he
  obtain ⟨th, n, u, j, r, b0, -, hrn, hb0, -, heq⟩ := Prog.unit_name hn hev
  intro l hl
  have hl' : l ∈ b0.fp := by rw [← congrArg Access.fp heq]; exact hl
  rcases Warp.later_at (hL th) hrn with ⟨q, s0, _, hv, hq, -⟩ | rfl
  · rw [hq] at hb0
    obtain ⟨us, hus, hb⟩ := Warp.bind_getElem_mem hb0
    exact GemmListener.unit_plain h hv us (List.mem_of_getElem? hus) b0 (List.mem_of_getElem? hb) l hl'
  · simp [StepOut.fail] at hb0
end

end Lachesis.GemmListener
