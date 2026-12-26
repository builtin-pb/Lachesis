import Kernels.MoeGemmSecond.Walk
import Proofs.Kit.Warp.Sites

/-! # Where a step's accesses lie, whatever the registers hold

No access but a meeting's own is at a meeting's word, and nothing writes what `Fixed` names: the text's only writes outside shared memory go through the output's map, whose place register 854 holds from its line on.
-/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {ev : Env Reg Loc} {s z : State} {i : Instr Reg} {r : Rec}

/-- The windows of the text's own writes. -/
def low : Win → Bool | .sp .shared | .cluster | .sp .tmem => true | _ => false
def cut (env : Env Reg Loc) : Env Reg Loc := { env with pair := none, locate := fun w al n => if low w then env.locate w al n else none }

/-- The lines whose accesses, whatever they are, lie in those windows, in the thread's own block or by the cluster's window. -/
def easy : Instr Reg → Bool
  | .st .weak (.sp .shared) .. | .stmatrix .. | .mbInit .. | .arrive _ (.sp .shared) .. | .arrive _ .cluster .. | .bar .. | .barWarp .. | .tcLd .. | .tcWait .. | .elect .. | .shfl .. | .fence .. | .waitLoop ..
  | .policy .. | .mapa .. | .groupCommit .. | .asyncWait .. | .exit | .trap | .alu .. | .bra .. | .cluArrive .. | .cluWait => true
  | _ => false

set_option maxHeartbeats 1000000 in
theorem step_cut (hi : easy i = true) {told : Told} {pick : Pick} : Instr.step (cut ev) s told pick i = Instr.step ev s told pick i := by
  cases i
  case st sem w _ _ _ =>
    rcases sem with _ | _ <;> cases w with
    | sp u => cases u <;> first | (cases hi; done) | rfl
    | _ => first | (cases hi; done) | rfl
  case arrive sem w _ _ _ _ =>
    cases w with
    | sp u => cases u <;> first | (cases hi; done) | rfl
    | _ => first | (cases hi; done) | rfl
  all_goals first | (cases hi; done) | rfl

/-- Neither a meeting's word nor, written, a byte that stays as the host gave it. -/
def Low (k : KLaunch) (wr : Bool) (l : Loc) : Prop := (∀ c w μ m, l ≠ .meet c w μ m) ∧ (wr = true → ¬Fixed k l)

theorem Low.byte {wr : Bool} {v : String} {c b : Nat} {u : Option Nat} : Low k wr (.byte v (some (c, u)) b) :=
  ⟨by simp, fun _ h => by rcases h with ⟨v, -, j, -, h⟩ | ⟨j, -, h⟩ <;> [cases h; (obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte h; cases h)]⟩
theorem Low.other {wr : Bool} {l : Loc} (h : ∀ v p b, l ≠ .byte v p b) (h' : ∀ i b, l ≠ .heap i b) (hm : ∀ c w μ m, l ≠ .meet c w μ m) : Low k wr l :=
  ⟨hm, fun _ hf => by rcases hf with ⟨v, -, j, -, e⟩ | ⟨j, -, e⟩ <;> [exact h _ _ _ e; (obtain ⟨_, _, -, -, -, e⟩ := allocLoc_byte e; exact h' _ _ e)]⟩
theorem Low.cell {wr : Bool} {c a b : Nat} : Low k wr (.cell c a b) := .other nofun nofun nofun

/-- What a low window gives. -/
theorem locate_low (h : Setup k d) {w : Win} {al n : Nat} {l : Loc} (hw : low w = true) (hl : (env k d t).locate w al n = some l) (wr : Bool) : Low k wr l := by
  have sh {c u n} (hl : (d.vars k.dyn).locate c u .shared al n = some l) : Low k wr l := by
    rw [Vars.locate, h.sharedVars, List.findSome?_singleton] at hl
    split at hl
    · cases hl; exact .byte
    · cases hl
  unfold low at hw
  split at hw
  · change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .shared) al n = some l at hl
    simp only [Vars.locateIn] at hl; split at hl
    · exact sh hl
    · cases hl
  · change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 .cluster al n = some l at hl
    simp only [Vars.locateIn] at hl; split at hl
    · exact sh hl
    · cases hl
  · change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) al n = some l at hl
    simp only [Vars.locateIn] at hl; split at hl
    · cases hl; exact .cell
    · cases hl
  · cases hw

theorem bytes_low (h : Setup k d) {w : Win} {al m n : Nat} {ls : Fp} (hw : low w = true) (hl : (env k d t).bytes w al m n = some ls) (wr : Bool) : ∀ l ∈ ls, Low k wr l := fun l hm => by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨_, -, hl⟩ := hl
  obtain ⟨_, -, hl⟩ := mapM_mem hl l hm
  exact locate_low h hw hl wr
theorem read_low {w : Win} {al n : Nat} {l : Loc} (hl : (env k d t).locate w al n = some l) : Low k false l := ⟨(Warp.locate_np (d := d) (ℓ := k) t hl).1, nofun⟩
theorem bytes_read {w : Win} {al m n : Nat} {ls : Fp} (hl : (env k d t).bytes w al m n = some ls) : ∀ l ∈ ls, Low k false l := fun l hm => by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨_, -, hl⟩ := hl
  obtain ⟨_, -, hl⟩ := mapM_mem hl l hm
  exact read_low hl

/-- The output's bytes are no byte that stays. -/
theorem out_low (h : Setup k d) {n : Nat} {l : Loc} (hn : Mat.out.base k ≤ n ∧ n < Mat.out.base k + Mat.out.size k) (hl : (env k d t).locate (.sp .global) 1 n = some l) (wr : Bool) : Low k wr l := by
  rw [h.global] at hl
  obtain ⟨a, b, e⟩ : ∃ a b, l = .heap a b := by obtain ⟨_, _, -, -, -, e⟩ := allocLoc_byte hl; exact ⟨_, _, e⟩
  subst e
  refine ⟨nofun, fun _ hf => ?_⟩
  rcases hf with ⟨v, -, j, -, e⟩ | ⟨j, hj, e⟩
  · cases e
  · have h1 := h.host.apart.1
    have := KLaunch.allocLoc_inj hl e
    unfold Apart at h1; omega

theorem placed_low (h : Setup k d) (wr : Bool) (l : Loc) (hl : Warp.Placed (cut (env k d t)) i wr l) : Low k wr l := by
  rcases hl with ⟨w, al, n, hl, -⟩ | ⟨b, rfl⟩ | ⟨m, rfl⟩ | hl | hl
  · change (if low w then _ else _) = _ at hl
    split at hl
    · exact locate_low h ‹_› hl wr
    · cases hl
  · exact .other nofun nofun nofun
  · exact .other nofun nofun nofun
  · obtain ⟨_, _, rfl⟩ := KLaunch.env_alloc (d := d) (c := t.1) (t := t.2) hl; exact .other nofun nofun nofun
  · cases hl; exact .other nofun nofun nofun

/-- The lines of the text by the way their accesses are seen to lie where they do. -/
def kind : Instr Reg → Bool
  | .ld .. | .commit .. | .prefetchMap .. | .mma .. | .tcCp .. | .alloc .. | .dealloc .. | .cpBulk .cluster (.sp .global) .. => true
  | .cpBulk (.sp .global) (.sp .shared) (.reg 854) _ (.tile [[_, _]]) none none false => true
  | i => easy i
theorem kinds : ∀ p < 1536, kind (line p).2 = true := by decide +kernel

/-! ## The two blocks of a pair -/

theorem sides_low (h : Setup k d) {ss : List (Side Loc)} (hs : (env k d t).sides = some ss) : ∀ c ∈ ss, (∀ a w a', c.sh a = some (w, a') → w = .cluster) ∧ (∀ r q l, c.tm (.cell t.1 r q) = some l → ∃ c', l = .cell c' r q) := by
  unfold Env.sides at hs
  rw [pair_eq h] at hs
  simp only [rank_window h, side_eq h, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hs
  subst hs
  intro c hc
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
  have key (x : Nat) : (∀ a w a', (⟨fun a => ((env k d t).mapa a (route true (t.1.val % 2) x)).map (.cluster, ·), if x == t.1.val % 2 then some else (pairOf k.clusters t.1).peer⟩ : Side Loc).sh a = some (w, a') → w = .cluster) ∧
      (∀ r q l, (⟨fun a => ((env k d t).mapa a (route true (t.1.val % 2) x)).map (.cluster, ·), if x == t.1.val % 2 then some else (pairOf k.clusters t.1).peer⟩ : Side Loc).tm (.cell t.1 r q) = some l → ∃ c', l = .cell c' r q) := by
    refine ⟨fun a w a' h => ?_, fun r q l hl => ?_⟩
    · obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; rfl
    · simp only at hl; split at hl
      · cases hl; exact ⟨_, rfl⟩
      · rw [peer_cell h] at hl; cases hl; exact ⟨_, rfl⟩
  rcases hc with rfl | rfl <;> exact key _

theorem tmem_cell {n : Nat} {l : Loc} (hl : (env k d t).locate (.sp .tmem) 1 n = some l) : ∃ r q, l = .cell t.1 r q := by
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) 1 n = some l at hl
  simp only [Vars.locateIn] at hl; split at hl
  · cases hl; exact ⟨_, _, rfl⟩
  · cases hl

/-- Every cell that an operation spans is a cell. -/
theorem span_low (h : Setup k d) {ss : List (Side Loc)} (hs : (env k d t).sides = some ss) {c : Side Loc} (hc : c ∈ ss) {ts : List Nat} {ls : Fp}
    (hl : ((ts.mapM ((env k d t).locate (.sp .tmem) 1)).bind fun a => a.mapM c.tm) = some ls) (wr : Bool) : ∀ l ∈ ls, Low k wr l := fun l hm => by
  obtain ⟨as, h1, h2⟩ := Option.bind_eq_some_iff.1 hl
  obtain ⟨a, ha, h3⟩ := mapM_mem h2 l hm
  obtain ⟨n, -, h4⟩ := mapM_mem h1 a ha
  obtain ⟨r, q, rfl⟩ := tmem_cell h4
  obtain ⟨c', rfl⟩ := (sides_low h hs c hc).2 r q l h3
  exact .cell

theorem mmaCells_low (h : Setup k d) {ss : List (Side Loc)} (hs : (env k d t).sides = some ss) {c : Side Loc} (hc : c ∈ ss) {x : Mma} {j i' : Nat} {ls : Fp} (hl : (env k d t).mmaCells x c.tm j i' = some ls) (wr : Bool) : ∀ l ∈ ls, Low k wr l := fun l hm => by
  unfold Env.mmaCells at hl
  obtain ⟨_, -, h1⟩ := mapM_mem hl l hm
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
  obtain ⟨a, h2, h3⟩ := h1
  obtain ⟨r, q, rfl⟩ := tmem_cell h2
  obtain ⟨c', rfl⟩ := (sides_low h hs c hc).2 r q l h3
  exact .cell

theorem mmaReads_low (h : Setup k d) {ss : List (Side Loc)} (hs : (env k d t).sides = some ss) {x : Mma} {j : Nat} {rs : List (Fp × AsyncOperand)} (hm : (env k d t).mmaReads x ss j = some rs) : ∀ p ∈ rs, ∀ l ∈ p.1, Low k false l := by
  unfold Env.mmaReads at hm
  simp only [Option.bind_eq_bind] at hm
  obtain ⟨c, hc, hm⟩ := Option.bind_eq_some_iff.1 hm
  have hc := List.mem_of_getElem? hc
  have hsh : ∀ {c : Side Loc} {ds : Option (List Nat)} {fp : Fp}, (ds.bind fun as => as.mapM fun a => (c.sh a).bind fun p => (env k d t).locate p.1 1 p.2) = some fp → ∀ l ∈ fp, Low k false l := by
    intro c ds fp h l hl
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := mapM_mem h l hl
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact read_low h
  have tm : ∀ {ts : List Nat} {fp : Fp}, ((ts.mapM ((env k d t).locate (.sp .tmem) 1)).bind fun a => a.mapM c.tm) = some fp → ∀ l ∈ fp, Low k false l := fun h' => span_low h hs hc h' _
  have src : ∀ {c : Side Loc} {ds : Option Desc} {g : Desc → List Nat} {q : Fp × AsyncOperand}, ((ds.bind fun dc => (g dc).mapM fun a => (c.sh a).bind fun p => (env k d t).locate p.1 1 p.2).map (·, .src)) = some q → ∀ l ∈ q.1, Low k false l := by
    intro c ds g q h l hl
    obtain ⟨sl, hsl, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨_, -, hsl⟩ := Option.bind_eq_some_iff.1 hsl
    obtain ⟨_, -, hsl⟩ := mapM_mem hsl l hl
    obtain ⟨_, -, hsl⟩ := Option.bind_eq_some_iff.1 hsl
    exact read_low hsl
  have last : ∀ {as : Fp × AsyncOperand} {bs cs : List (Fp × AsyncOperand)}, (∀ l ∈ as.1, Low k false l) → (∀ p ∈ bs, ∀ l ∈ p.1, Low k false l) → (∀ p ∈ cs, ∀ l ∈ p.1, Low k false l) →
      (match x.scales with
        | none => (some []).bind fun fs => some (as :: bs ++ cs ++ fs)
        | some s => (((List.range (x.m / ss.length)).map fun r => tmemAt s.a r (r / 32)).mapM ((env k d t).locate (.sp .tmem) 1)).bind (fun a => a.mapM c.tm) |>.bind fun a =>
            ((((List.range 4).flatMap fun p => (List.range x.n).map fun j => tmemAt s.b (32 * p + j % 32) (j / 32)).mapM ((env k d t).locate (.sp .tmem) 1)).bind fun a => a.mapM c.tm).bind fun b =>
              (some [(a, AsyncOperand.tmem), (b, .tmem)]).bind fun fs => some (as :: bs ++ cs ++ fs)) = some rs → ∀ p ∈ rs, ∀ l ∈ p.1, Low k false l := by
    intro as bs cs ha hb hc' hm p hp l hl
    have key {fs : List (Fp × AsyncOperand)} (hf : ∀ p ∈ fs, ∀ l ∈ p.1, Low k false l) (e : some (as :: bs ++ cs ++ fs) = some rs) : Low k false l := by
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
  have acc : ∀ {cs : List (Fp × AsyncOperand)}, ((env k d t).mmaCells x c.tm ss.length j).map (fun ds => if ds.isEmpty then [] else [(ds, AsyncOperand.acc)]) = some cs → ∀ p ∈ cs, ∀ l ∈ p.1, Low k false l := by
    intro cs h' p hp l hl
    obtain ⟨ds, hds, rfl⟩ := Option.map_eq_some_iff.1 h'
    split at hp
    · cases hp
    · obtain rfl := List.mem_singleton.1 hp; exact mmaCells_low h hs hc hds _ l hl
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

/-- The lines that write through the output's map. -/
def outs : Instr Reg → Bool | .cpBulk (.sp .global) .. => true | _ => false

/-- Every byte of a tile of the output lies in it, whatever its coordinates. -/
theorem tile_out (h : Setup k d) {cs : List Int} {sh : Nat} {ps : List (Option Nat × Nat)} (hp : (Mat.out.map k (Mat.out.base k)).bytes cs sh = some ps) : ∀ p ∈ ps, ∀ n, p.1 = some n → Mat.out.base k ≤ n ∧ n < Mat.out.base k + Mat.out.size k := by
  unfold Tmap.bytes at hp
  simp only [Option.bind_eq_bind] at hp
  obtain ⟨a0, ha, hp⟩ := Option.bind_eq_some_iff.1 hp
  obtain rfl : (⟨Mat.out.cols k, Mat.out.elem, Mat.out.box.1, 1⟩ : Axis) = a0 := Option.some.inj ha
  obtain ⟨_, -, hp⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨_, hg, hp⟩ := Option.bind_eq_some_iff.1 hp
  have hl := ((Option.guard_eq_some' _).1 hg).2.1
  cases hp
  intro p hp n hn
  obtain ⟨⟨q, i⟩, hq, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
  have hq := List.fst_mem_of_mem_zipIdx hq
  obtain ⟨j0, j1, rfl⟩ : ∃ j0 j1, q = [j0, j1] := by
    simp only [Mat.map, List.foldr_cons, List.foldr_nil, List.mem_flatMap, List.mem_map, List.mem_singleton] at hq
    obtain ⟨_, ⟨_, rfl, _, -, rfl⟩, _, -, rfl⟩ := hq
    exact ⟨_, _, rfl⟩
  obtain ⟨c0, c1, hcs⟩ : ∃ c0 c1, cs.modifyHead (· / ((Mat.out.map k (Mat.out.base k)).pack : Int)) = [c0, c1] := by
    have : (cs.modifyHead (· / ((Mat.out.map k (Mat.out.base k)).pack : Int))).length = 2 := hl
    match h2 : cs.modifyHead (· / ((Mat.out.map k (Mat.out.base k)).pack : Int)), this with
    | [c0, c1], _ => exact ⟨c0, c1, rfl⟩
  rw [hcs] at hn
  have hb := List.mem_range.1 hb
  change b < 2 at hb
  simp only [Mat.map, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.sum_cons, List.sum_nil] at hn
  split at hn
  · rename_i hr
    obtain rfl := Option.some.inj hn
    have e1 : Mat.out.cols k = 7168 := rfl
    have e2 : Mat.out.size k = Mat.out.rows k * 14336 := rfl
    have e3 : Mat.out.pitch k = 14336 := rfl
    have e4 : Mat.out.elem = 2 := rfl
    rw [e1] at hr; rw [e2, e3, e4]
    generalize Mat.out.rows k = R at *
    dsimp only
    omega
  · cases hn

/-- The bytes of the output that a store's pairs name. -/
theorem copies_out (h : Setup k d) {cx cy : Src Reg} {dst src : Nat} {ps : List (Option Nat × Nat)} (hp : (env k d t).copies s (.sp .global) (.sp .shared) dst src (some (Mat.out.map k (Mat.out.base k))) (.tile [[cx, cy]]) = some ps) :
    ∀ p ∈ ps, Mat.out.base k ≤ p.2 ∧ p.2 < Mat.out.base k + Mat.out.size k := by
  simp only [Env.copies, Option.bind_eq_bind, reduceCtorEq, ↓reduceIte, Option.bind_some] at hp
  obtain ⟨bs, hbs, hp⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨_, -, hp⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨_, -, hp⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨qs, hqs, hp⟩ := Option.bind_eq_some_iff.1 hp
  cases hp
  obtain ⟨qs', hqs', rfl⟩ := Option.map_eq_some_iff.1 hqs
  intro p hp
  obtain ⟨⟨g, a⟩, hg, hp⟩ := List.mem_filterMap.1 hp
  obtain ⟨n, rfl, rfl⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨row, hr, hg⟩ := List.mem_flatten.1 hg
  obtain ⟨⟨cs, j⟩, -, hr⟩ := mapM_mem hqs' row hr
  exact tile_out h hr _ hg n rfl

theorem foot_step (h : Setup k d) {i : Instr Reg} (hk : kind i = true) {told : Told} {pick : Pick} (hs : Instr.step (env k d t) s told pick i = some (r, z)) (ho : outs i = true → s.regs 854 = some Mat.out.place) : Warp.Fp (Low k) (env k d t) s (i.maskAt (env k d t) s) r := by
  by_cases he : easy i = true
  · rw [← step_cut he] at hs
    exact (Warp.instr_fp rfl hs).mono rfl rfl (placed_low h)
  cases i <;> first | (exact absurd rfl he) | (cases hk; done) | (exact absurd hk he) | skip
  case ld sem w n ds a =>
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨_, -, ls, hls, hs⟩ := hs
    cases hs
    refine .plain (by simp) fun st hst e he => ?_
    obtain rfl := List.mem_singleton.1 hst
    obtain ⟨⟨fp, _⟩, hx, rfl⟩ := List.mem_map.1 he
    refine .inl fun l hl => ?_
    simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at hls
    obtain ⟨_, -, hls⟩ := hls
    obtain ⟨_, -, h1⟩ := mapM_mem hls fp (List.fst_mem_of_mem_zipIdx hx)
    obtain ⟨_, -, h1⟩ := mapM_mem h1 l hl
    exact read_low h1
  case commit mb cm =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, -, _, -, _, -, us, hus, rfl, -⟩ := hs
    refine .plain (fun u hu b hb l hl => ?_) (by simp [Warp.Beside])
    obtain ⟨⟨⟨w, ad⟩, v⟩, hx, he⟩ := mapM_mem hus u hu
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨_, -, lb, hlb, rfl⟩ := he
    obtain rfl := List.mem_singleton.1 hb
    have hw : w = .cluster := by rcases Warp.dests_win _ (List.fst_mem_of_mem_zipIdx hx) with h | h <;> exact h
    subst hw
    exact bytes_low h rfl hlb _ l hl
  case prefetchMap a =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, -, _, -, rfl, -⟩ := hs
    exact .plain (by simp) (by simp)
  case mma =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, -, ss, hss, _, -, _, -, us, hus, rfl, -⟩ := hs
    refine .plain (fun u hu b hb l hl => ?_) (by simp [Warp.Beside])
    obtain ⟨_, -, he⟩ := mapM_mem hus u hu
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨rs, hrs, c, hc, ds, hds, rfl⟩ := he
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨⟨⟨fp, _⟩, _⟩, hm, rfl⟩ := List.mem_map.1 hb
      exact mmaReads_low h hss hrs _ (List.fst_mem_of_mem_zipIdx hm) l hl
    · split at hb
      · simp at hb
      · simp at hb; subst hb; exact mmaCells_low h hss (List.mem_of_getElem? hc) hds _ l hl
  case tcCp =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, -, _, -, _, -, _, -, ss, hss, us, hus, rfl, -⟩ := hs
    refine .plain (fun u hu b hb l hl => ?_) (by simp [Warp.Beside])
    obtain ⟨⟨⟨c, _⟩, _⟩, hx, he⟩ := mapM_mem hus u hu
    have hc := List.fst_mem_of_mem_zipIdx hx
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hc
    obtain ⟨c', hc, _, -, rfl, rfl⟩ := hc
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨ls, hls, sp, hsp, cs, hcs, rfl⟩ := he
    simp at hb; rcases hb with rfl | rfl
    · simp only [Option.map_eq_some_iff] at hls
      obtain ⟨lss, hlss, rfl⟩ := hls
      obtain ⟨row, hrow, hlr⟩ := List.mem_flatten.1 hl
      obtain ⟨⟨_, _⟩, -, hr⟩ := mapM_mem hlss row hrow
      simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨⟨w2, a2⟩, hw2, hr⟩ := hr
      exact bytes_read hr l hlr
    · exact span_low h hss hc (Option.bind_eq_some_iff.2 ⟨sp, hsp, hcs⟩) _ l hl
  case alloc a n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨_, -, _, -, la, hla, _, -, fp, hfp, ss, hss, hs⟩ := hs
    have hla : la = pairAlloc t.1 := Option.some.inj (hla.symm.trans (alloc_eq h))
    subst hla
    have one {l : Loc} {b : Access Loc Empty .thread} {sy : Bool} (hb : b.fp = [l]) (hl : ∀ wr, Low k wr l) : Warp.Beside (Low k) (env k d t) s ((Instr.alloc a n).maskAt (env k d t) s) sy true (.acc b) := .inl fun l' h' => by rw [hb] at h'; obtain rfl := List.mem_singleton.1 h'; exact hl _
    have hand {o : Op Empty .thread} : ∀ st ∈ (env k d t).pair.toList.map (fun p => [Ev.acc ⟨[p.hand], o⟩]), ∀ e ∈ st, Warp.Beside (Low k) (env k d t) s ((Instr.alloc a n).maskAt (env k d t) s) true true e := fun st hst e he => by
      rw [pair_eq h] at hst
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at hst
      subst hst; obtain rfl := List.mem_singleton.1 he
      exact one rfl fun wr => by rw [hand_eq h]; exact .other nofun nofun nofun
    have again {b : Access Loc Empty .thread} (hb : b.fp = [(env k d t).meet ((Instr.alloc a n).maskAt (env k d t) s) s.meets]) (ho : (∃ sm u, b.op = .rmw sm .rendezvousArrive none u) ∨ ∃ sm n v, b.op = .read sm (.wait (.reached n)) v) : ∀ e ∈ [Ev.acc b], Warp.Beside (Low k) (env k d t) s ((Instr.alloc a n).maskAt (env k d t) s) true true e := fun e he => by
      obtain rfl := List.mem_singleton.1 he; exact .inr ⟨rfl, rfl, hb, ho⟩
    have mine {b : Access Loc Empty .thread} (hb : b.fp = fp) : ∀ e ∈ [Ev.acc b], Warp.Beside (Low k) (env k d t) s ((Instr.alloc a n).maskAt (env k d t) s) true true e := fun e he => by
      obtain rfl := List.mem_singleton.1 he; exact .inl fun l hl => bytes_low h rfl hfp _ l (hb ▸ hl)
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
      simp only [List.mem_append, List.mem_singleton] at hst
      rcases hst with ((((hst | hst) | hst) | rfl) | hst) | rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl <;> intro e he <;> obtain rfl := List.mem_singleton.1 he
        · exact one rfl fun wr => .other nofun nofun nofun
        refine .inl fun l hl => ?_
        obtain ⟨row, hr, hl⟩ := List.mem_flatten.1 hl
        obtain ⟨c, hc, hr⟩ := mapM_mem hcs row hr
        exact span_low h hss hc hr _ l hl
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
    have hla : la = pairAlloc t.1 := Option.some.inj (hla.symm.trans (alloc_eq h))
    subst hla
    refine Warp.tcStep_fp (fun rs hrs st hst e he => ?_) (fun st hst e he => ?_) hs
    · obtain ⟨cs, hcs, hrs⟩ := Option.bind_eq_some_iff.1 hrs
      cases hrs
      obtain rfl := List.mem_singleton.1 hst
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · refine .inl fun l hl => ?_
        obtain rfl := List.mem_singleton.1 hl; exact .other nofun nofun nofun
      · refine .inl fun l hl => ?_
        obtain ⟨n, -, h4⟩ := mapM_mem hcs l hl
        obtain ⟨r, q, rfl⟩ := tmem_cell h4
        exact .cell
    · unfold Env.peerWait at hst
      split at hst
      · obtain rfl := List.mem_singleton.1 hst
        obtain rfl := List.mem_singleton.1 he
        refine .inl fun l hl => ?_
        obtain rfl := List.mem_singleton.1 hl
        exact .other nofun nofun nofun
      · cases hst
  case cpBulk dw sw dst src sz mb cm g =>
    refine .plain (fun u hu b hb l hl => ?_) fun st hst e he => by
      obtain ⟨⟨rest, ho', hr⟩, -⟩ := cpBulk_own hs
      rw [ho'] at hst
      rcases List.mem_cons.1 hst with rfl | hst
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 he; trivial
      · rw [hr st hst] at he; obtain rfl := List.mem_singleton.1 he; trivial
    by_cases hd : dw = .cluster
    · subst hd
      obtain ⟨_, _, rfl, -, hm, -⟩ | ⟨_, _, rfl, hs⟩ | ⟨w, _, _, -, hw, hd⟩ := bulk_access hs hu hb
      · exact bytes_read hm l hl
      · obtain ⟨_, hn⟩ := hs l hl; exact read_low hn
      · obtain rfl : w = .cluster := by rcases Warp.dests_win _ hw with h | h <;> exact h
        rcases hd with ⟨_, _, _, _, -, rfl, hm⟩ | ⟨hd, -⟩
        · exact bytes_low h rfl hm _ l hl
        · obtain ⟨_, _, -, hn⟩ := hd l hl; exact locate_low h rfl hn _
    · obtain ⟨rfl, rfl, rfl, cx, cy, rfl, rfl, rfl, rfl⟩ : dw = .sp .global ∧ sw = .sp .shared ∧ dst = .reg 854 ∧ ∃ cx cy, sz = .tile [[cx, cy]] ∧ mb = none ∧ cm = none ∧ g = false := by
        unfold kind at hk; split at hk <;> simp_all [easy]
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hu
      obtain ⟨dv, av, _, _, lm, hdv, -, h1, h2, hlm, -, hx⟩ := bulk_unit hs hj
      cases h1; cases h2
      have hdv : dv = Mat.out.place := by
        have : s.regs 854 = some dv := hdv
        rw [ho rfl] at this; exact (Option.some.inj this).symm
      subst hdv
      have hmap := h.tmap t .out
      have none_ : lm = none := by
        cases lm with
        | none => rfl
        | some l => have : (env k d t).tmap Mat.out.place = none := (hlm l rfl).2.2; rw [hmap] at this; cases this
      subst none_
      rcases hx with ⟨_, h, -⟩ | ⟨w, ad, lb, ps, ls, ld, lf, hw, hps, hls, hld, hlf, hlb, -, rfl⟩
      · cases h
      obtain ⟨rfl, rfl⟩ : w = .sp .global ∧ ad = some := by
        have := List.mem_of_getElem? hw
        simp only [Env.dests, List.mem_singleton, Prod.mk.injEq] at this
        exact this
      obtain rfl : lb = none := by cases lb <;> simp_all
      change (env k d t).copies s _ _ _ _ ((env k d t).tmap Mat.out.place) _ = _ at hps
      rw [hmap] at hps
      have hin := copies_out h hps
      have place {q : Option Nat × Nat → Bool} {fp : Fp} (hf : ((ps.filter q).mapM fun p => (some p.2).bind ((env k d t).locate (.sp .global) 1)) = some fp) (wr : Bool) : ∀ l ∈ fp, Low k wr l := fun l hl => by
        obtain ⟨p, hp, hl⟩ := mapM_mem hf l hl
        exact out_low h (hin p (List.mem_filter.1 hp).1) hl wr
      rw [List.partition_eq_filter_filter] at hls hld hlf
      simp only [Option.bind_none, Option.toList_none, List.nil_append, List.map_nil, List.not_mem_nil, false_or, Option.map_none, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_left] at hb
      rcases hb with (rfl | rfl) | ⟨-, rfl⟩
      · obtain ⟨_, -, hl⟩ := mapM_mem hls l hl; exact read_low hl
      · exact place hld _ l hl
      · exact place hlf _ l hl

theorem foot (h : Setup k d) (hv : Valid (env k d t) s r z) (ho : outs (line s.pc).2 = true → s.regs 854 = some Mat.out.place) : ∃ μ, Warp.Fp (Low k) (env k d t) s μ r := by
  unfold Valid at hv
  split at hv
  next g i hc =>
    have hp : s.pc < 1536 := by
      have := (List.getElem?_eq_some_iff.1 hc).1
      change _ < d.body.length at this
      rw [h.dec.body] at this; simpa using this
    have hc' := h.code t (i := s.pc) (Nat.ble_eq_true_of_le hp)
    have e : line s.pc = (g, i) := Option.some.inj (hc'.symm.trans hc)
    have hk := kinds _ hp
    rw [e] at hk ho
    rcases post_of_step hv with ⟨-, told, pick, hs⟩ | ⟨-, rfl, -⟩
    · exact ⟨_, foot_step h hk hs ho⟩
    · exact ⟨full, .plain (by simp) (by simp)⟩
  next => exact hv.elim
end
end Lachesis.MoeGemmSecond
