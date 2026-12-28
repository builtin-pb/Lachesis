import Kernels.GemmFp4.Host
import Proofs.Kit.Warp.Order
import Kernels.GemmFp4.OutputUnit

/-! # A paired instruction cannot corrupt a parameter or a warp meeting

The argument of Gemm.BuildFoot, including the two-block copies of the scale factors.
It applies to instructions reached after a failure too. -/

namespace Lachesis.GemmFp4
open Front Flow
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {ev : Env Reg Loc} {s z : State} {i : Instr Reg} {r : StepOut Loc}

private theorem names (h : d = text.program) : (d.V.vars.map (·.name)).Nodup := by
  subst d
  decide +kernel

private theorem pair_eq (h : d = text.program) : ((k.prog d).env t).pair = some (pairOf k.clusters t.1) := by
  subst d
  rfl

theorem pool_eq (h : d = text.program) : ((k.prog d).env t).alloc = some (.alloc (evenCta k.clusters t.1) 2) := by
  subst d
  rfl

private theorem tmem_cell {t : Thread k} {al A : Nat} {l : Loc} (h : ((k.prog d).env t).locate (.sp .tmem) al A = some l) : ∃ r q, l = .cell t.1 r q := by
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) al _ = _ at h
  simp only [Vars.locateIn] at h
  split at h <;> cases h
  exact ⟨_, _, rfl⟩


private def Writable (d : KDecoded) (t : Thread k) (s : State) (l : Loc) : Prop :=
  d.V.spaceOf l ≠ .param ∧ (d.V.spaceOf l = .global → Contract k d →
    ∀ rs, Run ((k.prog d).env t) ((k.prog d).env t).start rs s →
    ∃ j < (written k d).2, k.allocLoc 1 ((written k d).1 + j) = some l)

/-- On this text, no shared write and no allocation. -/
def mute : Instr Nat → Bool
  | .st .. | .stmatrix .. | .mbInit .. | .arrive .. | .commit .. | .alloc .. | .cpBulk .cluster .. | .cpBulk (.sp .shared) .. => false
  | _ => true

def manages : Instr Reg → Bool
  | .alloc .. | .dealloc .. | .relinquish => true
  | _ => false

/-- The only lines that can use a named barrier, the handoff byte or a shared write. -/
def Marked (d : KDecoded) (s : State) (wr : Bool) : Loc → Prop
  | .alloc .. => ∃ g i, d.body[s.pc]? = some (g,i) ∧ manages i
  | .cround .. => ∃ g i, d.body[s.pc]? = some (g,i) ∧ (i matches .cluArrive .. | .cluWait)
  | .bar .. => ∃ g b n f, d.body[s.pc]? = some (g,.bar b n f)
  | .hand .. => ∃ g a n, d.body[s.pc]? = some (g,.alloc a n)
  | .byte _ (some (_,none)) _ => wr = true → ∃ g i, d.body[s.pc]? = some (g,i) ∧ mute i = false
  | _ => True

private def Lies (d : KDecoded) (t : Thread k) (s : State) (wr : Bool) (l : Loc) : Prop :=
  (∀ c w μ m, l ≠ .meet c w μ m) ∧ (wr = true → Writable d t s l) ∧ Marked d s wr l

private theorem Lies.other {wr : Bool} {l : Loc} (h : ∀ v p b, l ≠ .byte v p b) (ha : ∀ a b, l ≠ .heap a b) (hm : ∀ c w μ m, l ≠ .meet c w μ m) (mark : Marked d s wr l) :
    Lies d t s wr l := by
  refine ⟨hm,fun _ => ?_,mark⟩
  cases l <;> first | exact (h _ _ _ rfl).elim | exact (ha _ _ rfl).elim | simp [Writable, Vars.spaceOf]

private theorem Lies.cell {wr : Bool} {c a b : Nat} : Lies d t s wr (.cell c a b) := .other nofun nofun nofun trivial

/-- The windows of the text's own writes. -/
private def low (i : Instr Reg) : Win → Bool
  | .sp .shared | .cluster => !mute i
  | .sp .tmem => true
  | _ => false
/-- Restrict the instruction's environment to the address windows and
barrier words it can use. Unused total functions point at an unmarked
word. The step is unchanged by this restriction (`step_cut`). -/
private def cut (env : Env Reg Loc) (i : Instr Reg) : Env Reg Loc :=
  { env with pair := none, alloc := none, bar := fun _ => .wg 0 0
             round := if i matches .cluArrive .. | .cluWait then env.round else fun _ => .wg 0 0
             locate := fun w al n => if low i w then env.locate w al n else none }

/-- The lines whose accesses, whatever they are, lie in those windows, in the thread's own block or by the cluster's window. -/
private def easy : Instr Reg → Bool
  | .st .weak (.sp .shared) .. | .stmatrix .. | .mbInit .. | .arrive _ (.sp .shared) .. | .arrive _ .cluster .. | .barWarp .. | .tcLd .. | .tcWait .. | .elect .. | .shfl .. | .fence ..
  | .createPolicy .. | .unpack .. | .policy .. | .mapa .. | .groupCommit .. | .asyncWait .. | .exit | .trap | .alu .. | .bra .. | .cluArrive .. | .cluWait => true
  | _ => false

set_option maxHeartbeats 1000000 in
private theorem step_cut (hi : easy i = true) {told : Told} {pick : Pick} : Instr.step (cut ev i) s told pick i = Instr.step ev s told pick i := by
  cases i
  case st sem w _ _ _ =>
    rcases sem with _ | _ <;> cases w with
    | sp u => cases u <;> first | (cases hi; done) | rfl
    | _ => cases hi
  case arrive sem w _ _ _ _ =>
    cases w with
    | sp u => cases u <;> first | (cases hi; done) | rfl
    | _ => first | (cases hi; done) | rfl
  all_goals first | (cases hi; done) | rfl

private theorem locate_marked {w : Win} {al n : Nat} {l : Loc} {wr : Bool}
    (hl : ((k.prog d).env t).locate w al n = some l) (no : wr = false ∨ w = .sp .global) : Marked d s wr l := by
  have byte {v : String} {p o} (prop : p = none ∨ wr = false) : Marked d s wr (.byte v p o) := by
    rcases prop with rfl|rfl
    · trivial
    cases p with
    | none => trivial
    | some p => rcases p with ⟨c,_|_⟩ <;> simp [Marked]
  have var {c u n sp} (hv : (d.vars k.dyn).locate c u sp al n = some l)
      (no : wr = false ∨ sp = .global) : Marked d s wr l := by
    unfold Vars.locate at hv
    obtain ⟨v, mem, hv⟩ := List.exists_of_findSome?_eq_some hv
    have eq := beq_iff_eq.mp (List.mem_filter.mp mem).2
    rw [eq] at hv
    split at hv <;> cases hv
    exact byte (no.elim Or.inr (fun g => .inl (by rw [g])))
  have inner (hl : (d.vars k.dyn).locateIn k.clusters t.1 t.2 w al n = some l) : Marked d s wr l := by
    by_cases gen : w = .generic
    · subst w
      rw [Vars.locateIn_generic] at hl
      split_ifs at hl <;> exact var hl (.inl (no.resolve_right nofun))
    unfold Vars.locateIn at hl
    split at hl <;> (try split_ifs at hl) <;> first
      | exact absurd rfl gen
      | (apply var hl; exact no.imp_right (by simp))
      | (cases hl; trivial)
  change k.locate d t.1 t.2 w al n = some l at hl
  have alloc (ha : k.allocLoc al n = some l) : Marked d s wr l := by
    obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte ha
    trivial
  simp only [KLaunch.locate] at hl
  split at hl
  all_goals first | exact inner hl | (split at hl; cases hl; exact inner ‹_›; exact alloc hl)

private theorem locate_low {w : Win} {al n : Nat} {l : Loc} {g : Guard Reg} (line : d.body[s.pc]? = some (g,i)) (hw : low i w = true) (hl : ((k.prog d).env t).locate w al n = some l) (wr : Bool) : Lies d t s wr l := by
  have sh (can : (!mute i) = true) {c u n} (hl : (d.vars k.dyn).locate c u .shared al n = some l) : Lies d t s wr l := by
    unfold Vars.locate at hl
    obtain ⟨v, hv, hv'⟩ := List.exists_of_findSome?_eq_some hl
    have vs : v.space = .shared := beq_iff_eq.mp (List.mem_filter.mp hv).2
    rw [vs] at hv'
    split at hv' <;> cases hv'
    simp only [Lies, Writable, Vars.spaceOf,Marked]
    exact ⟨nofun,fun _ => ⟨by simp,fun g => by cases g⟩,fun _ => ⟨_,_,line,by simpa using can⟩⟩
  unfold low at hw
  split at hw
  · change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .shared) al n = some l at hl
    simp only [Vars.locateIn] at hl; split at hl
    · exact sh hw hl
    · cases hl
  · change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 .cluster al n = some l at hl
    simp only [Vars.locateIn] at hl; split at hl
    · exact sh hw hl
    · cases hl
  · change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) al n = some l at hl
    simp only [Vars.locateIn] at hl; split at hl
    · cases hl; exact .cell
    · cases hl
  · cases hw

private theorem bytes_low {w : Win} {al m n : Nat} {ls : List Loc} {g : Guard Reg} (line : d.body[s.pc]? = some (g,i)) (hw : low i w = true) (hl : ((k.prog d).env t).bytes w al m n = some ls) (wr : Bool) : ∀ l ∈ ls, Lies d t s wr l := fun l hm => by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨_, -, hl⟩ := hl
  obtain ⟨_, -, hl⟩ := mapM_mem hl l hm
  exact locate_low line hw hl wr
private theorem read_low {w : Win} {al n : Nat} {l : Loc} (hl : ((k.prog d).env t).locate w al n = some l) : Lies d t s false l := ⟨(Warp.locate_np (d := d) (ℓ := k) t hl).1, nofun,locate_marked hl (.inl rfl)⟩
private theorem bytes_read {w : Win} {al m n : Nat} {ls : List Loc} (hl : ((k.prog d).env t).bytes w al m n = some ls) : ∀ l ∈ ls, Lies d t s false l := fun l hm => by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨_, -, hl⟩ := hl
  obtain ⟨_, -, hl⟩ := mapM_mem hl l hm
  exact read_low hl

private theorem placed_low {g : Guard Reg} (line : d.body[s.pc]? = some (g,i)) (wr : Bool) (l : Loc) (hl : Warp.Placed (cut ((k.prog d).env t) i) i wr l) : Lies d t s wr l := by
  rcases hl with ⟨w, al, n, hl, -⟩ | ⟨b, rfl⟩ | ⟨m, rfl⟩ | hl | hl
  · change (if low i w then _ else _) = _ at hl
    split at hl
    · exact locate_low line ‹_› hl wr
    · cases hl
  · exact .other nofun nofun nofun trivial
  · unfold cut
    dsimp only
    split
    · exact .other nofun nofun nofun ⟨g,_,line,rfl⟩
    · exact .other nofun nofun nofun ⟨g,_,line,rfl⟩
    exact .other nofun nofun nofun trivial
  · cases hl
  · cases hl; exact .other nofun nofun nofun trivial

/-- The lines of the text by the way their accesses are seen to lie where they do. -/
private def form (d : KDecoded) : Instr Reg → Bool
  | .waitLoop .. | .bar _ _ .sync | .ld .. | .commit .. | .prefetchMap .. | .mma .. | .tcCp .. | .alloc .. | .dealloc .. | .relinquish
  | .cpBulk .cluster (.sp .global) .. | .cpBulk (.sp .shared) (.sp .global) .. => true
  | .cpBulk (.sp .global) (.sp .shared) dst _ (.tile [[_, _]]) none none false =>
    Exist.PlacedMaps.lit (mapRegs.lookup ·) dst == some (param d 10)
  | i => easy i

/-- What the other block's places are. -/
private theorem sides_low (h : d = text.program) {ss : List (Side Loc)} (hs : ((k.prog d).env t).sides = some ss) : ∀ c ∈ ss, ∀ r q l, c.tm (.cell t.1 r q) = some l → ∃ c', l = .cell c' r q := by
  unfold Env.sides at hs
  rw [pair_eq h] at hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
  obtain ⟨_,_,rfl⟩ := hs
  intro c hc
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc
  intro r q l hl
  simp only at hl; split at hl
  · cases hl; exact ⟨_, rfl⟩
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hl
    exact ⟨_,rfl⟩

/-- Every cell that an operation spans is a cell. -/
theorem span_low {P : Loc → Prop} (hc0 : ∀ c r q, P (.cell c r q)) (h : d = text.program) {ss : List (Side Loc)} (hs : ((k.prog d).env t).sides = some ss) {c : Side Loc} (hc : c ∈ ss) {ts : List Nat} {ls : (List Loc)}
    (hl : ((ts.mapM (((k.prog d).env t).locate (.sp .tmem) 1)).bind fun a => a.mapM c.tm) = some ls) : ∀ l ∈ ls, P l := fun l hm => by
  obtain ⟨as, h1, h2⟩ := Option.bind_eq_some_iff.1 hl
  obtain ⟨a, ha, h3⟩ := mapM_mem h2 l hm
  obtain ⟨n, -, h4⟩ := mapM_mem h1 a ha
  obtain ⟨r, q, rfl⟩ := tmem_cell h4
  obtain ⟨c', rfl⟩ := sides_low h hs c hc r q l h3
  exact hc0 _ _ _

private theorem mmaCells_low {P : Loc → Prop} (hc0 : ∀ c r q, P (.cell c r q)) (h : d = text.program) {ss : List (Side Loc)} (hs : ((k.prog d).env t).sides = some ss) {c : Side Loc} (hc : c ∈ ss) {x : Mma} {j i' : Nat} {ls : (List Loc)} (hl : ((k.prog d).env t).mmaCells x c.tm j i' = some ls) : ∀ l ∈ ls, P l := fun l hm => by
  unfold Env.mmaCells at hl
  obtain ⟨_, -, h1⟩ := mapM_mem hl l hm
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
  obtain ⟨a, h2, h3⟩ := h1
  obtain ⟨r, q, rfl⟩ := tmem_cell h2
  obtain ⟨c', rfl⟩ := sides_low h hs c hc r q l h3
  exact hc0 _ _ _

private theorem mmaReads_low {P : Loc → Prop} (hc0 : ∀ c r q, P (.cell c r q)) (hl0 : ∀ {w : Win} {al n : Nat} {l : Loc}, ((k.prog d).env t).locate w al n = some l → P l) (h : d = text.program) {ss : List (Side Loc)} (hs : ((k.prog d).env t).sides = some ss) {x : Mma} {j : Nat} {rs : List ((List Loc) × AsyncOperand)} (hm : ((k.prog d).env t).mmaReads x ss j = some rs) : ∀ p ∈ rs, ∀ l ∈ p.1, P l := by
  unfold Env.mmaReads at hm
  simp only [Option.bind_eq_bind] at hm
  obtain ⟨c, hc, hm⟩ := Option.bind_eq_some_iff.1 hm
  have hc := List.mem_of_getElem? hc
  have hsh : ∀ {c : Side Loc} {ds : Option (List Nat)} {fp : (List Loc)}, (ds.bind fun as => as.mapM fun a => (c.sh a).bind fun p => ((k.prog d).env t).locate p.1 1 p.2) = some fp → ∀ l ∈ fp, P l := by
    intro c ds fp h9 l hl
    obtain ⟨_, -, h9⟩ := Option.bind_eq_some_iff.1 h9
    obtain ⟨_, -, h9⟩ := mapM_mem h9 l hl
    obtain ⟨_, -, h9⟩ := Option.bind_eq_some_iff.1 h9
    exact hl0 h9
  have tm : ∀ {ts : List Nat} {fp : (List Loc)}, ((ts.mapM (((k.prog d).env t).locate (.sp .tmem) 1)).bind fun a => a.mapM c.tm) = some fp → ∀ l ∈ fp, P l := fun h' => span_low hc0 h hs hc h'
  have src : ∀ {c : Side Loc} {ds : Option Desc} {g : Desc → List Nat} {q : (List Loc) × AsyncOperand}, ((ds.bind fun dc => (g dc).mapM fun a => (c.sh a).bind fun p => ((k.prog d).env t).locate p.1 1 p.2).map (·, .src)) = some q → ∀ l ∈ q.1, P l := by
    intro c ds g q h9 l hl
    obtain ⟨sl, hsl, rfl⟩ := Option.map_eq_some_iff.1 h9
    obtain ⟨_, -, hsl⟩ := Option.bind_eq_some_iff.1 hsl
    obtain ⟨_, -, hsl⟩ := mapM_mem hsl l hl
    obtain ⟨_, -, hsl⟩ := Option.bind_eq_some_iff.1 hsl
    exact hl0 hsl
  have last : ∀ {as : (List Loc) × AsyncOperand} {bs cs : List ((List Loc) × AsyncOperand)}, (∀ l ∈ as.1, P l) → (∀ p ∈ bs, ∀ l ∈ p.1, P l) → (∀ p ∈ cs, ∀ l ∈ p.1, P l) →
      (match x.scales with
        | none => (some []).bind fun fs => some (as :: bs ++ cs ++ fs)
        | some s => (((List.range (x.m / ss.length)).map fun r => tmemAt s.a r (r / 32)).mapM (((k.prog d).env t).locate (.sp .tmem) 1)).bind (fun a => a.mapM c.tm) |>.bind fun a =>
            ((((List.range 4).flatMap fun p => (List.range x.n).map fun j => tmemAt s.b (32 * p + j % 32) (j / 32)).mapM (((k.prog d).env t).locate (.sp .tmem) 1)).bind fun a => a.mapM c.tm).bind fun b =>
              (some [(a, AsyncOperand.tmem), (b, .tmem)]).bind fun fs => some (as :: bs ++ cs ++ fs)) = some rs → ∀ p ∈ rs, ∀ l ∈ p.1, P l := by
    intro as bs cs ha hb hc' hm p hp l hl
    have key {fs : List ((List Loc) × AsyncOperand)} (hf : ∀ p ∈ fs, ∀ l ∈ p.1, P l) (e : some (as :: bs ++ cs ++ fs) = some rs) : P l := by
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
  have acc : ∀ {cs : List ((List Loc) × AsyncOperand)}, (((k.prog d).env t).mmaCells x c.tm ss.length j).map (fun ds => if ds.isEmpty then [] else [(ds, AsyncOperand.acc)]) = some cs → ∀ p ∈ cs, ∀ l ∈ p.1, P l := by
    intro cs h' p hp l hl
    obtain ⟨ds, hds, rfl⟩ := Option.map_eq_some_iff.1 h'
    split at hp
    · cases hp
    · obtain rfl := List.mem_singleton.1 hp; exact mmaCells_low hc0 h hs hc hds l hl
  split at hm <;> obtain ⟨as, has, hm⟩ := Option.bind_eq_some_iff.1 hm <;> obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.1 hm <;> split at hm <;> obtain ⟨cs, hcs, hm⟩ := Option.bind_eq_some_iff.1 hm
  · obtain ⟨sl, hsl, rfl⟩ := Option.map_eq_some_iff.1 has
    exact last (tm hsl) (fun p hp => let ⟨_, _, e⟩ := mapM_mem hbs p hp; src e) (acc hcs) hm
  · obtain ⟨sl, hsl, rfl⟩ := Option.map_eq_some_iff.1 has
    cases hcs
    exact last (tm hsl) (fun p hp => let ⟨_, _, e⟩ := mapM_mem hbs p hp; src e) (by simp) hm
  · exact last (src has) (fun p hp => let ⟨_, _, e⟩ := mapM_mem hbs p hp; src e) (acc hcs) hm
  · cases hcs
    exact last (src has) (fun p hp => let ⟨_, _, e⟩ := mapM_mem hbs p hp; src e) (by simp) hm

/-! ## Every line -/

private theorem foot_step (h : d = text.program) {g : Guard Reg} (line : d.body[s.pc]? = some (g,i)) {told : Told} {pick : Pick} (hk : form d i = true) (hs : Instr.step ((k.prog d).env t) s told pick i = some (r, z)) : Warp.Fp (Lies d t s) ((k.prog d).env t) s (i.maskAt ((k.prog d).env t) s) r := by
  by_cases he : easy i = true
  · rw [← step_cut he] at hs
    exact (Warp.instr_fp rfl hs).mono rfl rfl (placed_low line)
  have peer (man : manages i) {la : Loc} (hla : ((k.prog d).env t).alloc = some la) {b : Bool} {c : Cond} {w : Val} : ∀ st ∈ ((k.prog d).env t).peerWait la b c w, ∀ e ∈ st, Warp.Beside (Lies d t s) ((k.prog d).env t) s (i.maskAt ((k.prog d).env t) s) true true e := fun st hst e he => by
    rw [pool_eq h] at hla; cases hla
    unfold Env.peerWait at hst
    split at hst
    · obtain rfl := List.mem_singleton.1 hst
      obtain rfl := List.mem_singleton.1 he
      refine .inl fun l hl => ?_
      obtain rfl := List.mem_singleton.1 hl
      exact .other nofun nofun nofun ⟨_,_,line,man⟩
    · cases hst
  cases i <;> try first | (exact absurd rfl he) | (cases hk; done) | (exact absurd hk he)
  case bar b n f =>
    cases f <;> try contradiction
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
    obtain ⟨id,_,_,_,_,_,_,rfl,hs⟩ := hs
    refine Warp.meetStep_fp (fun st hst e he => ?_) hs
    simp only [barEvs, show (BarForm.sync (R := Reg) != .arrive) = true by rfl,ite_true,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hst
    rcases hst with rfl|rfl <;> obtain rfl := List.mem_singleton.mp he <;>
      exact .inl fun l hl => by obtain rfl := List.mem_singleton.mp hl; exact .other nofun nofun nofun ⟨_,_,_,_,line⟩
  case waitLoop =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,Prod.mk.injEq] at hs
    obtain ⟨_,_,l,hl,_,_,_,_,_,_,_,_,rfl,_⟩ := hs
    refine .plain (by simp) fun st hst e he => ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hst
    rcases hst with rfl|rfl <;> obtain rfl := List.mem_singleton.mp he <;> exact .inl (bytes_read hl)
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
    exact bytes_low line rfl hlb _ l hl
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
      exact mmaReads_low (fun _ _ _ => .cell) read_low h hss hrs _ (List.fst_mem_of_mem_zipIdx hm) l hl
    · split at hb
      · simp at hb
      · simp at hb; subst hb; exact mmaCells_low (fun _ _ _ => .cell) h hss (List.mem_of_getElem? hc) hds l hl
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
    · exact span_low (fun _ _ _ => .cell) h hss hc (Option.bind_eq_some_iff.2 ⟨sp, hsp, hcs⟩) l hl
  case alloc a n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨_, -, _, -, la, hla, _, -, fp, hfp, ss, hss, hs⟩ := hs
    rw [pool_eq h] at hla; cases hla
    have one {l : Loc} {b : Access Loc Empty .thread} {sy : Bool} (hb : b.fp = [l]) (hl : ∀ wr, Lies d t s wr l) : Warp.Beside (Lies d t s) ((k.prog d).env t) s full sy true (.acc b) := .inl fun l' h' => by rw [hb] at h'; obtain rfl := List.mem_singleton.1 h'; exact hl _
    have hand {o : Op Empty .thread} : ∀ st ∈ ((k.prog d).env t).pair.toList.map (fun p => [Ev.acc ⟨[p.hand], o⟩]), ∀ e ∈ st, Warp.Beside (Lies d t s) ((k.prog d).env t) s full true true e := fun st hst e he => by
      rw [pair_eq h] at hst
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at hst
      subst hst; obtain rfl := List.mem_singleton.1 he
      exact one rfl fun wr => .other nofun nofun nofun ⟨_,_,_,line⟩
    have again {b : Access Loc Empty .thread} (hb : b.fp = [((k.prog d).env t).meet full s.meets]) (ho : (∃ sm u, b.op = .rmw sm .rendezvousArrive none u) ∨ ∃ sm n v, b.op = .read sm (.wait (.reached n)) v) : ∀ e ∈ [Ev.acc b], Warp.Beside (Lies d t s) ((k.prog d).env t) s full true true e := fun e he => by
      obtain rfl := List.mem_singleton.1 he; exact .inr ⟨rfl, rfl, hb, ho⟩
    have mine {b : Access Loc Empty .thread} (hb : b.fp = fp) : ∀ e ∈ [Ev.acc b], Warp.Beside (Lies d t s) ((k.prog d).env t) s full true true e := fun e he => by
      obtain rfl := List.mem_singleton.1 he; exact .inl fun l hl => bytes_low line rfl hfp _ l (hb ▸ hl)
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
        exact one rfl fun wr => .other nofun nofun nofun ⟨_,_,line,rfl⟩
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
    refine Warp.tcStep_fp (fun rs hrs st hst e he => ?_) (peer rfl hla) hs
    rw [pool_eq h] at hla; cases hla
    obtain ⟨cs, hcs, hrs⟩ := Option.bind_eq_some_iff.1 hrs
    cases hrs
    obtain rfl := List.mem_singleton.1 hst
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine .inl fun l hl => ?_
      obtain rfl := List.mem_singleton.1 hl; exact .other nofun nofun nofun ⟨_,_,line,rfl⟩
    · refine .inl fun l hl => ?_
      obtain ⟨n, -, h4⟩ := mapM_mem hcs l hl
      obtain ⟨r, q, rfl⟩ := tmem_cell h4
      exact .cell
  case relinquish =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨la, hla, hs⟩ := hs
    refine Warp.tcStep_fp (fun rs hrs st hst e he => ?_) (peer rfl hla) hs
    rw [pool_eq h] at hla; cases hla
    cases hrs
    obtain rfl := List.mem_singleton.1 hst
    obtain rfl := List.mem_singleton.1 he
    refine .inl fun l hl => ?_
    obtain rfl := List.mem_singleton.1 hl
    exact .other nofun nofun nofun ⟨_,_,line,rfl⟩

  case cpBulk dw sw dst src sz mb cm g =>
    refine .plain (fun u hu b hb l hl => ?_) fun st hst e he => by
      obtain ⟨⟨rest, ho', hr⟩, -⟩ := cpBulk_own hs
      rw [ho'] at hst
      rcases List.mem_cons.1 hst with rfl | hst
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 he; trivial
      · rw [hr st hst] at he; obtain rfl := List.mem_singleton.1 he; trivial
    by_cases own : dw = .cluster ∨ dw = .sp .shared
    · obtain ⟨_, _, rfl, -, hm, -⟩ | ⟨_, _, rfl, hs⟩ | ⟨w, _, _, -, hw, hd⟩ := bulk_access hs hu hb
      · exact bytes_read hm l hl
      · obtain ⟨_, hn⟩ := hs l hl; exact read_low hn
      · have can : low (.cpBulk dw sw dst src sz mb cm g) w = true := by
          rcases own with rfl | rfl <;> rcases Warp.dests_win _ hw with e | e <;> dsimp only at e <;> subst e <;> rfl
        rcases hd with ⟨_, _, _, _, -, rfl, hm⟩ | ⟨hd, -⟩
        · exact bytes_low line can hm _ l hl
        · obtain ⟨_, _, -, hn⟩ := hd l hl; exact locate_low line can hn _
    · obtain ⟨rfl, rfl, cx, cy, rfl, rfl, rfl, rfl, key⟩ :
          dw = .sp .global ∧ sw = .sp .shared ∧ ∃ cx cy, sz = .tile [[cx, cy]] ∧ mb = none ∧ cm = none ∧ g = false ∧
            Exist.PlacedMaps.lit (mapRegs.lookup ·) dst = some (param d 10) := by
        unfold form at hk
        split at hk <;> simp_all [easy]
      have out := fun (wr : b.op.writes) (_ : d.V.spaceOf l = .global) (contract : Contract k d) rs
          (hr : Run ((k.prog d).env t) ((k.prog d).env t).start rs s) => output_unit h contract hr key hs hu hb wr hl
      obtain ⟨_, _, rfl, -, hm, -⟩ | ⟨_, _, rfl, srcs⟩ | ⟨w, _, _, nomask, hw, hd⟩ := bulk_access hs hu hb
      · exact bytes_read hm l hl
      · obtain ⟨_, hn⟩ := srcs l hl
        exact read_low hn
      · rcases hd with ⟨_, _, _, _, hnone, _⟩ | ⟨dest, -⟩
        · cases hnone
        obtain ⟨_, _, _, hn⟩ := dest l hl
        obtain ⟨nm,np⟩ := Warp.locate_np (d := d) (ℓ := k) t hn
        cases nomask
        obtain ⟨rfl,_⟩ := Prod.mk.inj (List.mem_singleton.mp hw)
        exact ⟨nm, (fun wr => ⟨np (names h) (by decide),out wr⟩),locate_marked hn (.inr rfl)⟩

private theorem foot (h : d = text.program) (hv : Valid ((k.prog d).env t) s r z) : ∃ μ, Warp.Fp (Lies d t s) ((k.prog d).env t) s μ r := by
  have kinds : d.body.all (fun gi => form d gi.2) = true := by subst d; decide +kernel
  unfold Valid at hv
  split at hv
  next g i hc =>
    have hk := List.all_eq_true.1 kinds (g, i) (List.mem_of_getElem? hc)
    rcases post_of_step hv with ⟨-, told, pick, hs⟩ | ⟨-, rfl, -⟩
    · exact ⟨_, foot_step h hc hk hs⟩
    · exact ⟨0, .plain (by simp) (by simp)⟩
  next => exact hv.elim

/-- Each record that a thread issues, whatever has failed, is a step's, but for a failure. -/
private theorem issued_shape (h : d = text.program) {rs : List (StepOut Loc)} (hL : Prog.Later ((k.prog d).env t) ((k.prog d).env t).start rs) {i : Nat} (hr : rs[i]? = some r) :
    (∃ q s μ, Warp.Fp (Lies d t s) ((k.prog d).env t) s μ q ∧ r.unit = q.unit ∧ ∀ {k' j : Nat} {e : Ev Loc}, e ≠ .fail → ((r.own[k']?).bind (·[j]?) = some e ↔ (q.own[k']?).bind (·[j]?) = some e)) ∨ r = .fail ⟨[], []⟩ :=
  (Warp.later_at hL hr).imp_left fun ⟨q, s, _, hv, hu, hq⟩ => let ⟨μ, hF⟩ := foot h hv; ⟨q, s, μ, hF, hu, hq⟩

theorem meet_apart (h : d = text.program) : Warp.Apart k d := fun _ _ hL _ _ hr =>
  (issued_shape h hL hr).imp_left fun ⟨q, s, μ, hF, hu, hq⟩ => ⟨q, s, μ, hF.mono rfl rfl fun _ _ h => h.1, hu, hq⟩

end

open Warp
variable {d : KDecoded} {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)}

/-- The paired-block case of Warp.step_writes and its application to the inputs. -/
private theorem covered (h : d = text.program)
    {t : Fin ℓ.nctas × Fin ℓ.nthreads} {s0 s1 : TState Reg}
    {r : StepOut Loc} (hv : Valid ((ℓ.prog d).env t) s0 r s1) :
    (∀ st ∈ r.own, ∀ b : Access Loc Empty .thread, .acc b ∈ st → ∀ l ∈ b.fp, (b.op.writes → Writable d t s0 l) ∧ Marked d s0 b.op.writes l) ∧
      ∀ us ∈ r.unit, ∀ b ∈ us, ∀ l ∈ b.fp, (b.op.writes → Writable d t s0 l) ∧ Marked d s0 b.op.writes l := by
  obtain ⟨μ, hu, pre, sync, post, he, hs, hpre, hpost⟩ := foot h hv
  have hb : ∀ {sy la : Bool} {b : Access Loc Empty .thread}, Beside (Lies d t s0) ((ℓ.prog d).env t) s0 μ sy la (.acc b) →
      ∀ l ∈ b.fp, (b.op.writes → Writable d t s0 l) ∧ Marked d s0 b.op.writes l := by
    rintro sy la b (hb | ⟨-, -, hfp, -⟩) l hl
    · exact (hb l hl).2
    · rw [hfp, List.mem_singleton] at hl; subst hl; simp [Writable, Vars.spaceOf, env_meet, Marked]
  refine ⟨fun st hst b hbs l hl => ?_, fun us hus b hb l hl =>
    (hu us hus b hb l hl).2⟩
  rw [he, List.mem_append, List.mem_append] at hst
  rcases hst with (hst | hst) | hst
  · exact hb (hpre st hst _ hbs) l hl
  · rcases hs with rfl | ⟨x, ord, told, rfl⟩
    · simp at hst
    · simp only [syncEvs, meetEv, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl <;> simp at hbs <;> subst hbs <;> simp at hl <;> subst hl <;>
        simp [Writable, Vars.spaceOf, env_meet, Marked]
  · exact hb (hpost st hst _ hbs) l hl

/-- The paired-block case of Warp.step_writes and its application to the inputs. -/
private theorem writable (h : d = text.program)
    {t : Fin ℓ.nctas × Fin ℓ.nthreads} {s0 s1 : TState Reg}
    {r : StepOut Loc} (hv : Valid ((ℓ.prog d).env t) s0 r s1) :
    (∀ st ∈ r.own, ∀ b : Access Loc Empty .thread, .acc b ∈ st → b.op.writes → ∀ l ∈ b.fp, Writable d t s0 l) ∧
      ∀ us ∈ r.unit, ∀ b ∈ us, b.op.writes → ∀ l ∈ b.fp, Writable d t s0 l := by
  have cov := covered h hv
  exact ⟨fun st hs b hb wr l hl => (cov.1 st hs b hb l hl).1 wr,
    fun u hu b hb wr l hl => (cov.2 u hu b hb l hl).1 wr⟩

/-- Which lines may issue each access. -/
theorem marked (h : d = text.program) {t : Thread ℓ} {s z : Flow.State} {r : StepOut Loc}
    (hv : Valid ((ℓ.prog d).env t) s r z) :
    (∀ st ∈ r.own, ∀ b : Access Loc Empty .thread, .acc b ∈ st → ∀ l ∈ b.fp, Marked d s b.op.writes l) ∧
      ∀ us ∈ r.unit, ∀ b ∈ us, ∀ l ∈ b.fp, Marked d s b.op.writes l := by
  have cov := covered h hv
  exact ⟨fun st hs b hb l hl => (cov.1 st hs b hb l hl).2,
    fun u hu b hb l hl => (cov.2 u hu b hb l hl).2⟩

/-- Follow either kind of write back to its record. In an issued history the record
may have acquired a failure. In an ordinary run the state is reachable as well. -/
private theorem source_of_write (h : d = text.program) {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (hx : (ℓ.prog d).ExecutesUpTo runs G) {w : E} {l : Loc} (hW : G.Writes w) (hin : G.In w l) {P : Prop}
    (source : ∀ (t : Thread ℓ) (n : Nat) (r : StepOut Loc), (runs t)[n]? = some r →
       (∃ q s z, Valid ((ℓ.prog d).env t) s q z ∧ r.unit = q.unit ∧
         (∀ {k j : Nat} {e : Ev Loc}, e ≠ .fail →
           ((r.own[k]?).bind (·[j]?) = some e ↔ (q.own[k]?).bind (·[j]?) = some e)) ∧
         (Writable d t s l → P)) ∨ r = .fail ⟨[], []⟩) :
    G.IsInit w ∨ P := by
  obtain ⟨name, -, -, hev, -⟩ := hx
  cases he : G.ev w with
  | init l' v => exact .inl ⟨l', v, he⟩
  | own t rr k x =>
    obtain ⟨n, j, rfl, -, hx'⟩ := Prog.own_name hev he
    obtain ⟨rec, hrec, hj⟩ := Option.bind_eq_some_iff.1 hx'
    cases x with
    | acc b =>
      obtain ⟨q, s0, s1, hv, -, hq, close⟩ | rfl := source t n rec hrec
      swap; · simp [fail_at] at hj
      obtain ⟨st, hst, hj⟩ := Option.bind_eq_some_iff.1 ((hq (by simp)).1 hj)
      simp only [Exec.Writes, Exec.acc?, he, Option.any_some, writes_mapR] at hW
      simp only [Exec.In, Exec.fp, he, Ev.fp] at hin
      exact .inr (close ((writable h hv).1 st (List.mem_of_getElem? hst) b (List.mem_of_getElem? hj) hW l hin))
    | _ => simp [Exec.Writes, Exec.acc?, he] at hW
  | unit i b =>
    obtain ⟨t, n, u, j, rec, b0, -, hrec, hb0, -, hb⟩ := Prog.unit_name hev he
    simp only [Access.mk.injEq] at hb
    simp only [Option.bind_eq_some_iff] at hb0
    obtain ⟨us, hus, hj⟩ := hb0
    obtain ⟨q, s0, s1, hv, hq, -, close⟩ | rfl := source t n rec hrec
    swap; · simp [StepOut.fail] at hus
    rw [hq] at hus
    simp only [Exec.Writes, Exec.acc?, he, Option.any_some] at hW
    simp only [Exec.In, Exec.fp, he] at hin
    rw [← writes_mapR name, hb.2, writes_mapR] at hW
    rw [hb.1] at hin
    exact .inr (close ((writable h hv).2 us (List.mem_of_getElem? hus) b0 (List.mem_of_getElem? hj) hW l hin))


/-- Every global write goes to the output, including in an incomplete run. -/
theorem confined (h : d = text.program) (c : Contract ℓ d) (hr : (ℓ.prog d).Runs runs)
    {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} (hx : (ℓ.prog d).Executes runs G)
    {w : E} {l : Loc} (wr : G.Writes w) (ordinary : ¬G.IsInit w) (inside : G.In w l) (space : G.space l = .global) :
    ∃ j < (written ℓ d).2, ℓ.allocLoc 1 ((written ℓ d).1 + j) = some l := by
  rw [hx.upTo.space] at space
  refine (source_of_write h hx.upTo wr inside ?_).resolve_left ordinary
  intro t n r read
  obtain ⟨_,run⟩ := hr.1 t
  obtain ⟨x,_⟩ := of_run run
  exact .inl ⟨_,_,_,x.step read,rfl,fun _ => .rfl, fun good =>
    good.2 space c _ (x.prior (List.getElem?_eq_some_iff.mp read).1.le)⟩

/-- **The `.param` premise**: in an admitted execution, of records issued past failed lines too (`Prog.Later`), a
`.param` load's read reads its bytes' initial values, the launch's argument (`KLaunch.init`): no instruction the front
end decodes writes a `.param` byte (`st.param` is not decoded, and a generic address names no parameter byte, D-PWIN). -/
private theorem from_argument (h : d = text.program)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
    (hx : (ℓ.prog d).ExecutesUpTo runs G) (hadm : G.Admitted) {e w : E} {l : Loc} (hp : G.space l = .param)
    (hw : G.rf w l e) : G.IsInit w := by
  obtain ⟨hW, -, hin, -⟩ := hadm.wf.rf_wf w l e hw
  rw [hx.space] at hp
  refine (source_of_write h hx hW hin (P := False) ?_).resolve_right id
  intro t n r read
  exact (later_at (hL t) read).imp_left fun ⟨q, s, z, v, hu, own⟩ =>
    ⟨q,s,z,v,hu,own,fun good => good.1 hp⟩

/-- **A `.param` load reads the launch's bytes** (`paramVal`), from `from_argument`, at every step of the runs. -/
theorem param_return (h : d = text.program) (hℓ : ℓ.Admits d)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t)) {E : Type}
    {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} (hx : (ℓ.prog d).ExecutesUpTo runs G)
    (hadm : G.Admitted) {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i : Nat} {s0 s1 : TState Reg} {r : StepOut Loc}
    (hri : (runs t)[i]? = some r) (hv : Valid ((ℓ.prog d).env t) s0 r s1)
    (covered : ∀ g sem k ds a, d.body[s0.pc]? = some (g, .ld sem (.sp .param) k ds a) →
      ∀ j fp sem' v, ownAt runs t i 0 j = some (.acc ⟨fp, .read sem' .ret v⟩) →
        ∃ e, G.ev e = .own t (t,i) 0 (.acc ⟨fp, .read sem' .ret v⟩)) :
    ParamOk (paramVal d ℓ) ((ℓ.prog d).env t) s0 r := by
  intro g sem k ds a hc hk j v ⟨fp, sem', hj⟩
  have hown : ownAt runs t i 0 j = some (.acc ⟨fp, .read sem' .ret v⟩) := by simpa [ownAt, hri] using hj
  obtain ⟨e, he⟩ := covered g sem k ds a hc j fp sem' v hown
  unfold Valid at hv
  rw [hc] at hv
  rcases post_of_step hv with ⟨-, told, pick, hs⟩ | ⟨-, rfl, -⟩
  swap
  · simp at hj
  simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨x, hx0, ls, hls, rfl, -⟩ := hs
  simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hj
  obtain ⟨⟨l, n⟩, hz, hlw⟩ := hj
  simp only [Ev.acc.injEq, Access.mk.injEq, Op.read.injEq] at hlw
  obtain ⟨rfl, -, -, hv'⟩ := hlw
  rw [List.getElem?_zipIdx, Option.map_eq_some_iff] at hz
  obtain ⟨_, hz, e⟩ := hz
  cases e
  -- the element's bytes: `Env.elems`' `j`th, each a `.param` byte (`env_locate_param`)
  have hfp : (List.range k).mapM (fun b => paramLoc d ℓ (x + j * k + b)) = some l := by
    simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at hls
    obtain ⟨-, -, hls⟩ := hls
    have h1 := mapM_getElem hls j
    rw [hz] at h1
    have hj' : j < ds.length := by
      by_contra hh
      rw [List.getElem?_eq_none (by simpa using hh)] at h1
      cases h1
    rw [List.getElem?_range hj'] at h1
    simpa [paramLoc, env_locate_param] using h1.symm
  have hlen : l.length = k := by simpa using mapM_length hfp
  have hbyte : ∀ y ∈ l, ∃ v ∈ d.params, ∃ b, y = .byte v.name none b := by
    intro y hy
    obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 hy
    have h1 := mapM_getElem hfp b
    rw [hb] at h1
    obtain ⟨b', -, hb'⟩ := Option.bind_eq_some_iff.1 h1.symm
    exact paramLoc_byte hb'
  have honly : ∀ w y, G.rf w y e → G.IsInit w := by
    intro w y hrf
    have hin := (hadm.wf.rf_wf w y e hrf).2.2.2
    simp only [Exec.In, Exec.fp, he, Ev.fp] at hin
    obtain ⟨v, hv, b, rfl⟩ := hbyte y hin
    exact from_argument h hL hx hadm (by rw [hx.space]; exact param_space hv b) hrf
  have hnum : ∀ y ∈ l.map (ℓ.init d), ∃ x < 256, y = .num x := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    obtain ⟨v, hv, b, rfl⟩ := hbyte z hz
    exact param_init hℓ hv b
  obtain ⟨y, rfl, hy⟩ := load_of_inits hx hadm he (a := paramVal d ℓ k x j)
    (fun b z hb => by
      have h1 := bytesNum_byte hnum b (ℓ.init d z) (by simp [List.getElem?_map, hb])
      simpa [paramVal, hfp] using h1) honly
  have hlt : paramVal d ℓ k x j < 256 ^ k := by
    have h1 := bytesNum_lt hnum
    simpa [paramVal, hfp, hlen] using h1
  refine ⟨x, y, hx0, rfl, ?_⟩
  rw [hlen, Nat.mod_eq_of_lt hlt] at hy
  rw [show (2 : Nat) ^ (8 * k) = 256 ^ k by rw [pow_mul]; rfl, hy]

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.meet_apart
#print axioms Lachesis.GemmFp4.confined
