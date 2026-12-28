import Kernels.MegaMoe.Host
import Proofs.Kit.Warp.Footprint

/-! # Where a step's accesses lie, for blocks in asksPair

`Proofs/Kit/Warp/Footprint` says it of kernels whose blocks are alone. A paired allocation, a free, a product and a copy into Tensor Memory reach the other block's cells and the pair's words too. `footprint` says it for these lines and any class of places that holds what the line names; the files that follow take the places but a barrier's word, but a round's, but an allocator's, but the hand-over's. -/

namespace Lachesis.MegaMoe
open Front Warp

variable {k : KLaunch} {d : KDecoded} {C : Call} {t : Thread k} {s z : TState Reg} {r : StepOut Loc} {i : Instr Reg}

/-- A place that an address names. -/
def Addressed : Loc → Prop | .byte .. | .heap .. | .cell .. => True | _ => False

theorem locate_addressed {w : Win} {al n : Nat} {l : Loc} (h : (env k d t).locate w al n = some l) : Addressed l := by
  have hv : ∀ {c u sp al n l}, (d.vars k.dyn).locate c u sp al n = some l → Addressed l := fun {c u sp al n l} h => by
    unfold Vars.locate at h
    obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some h
    split at hx
    · cases hx; trivial
    · cases hx
  have ha : ∀ {al n l}, k.allocLoc al n = some l → Addressed l := fun {al n l} h => by
    unfold KLaunch.allocLoc at h
    split at h
    · obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some h
      simp only at hx
      split at hx <;> cases hx; trivial
    · cases h
  have hi : ∀ {l}, (d.vars k.dyn).locateIn k.clusters t.1 t.2 w al n = some l → Addressed l := fun {l} h => by
    unfold Vars.locateIn at h
    split at h
    · simp only at h
      split at h
      · exact hv h
      · split at h
        · exact hv h
        · exact hv h
    · split at h
      · exact hv h
      · cases h
    · split at h
      · cases h; trivial
      · cases h
    · exact hv h
    · split at h
      · exact hv h
      · cases h
  change k.locate d t.1 t.2 w al n = _ at h
  unfold KLaunch.locate at h
  simp only at h
  split at h
  · split at h
    · rename_i h2; cases h; exact hi h2
    · exact ha h
  · split at h
    · rename_i h2; cases h; exact hi h2
    · exact ha h
  · exact hi h

/-- **A class of places** that holds what thread `t` can name in the windows `V`, among them its block's and its pair's, and with a cell the other block's. -/
structure Shut (V : Win → Bool) (k : KLaunch) (d : KDecoded) (t : Thread k) (P : Loc → Prop) : Prop where
  loc : ∀ {w al n l}, V w = true → (env k d t).locate w al n = some l → P l
  sh : V (.sp .shared) = true := by rfl
  clu : V .cluster = true := by rfl
  tm : V (.sp .tmem) = true := by rfl
  peer : ∀ {l l'}, (pairOf k.clusters t.1).peer l = some l' → P l → P l'

/-- A class that holds all that addresses name. -/
theorem Shut.all {P : Loc → Prop} (h : ∀ l, Addressed l → P l) (t : Thread k) : Shut (fun _ => true) k d t P where
  loc _ hl := h _ (locate_addressed hl)
  peer {l l'} hl _ := by
    cases l <;> simp [pairOf] at hl
    obtain ⟨_, -, rfl⟩ := hl; exact h _ trivial

/-- The lines that ask whether blocks are in asksPair. -/
def asksPair : Instr Reg → Bool | .alloc .. | .dealloc .. | .mma .. | .tcCp .. | .relinquish => true | _ => false
/-- The lines at the allocators' word. -/
def takes : Instr Reg → Bool | .alloc .. | .dealloc .. | .relinquish => true | _ => false
/-- The line at the byte of the hand-over. -/
def grants : Instr Reg → Bool | .alloc .. => true | _ => false

/-- The environment of a block alone, that names places in the windows `V` only, and others for the keepers' words. -/
abbrev cut (V : Win → Bool) (ev : Env Reg Loc) (b : BarId → Loc) (m : Nat → Loc) (a w : Option Loc) : Env Reg Loc :=
  { ev with pair := none, bar := b, round := m, alloc := a, wg := w, locate := fun w al n => bif V w then ev.locate w al n else none }

/-- A loop's body reads of the environment only what an operand is. -/
theorem closeBody_val {e e' : Env Reg Loc} (h : TState.val e' = TState.val e) : ∀ (b : LoopBody Reg) (ws : List Reg), closeBody e' s ws b = closeBody e s ws b
  | [], _ => rfl
  | (o, x, srcs) :: b, ws => by simp only [closeBody, h, closeBody_val h b]
theorem spin_cut {V : Win → Bool} {ev : Env Reg Loc} {b : BarId → Loc} {m : Nat → Loc} {q w : Option Loc} {sem : Strength Rd} {sp : Win} {n : Nat} {x : Reg} {a : Src Reg} {body : LoopBody Reg} {p : Reg} {pos : Bool} (hV : V sp = true) {told : Told} {pick : Pick} :
    Instr.step (cut V ev b m q w) s told pick (.spin sem sp n x a body p pos) = Instr.step ev s told pick (.spin sem sp n x a body p pos) := by
  have h : TState.val (cut V ev b m q w) = TState.val ev := by funext s a; cases a <;> rfl
  have hb : ∀ x, (cut V ev b m q w).bytes sp n n x = ev.bytes sp n n x := fun x => by simp only [Env.bytes, hV, cond_true]
  simp only [Instr.step, Cond.loop, iter, closeBody_val h, h, hb]
theorem casSpin_cut {ev : Env Reg Loc} {b : BarId → Loc} {m : Nat → Loc} {q w : Option Loc} {sem : Strength (Rd × Wr)} {sp : Win} {n : Nat} {x : Reg} {a : Src Reg} {ys : List (Src Reg)} {body : LoopBody Reg} {p : Reg} {pos : Bool} {told : Told} {pick : Pick} :
    Instr.step (cut (fun _ => true) ev b m q w) s told pick (.casSpin sem sp n x a ys body p pos) = Instr.step ev s told pick (.casSpin sem sp n x a ys body p pos) := by
  have h : TState.val (cut (fun _ => true) ev b m q w) = TState.val ev := by funext s a; cases a <;> rfl
  have hb : ∀ x, (cut (fun _ => true) ev b m q w).bytes sp n n x = ev.bytes sp n n x := fun x => rfl
  simp only [Instr.step, Cond.loop, iter, closeBody_val h, h, hb]

/-- The lines at a named barrier, at a pair's barrier, and at the word of the register pools. -/
def barI : Instr Reg → Bool | .bar .. => true | _ => false
def cluI : Instr Reg → Bool | .cluArrive _ | .cluWait => true | _ => false
def wgI : Instr Reg → Bool | .setmaxnreg .. => true | _ => false

theorem cut_step {ev : Env Reg Loc} {b : BarId → Loc} {m : Nat → Loc} {q w : Option Loc} (hp : asksPair i = false) (hb : barI i = true → b = ev.bar) (hm : cluI i = true → m = ev.round) (hw : wgI i = true → w = ev.wg) {told : Told} {pick : Pick} :
    Instr.step (cut (fun _ => true) ev b m q w) s told pick i = Instr.step ev s told pick i := by
  cases i
  case alloc | dealloc | mma | tcCp | relinquish => cases hp
  case bar => obtain rfl := hb rfl; rfl
  case cluArrive | cluWait => obtain rfl := hm rfl; rfl
  case setmaxnreg => obtain rfl := hw rfl; rfl
  case waitLoop => simp only [Instr.step]; rfl
  case spin => exact spin_cut rfl
  case casSpin => exact casSpin_cut
  all_goals rfl

/-- A valid step does nothing, where the line's guard is off, or what its line says. -/
theorem step_of_valid (h : Setup k d C) {g : Guard Reg} (hl : line s.pc = (g, i)) (hv : Valid (env k d t) s r z) : r = ⟨[], []⟩ ∨ ∃ told pick, Instr.step (env k d t) s told pick i = some (r, z) := by
  unfold Valid at hv
  split at hv
  case h_2 => cases hv
  rename_i g' i' hc
  rw [h.codeEq] at hc
  obtain ⟨_, hc⟩ := List.getElem?_eq_some_iff.1 hc
  rw [List.getElem_map, List.getElem_range, hl] at hc
  cases hc
  obtain ⟨told, pick, hst⟩ := hv
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
  obtain ⟨q, -, hst⟩ := hst
  cases q with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    exact .inl hst.1.symm
  | true => exact .inr ⟨told, pick, by simpa only [↓reduceIte] using hst⟩

theorem bytes_in {V : Win → Bool} {P : Loc → Prop} (hP : ∀ {w al n l}, V w = true → (env k d t).locate w al n = some l → P l) {w : Win} (hw : V w = true) {al m n : Nat} {ls : List Loc} (h : (env k d t).bytes w al m n = some ls) : ∀ l ∈ ls, P l := fun l hl => by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  obtain ⟨_, -, hj⟩ := mapM_mem h l hl
  exact hP hw hj

section
variable {V : Win → Bool} {P : Loc → Prop} (hP : Shut V k d t P)
include hP

theorem Shut.bytes {w : Win} (hw : V w = true) {al m n : Nat} {ls : List Loc} (h : (env k d t).bytes w al m n = some ls) : ∀ l ∈ ls, P l := bytes_in hP.loc hw h

theorem Shut.side (h : Setup k d C) {ss : List (Lachesis.Side Loc)} (hs : (env k d t).sides = some ss) {c : Lachesis.Side Loc} (hc : c ∈ ss) : (∀ l l', c.tm l = some l' → P l → P l') ∧ ∀ a p, c.sh a = some p → V p.1 = true := by
  unfold Env.sides at hs
  rw [show (env k d t).pair = some (pairOf k.clusters t.1) by change (if d.paired then some (pairOf k.clusters t.1.val) else none) = _; rw [h.dec.paired]; rfl] at hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
  obtain ⟨rk, -, rfl⟩ := hs
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
  refine ⟨fun l l' hl hn => ?_, fun a p hp => ?_⟩
  · rcases hc with rfl | rfl <;> simp only at hl <;> split at hl
    all_goals first | (cases hl; exact hn) | exact hP.peer hl hn
  · rcases hc with rfl | rfl <;> (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hp; exact hP.clu)

theorem Shut.span {a m c : Nat} {ls : List Loc} (h : (env k d t).span a m c = some ls) : ∀ l ∈ ls, P l := by
  intro l hl
  obtain ⟨_, -, hj⟩ := mapM_mem h l hl
  exact hP.loc hP.tm hj

theorem Shut.tms (h : Setup k d C) {ss : List (Lachesis.Side Loc)} (hs : (env k d t).sides = some ss) {c : Lachesis.Side Loc} (hc : c ∈ ss) {ls ls' : List Loc} (hl : ∀ l ∈ ls, P l) (hm : ls.mapM c.tm = some ls') : ∀ l ∈ ls', P l := by
  intro l hl'
  obtain ⟨l0, h0, he⟩ := mapM_mem hm l hl'
  exact (hP.side h hs hc).1 _ _ he (hl _ h0)

theorem Shut.cells {ts : List Nat} {ls : List Loc} (h : ts.mapM ((env k d t).locate (.sp .tmem) 1) = some ls) : ∀ l ∈ ls, P l := by
  intro l hl
  obtain ⟨_, -, hj⟩ := mapM_mem h l hl
  exact hP.loc hP.tm hj

theorem Shut.mmaCells (h : Setup k d C) {ss : List (Lachesis.Side Loc)} (hs : (env k d t).sides = some ss) {c : Lachesis.Side Loc} (hc : c ∈ ss) {x : Mma} {a b : Nat} {ds : List Loc} (hm : (env k d t).mmaCells x c.tm a b = some ds) : ∀ l ∈ ds, P l := by
  intro l hl
  unfold Env.mmaCells at hm
  obtain ⟨_, -, he⟩ := mapM_mem hm l hl
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  obtain ⟨l0, h0, he⟩ := he
  exact (hP.side h hs hc).1 _ _ he (hP.loc hP.tm h0)

theorem Shut.mmaReads (h : Setup k d C) {ss : List (Lachesis.Side Loc)} (hs : (env k d t).sides = some ss) {x : Mma} {b : Nat} {rs : List (List Loc × AsyncOperand)} (hm : (env k d t).mmaReads x ss b = some rs) : ∀ p ∈ rs, ∀ l ∈ p.1, P l := by
  unfold Env.mmaReads at hm
  simp only [Option.bind_eq_bind] at hm
  obtain ⟨c, hc, hm⟩ := Option.bind_eq_some_iff.1 hm
  have hc := List.mem_of_getElem? hc
  have sh : ∀ {c : Lachesis.Side Loc} (_ : c ∈ ss) {D : Option Desc} {g : Desc → List Nat} {fp : List Loc}, (D.bind fun dc => (g dc).mapM fun a => (c.sh a).bind fun p => (env k d t).locate p.1 1 p.2) = some fp → ∀ l ∈ fp, P l := by
    intro c hc' D g fp h' l hl
    obtain ⟨_, -, h'⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨_, -, h'⟩ := mapM_mem h' l hl
    obtain ⟨p, h1, h'⟩ := Option.bind_eq_some_iff.1 h'
    exact hP.loc ((hP.side h hs hc').2 _ _ h1) h'
  intro p hp l hl
  split at hm
  all_goals
    obtain ⟨as, has, hm⟩ := Option.bind_eq_some_iff.1 hm
    obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.1 hm
    split at hm
  all_goals
    obtain ⟨cs, hcs, hm⟩ := Option.bind_eq_some_iff.1 hm
    obtain ⟨fs, hfs, hm⟩ : ∃ fs, (∀ q ∈ fs, ∀ l ∈ q.1, P l) ∧ some (as :: bs ++ cs ++ fs) = some rs := by
      split at hm
      · exact ⟨[], by simp, by simpa using hm⟩
      · obtain ⟨fa, hfa, hm⟩ := Option.bind_eq_some_iff.1 hm
        obtain ⟨fb, hfb, hm⟩ := Option.bind_eq_some_iff.1 hm
        refine ⟨_, ?_, by simpa only [Option.pure_def, Option.bind_some] using hm⟩
        obtain ⟨_, a1, a2⟩ := Option.bind_eq_some_iff.1 hfa
        obtain ⟨_, b1, b2⟩ := Option.bind_eq_some_iff.1 hfb
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
        rintro q (rfl | rfl)
        exacts [hP.tms h hs hc (hP.cells a1) a2, hP.tms h hs hc (hP.cells b1) b2]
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
         exact hP.tms h hs hc (hP.cells hsp) hsl l hl)
      | (simp only [Option.map_eq_some_iff] at has
         obtain ⟨fp, hfp, rfl⟩ := has
         exact sh hc hfp l hl)
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨c', hc', hpc⟩ := mapM_mem hbs p hp
      simp only [Option.map_eq_some_iff] at hpc
      obtain ⟨fp, hfp, rfl⟩ := hpc
      exact sh hc' hfp l hl
    · first
      | (simp only [Option.map_eq_some_iff] at hcs
         obtain ⟨ds, hds, rfl⟩ := hcs
         split at hp
         · cases hp
         · rw [List.mem_singleton] at hp; subst hp
           exact hP.mmaCells h hs hc hds l hl)
      | (simp only [Option.pure_def, Option.some.injEq] at hcs; subst hcs; cases hp)

/-- **Where a step's events lie**: in a class that holds what thread `t` names, and the pair's words if the line is at them; for a line that asks nothing of a pair, whatever the words are that it does not touch. -/
theorem footprint (h : Setup k d C) {g : Guard Reg} (hl : line s.pc = (g, i)) (ha : takes i = true → P (.alloc (ld t.1) 2)) (hh : grants i = true → P (.hand (ld t.1)))
    {b : BarId → Loc} {m : Nat → Loc} {a w : Option Loc} (hb : ∀ x, P (b x)) (hm : ∀ x, P (m x)) (ha' : ∀ l, a = some l → P l) (hw : ∀ l, w = some l → P l)
    (hi : asksPair i = false → ∀ told pick, Instr.step (cut V (env k d t) b m a w) s told pick i = Instr.step (env k d t) s told pick i)
    (hv : Valid (env k d t) s r z) : Warp.Fp (fun _ l => P l) (env k d t) s (i.maskAt (env k d t) s) r := by
  rcases step_of_valid h hl hv with rfl | ⟨told, pick, hst⟩
  · exact Fp.plain (by simp) (by simp)
  by_cases hp : asksPair i = false
  · rw [← hi hp] at hst
    refine (Warp.instr_fp (env := cut V (env k d t) b m a w) rfl hst).mono (env' := env k d t) rfl rfl fun _ l hl => ?_
    rcases hl with ⟨v, _, _, hl, -⟩ | ⟨b, rfl⟩ | ⟨m', rfl⟩ | hl | hl
    · cases hv : V v with
      | false => simp [hv] at hl
      | true => simp only [hv, Bool.cond_true] at hl; exact hP.loc hv hl
    · exact hb _
    · exact hm _
    · exact ha' _ hl
    · exact hw _ hl
  have one : ∀ {x : Loc}, P x → ∀ l ∈ [x], P l := fun h1 l h2 => by rw [List.mem_singleton] at h2; exact h2 ▸ h1
  have word : takes i = true → ∀ {la}, (env k d t).alloc = some la → P la := fun h1 la h2 => by rw [h.alloc_word t h2]; exact ha h1
  cases i <;> simp only [asksPair, not_true_eq_false, Bool.true_eq_false, not_false_eq_true] at hp
  case mma =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨x, -, ss, hs, _, -, f, -, us, hu, rfl, -⟩ := hst
    refine Fp.plain (fun u hu' b hb l hl => ?_) (fun st hst e he => ?_)
    · obtain ⟨j, -, hj⟩ := mapM_mem hu u hu'
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at hj
      obtain ⟨rs, hrs, c, hc, ds, hds, rfl⟩ := hj
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨⟨⟨fp, op⟩, j⟩, hm, rfl⟩ := List.mem_map.1 hb
        exact hP.mmaReads h hs hrs _ (List.fst_mem_of_mem_zipIdx hm) l hl
      · split at hb
        · cases hb
        · rw [List.mem_singleton] at hb; subst hb
          exact hP.mmaCells h hs (List.mem_of_getElem? hc) hds l hl
    · rw [List.mem_singleton] at hst; subst hst
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 he; trivial
  case tcCp =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨_, -, _, -, _, -, _, -, ss, hs, us, hu, rfl, -⟩ := hst
    refine Fp.plain (fun u hu' b hb l hl => ?_) (fun st hst e he => ?_)
    · obtain ⟨⟨⟨c, q⟩, j⟩, hm, hj⟩ := mapM_mem hu u hu'
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Option.map_eq_some_iff] at hj
      obtain ⟨ls, ⟨lss, hls, rfl⟩, cs0, h1, cs, h2, rfl⟩ := hj
      have hc : c ∈ ss := by
        have := List.fst_mem_of_mem_zipIdx hm
        simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at this
        obtain ⟨c', hc', _, -, rfl, -⟩ := this; exact hc'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · obtain ⟨fp, hfp, hl⟩ := List.mem_flatten.1 hl
        obtain ⟨_, -, h3⟩ := mapM_mem hls fp hfp
        simp only [Option.bind_eq_some_iff] at h3
        obtain ⟨p, h4, h3⟩ := h3
        exact hP.bytes ((hP.side h hs hc).2 _ _ h4) h3 l hl
      · exact hP.tms h hs hc (hP.cells h1) h2 l hl
    · rw [List.mem_singleton] at hst; subst hst
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 he; trivial
  case alloc a n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    obtain ⟨_, -, _, -, la, hla, _, -, ld, hld, ss, hs, hst⟩ := hst
    have hand : ∀ p, (env k d t).pair = some p → P p.hand := fun p hp => by
      rw [show (env k d t).pair = some (pairOf k.clusters t.1) by change (if d.paired then some (pairOf k.clusters t.1.val) else none) = _; rw [h.dec.paired]; rfl] at hp
      cases hp; change P (.hand (evenCta k.clusters t.1.val)); rw [h.even (h.cta t)]; exact hh rfl
    refine Warp.tcStep_fp (fun rs hrs st hst e he => ?_) (fun st hst e he => ?_) hst
    · split at hrs
      · simp only [Option.pure_def, Option.some.injEq] at hrs
        subst hrs
        simp only [List.mem_append, List.mem_map, Option.mem_toList, List.mem_singleton] at hst
        rcases hst with (((⟨p, hp, rfl⟩ | rfl) | ⟨p, hp, rfl⟩) | rfl) <;> rw [List.mem_singleton] at he <;> subst he
        exacts [.inl (one (hand p hp)), .inl (hP.bytes hP.sh hld), .inl (one (hand p hp)), .inr ⟨rfl, rfl, rfl, .inl ⟨_, _, rfl⟩⟩]
      · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrs
        obtain ⟨_, -, cs, hcs, rfl⟩ := hrs
        simp only [List.mem_append, List.mem_map, Option.mem_toList, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with ((((((rfl | rfl) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | rfl) | hst) | rfl)
        · rw [List.mem_singleton] at he; subst he; exact .inl (one (word rfl hla))
        · rw [List.mem_singleton] at he; subst he
          refine .inl fun l hl => ?_
          obtain ⟨row, hrow, hlr⟩ := List.mem_flatten.1 hl
          obtain ⟨c, hc, hrw⟩ := mapM_mem hcs row hrow
          obtain ⟨sp, hsp, hrw⟩ := Option.bind_eq_some_iff.1 hrw
          exact hP.tms h hs hc (hP.span hsp) hrw l hlr
        · rw [List.mem_singleton] at he; subst he; exact .inl (one (hand p hp))
        · rw [List.mem_singleton] at he; subst he; exact .inl (one (hand p hp))
        · rw [List.mem_singleton] at he; subst he; exact .inl (hP.bytes hP.sh hld)
        · split at hst
          · cases hst
          · simp only [List.mem_map, Option.mem_toList] at hst
            obtain ⟨p, hp, rfl⟩ := hst
            rw [List.mem_singleton] at he; subst he; exact .inl (one (hand p hp))
        · rw [List.mem_singleton] at he; subst he; exact .inr ⟨rfl, rfl, rfl, .inl ⟨_, _, rfl⟩⟩
    · rw [List.mem_singleton] at hst; subst hst
      rw [List.mem_singleton] at he; subst he
      exact .inr ⟨rfl, rfl, rfl, .inr ⟨_, _, _, rfl⟩⟩
  case dealloc a n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    obtain ⟨_, -, _, -, _, -, la, hla, hst⟩ := hst
    refine Warp.tcStep_fp (fun rs hrs st hst e he => ?_) (fun st hst e he => ?_) hst
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrs
      obtain ⟨cs, hcs, rfl⟩ := hrs
      rw [List.mem_singleton] at hst; subst hst
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      exacts [.inl (one (word rfl hla)), .inl (hP.span hcs)]
    · unfold Env.peerWait at hst
      split at hst
      · rw [List.mem_singleton] at hst; subst hst
        rw [List.mem_singleton] at he; subst he
        exact .inl (one (word rfl hla))
      · cases hst
  case relinquish =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    obtain ⟨la, hla, hst⟩ := hst
    refine Warp.tcStep_fp (fun rs hrs st hst e he => ?_) (fun st hst e he => ?_) hst
    · cases hrs
      rw [List.mem_singleton] at hst; subst hst
      rw [List.mem_singleton] at he; subst he
      exact .inl (one (word rfl hla))
    · unfold Env.peerWait at hst
      split at hst
      · rw [List.mem_singleton] at hst; subst hst
        rw [List.mem_singleton] at he; subst he
        exact .inl (one (word rfl hla))
      · cases hst
end

/-- **The same for a class that holds all that addresses name**: the line's own words are to be in it. -/
theorem foot_of {P : Loc → Prop} (h : Setup k d C) {g : Guard Reg} (hl : line s.pc = (g, i)) (hN : ∀ l, Addressed l → P l) (hb : barI i = true → ∀ x, P ((env k d t).bar x)) (hm : cluI i = true → ∀ x, P ((env k d t).round x)) (hw : wgI i = true → P (.wg t.1 (t.2 / 128)))
    (ha : takes i = true → P (.alloc (ld t.1) 2)) (hh : grants i = true → P (.hand (ld t.1))) (hv : Valid (env k d t) s r z) : Warp.Fp (fun _ l => P l) (env k d t) s (i.maskAt (env k d t) s) r :=
  have h0 : P (.heap 0 0) := hN _ trivial
  footprint (.all hN t) h hl ha hh (b := bif barI i then (env k d t).bar else fun _ => .heap 0 0) (m := bif cluI i then (env k d t).round else fun _ => .heap 0 0) (a := none) (w := bif wgI i then (env k d t).wg else none)
    (fun x => by cases e : barI i <;> [exact h0; exact hb e x]) (fun x => by cases e : cluI i <;> [exact h0; exact hm e x]) nofun
    (fun l hl => by cases e : wgI i <;> rw [e] at hl <;> cases hl; exact hw e) (fun hp _ _ => cut_step hp (fun e => by rw [e]; rfl) (fun e => by rw [e]; rfl) fun e => by rw [e]; rfl) hv

/-- **Each access is at the step's meeting, of mask `μ`, or in the class.** -/
def Lies (env : Env Reg Loc) (s : TState Reg) (μ : Nat) (P : Loc → Prop) (r : StepOut Loc) : Prop :=
  (∀ us ∈ r.unit, ∀ b ∈ us, ∀ l ∈ b.fp, P l) ∧ ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → b.fp = [env.meet μ s.meets] ∨ ∀ l ∈ b.fp, P l

theorem _root_.Lachesis.Warp.Fp.lies {ev : Env Reg Loc} {μ : Nat} {P : Loc → Prop} (h : Warp.Fp (fun _ l => P l) ev s μ r) : Lies ev s μ P r := by
  obtain ⟨hu, pre, sync, post, he, hs, h1, h2⟩ := h
  have key : ∀ {sy la b}, Beside (fun _ l => P l) ev s μ sy la (.acc b) → b.fp = [ev.meet μ s.meets] ∨ ∀ l ∈ b.fp, P l := fun h => h.elim .inr fun h => .inl h.2.2.1
  refine ⟨hu, fun st hst b hb => ?_⟩
  rw [he] at hst
  rcases List.mem_append.1 hst with hst | hst
  · rcases List.mem_append.1 hst with hst | hst
    · exact key (h1 st hst _ hb)
    · rcases hs with rfl | ⟨x, ord, told, rfl⟩
      · cases hst
      · simp only [syncEvs, List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false, meetEv, reduceCtorEq, false_or, Ev.acc.injEq] at hb <;> subst hb <;> exact .inl rfl
  · exact key (h2 st hst _ hb)
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.footprint
