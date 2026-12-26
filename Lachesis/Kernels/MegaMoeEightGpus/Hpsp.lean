import Kernels.MegaMoeEightGpus.Keep
import Kernels.MegaMoeEightGpus.Tap
import Kernels.MegaMoeEightGpus.OrderTouch
import Kernels.MegaMoeEightGpus.Give

/-!
# Where a line touches global memory

A line without a window of global memory does the same where there is none (`blindG`), so it touches none (`far_foot`). The others name what they touch: a load, store or update by its operand (`gtaps`), a bulk copy by the bytes that it copies (`copy_heap`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

set_option maxRecDepth 100000

/-- A byte of an allocation of the launch, as it names it. -/
def Hp (k : Job) (l : Loc) : Prop := ∃ i b, l = k.own (.heap i b)
def glob : Win → Bool | .sp .global | .generic => true | _ => false

/-- The surroundings without global memory. -/
abbrev blindG {R L : Type} (ev : Env R L) : Env R L := { ev with locate := fun w al n => bif glob w then none else ev.locate w al n, multi := [] }
/-- The lines without a window of it. -/
def farG : Instr Nat → Bool
  | .ld _ sp .. | .st _ sp .. | .atom _ sp .. | .red _ sp .. | .arrive _ sp .. => !glob sp
  | .alu .. | .approx .. | .unpack .. | .policy .. | .bra .. | .fence .. | .mbInit .. | .waitLoop .. | .stAsync .. | .bar .. | .cluArrive .. | .cluWait | .barWarp .. | .shfl .. | .vote .. | .redux .. | .elect .. | .mapa .. | .groupCommit .. | .asyncWait .. | .tcWait .. | .setmaxnreg | .exit | .trap | .stmatrix .. | .alloc .. | .dealloc .. | .commit .. | .tcCp .. | .mma .. | .tcLd _ false .. => true
  | _ => false
/-- A line that names a place of global memory by an operand. -/
def tapG : Instr Nat → Bool | .ld _ sp .. | .st _ sp .. | .atom _ sp .. | .red _ sp .. | .spin _ sp .. => glob sp | _ => false
/-- A hint, which touches nothing. -/
def hintG : Instr Nat → Bool | .prefetchMap _ => true | _ => false
def copyG : Instr Nat → Bool | .cpBulk _ _ _ _ _ _ none false => true | _ => false
/-- **Each line is of one of these kinds.** -/
theorem kindsG : ((List.range len).all fun p => farG (line p).2 || tapG (line p).2 || hintG (line p).2 || copyG (line p).2) = true := by decide +kernel

/-- The blocks that an operation of the tensor cores spans are reached through shared memory. -/
theorem sides_glob {ev : Env Nat Loc} {ss : List (Lachesis.Side Loc)} (h : ev.sides = some ss) : ∀ c ∈ ss, ∀ a p, c.sh a = some p → glob p.1 = false := fun c hc a p hp => by
  unfold Env.sides at h
  split at h
  · cases h; rw [List.mem_singleton] at hc; subst hc; cases hp; rfl
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, -, rfl⟩ := h
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hp
    rfl
theorem sides_far {ev : Env Nat Loc} {ss : List (Lachesis.Side Loc)} (h : ev.sides = some ss) : ∀ c ∈ ss, (fun a => (c.sh a).bind fun p => (blindG ev).locate p.1 1 p.2) = fun a => (c.sh a).bind fun p => ev.locate p.1 1 p.2 := by
  intro c hc
  have key := sides_glob h c hc
  funext a
  cases h1 : c.sh a with
  | none => rfl
  | some p => simp only [Option.bind_some, key a p h1, Bool.cond_false]
theorem mapM_same {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, List.mapM_cons, h a (.head _), mapM_same fun b hb => h b (.tail _ hb)]
theorem reads_far {ev : Env Nat Loc} {ss : List (Lachesis.Side Loc)} (h : ev.sides = some ss) (x : Mma) (q : Nat) : (blindG ev).mmaReads x ss q = ev.mmaReads x ss q := by
  have H := sides_far h
  unfold Env.mmaReads
  cases hq : ss[q]? with
  | none => rfl
  | some c =>
    have hc := H c (List.mem_of_getElem? hq)
    simp only [Option.bind_eq_bind, Option.bind_some] at hc ⊢
    have hb : ∀ (g : Lachesis.Side Loc → Desc → List Nat) (D : Option Desc), ss.mapM (fun c => (D.bind fun dc => (g c dc).mapM fun a => (c.sh a).bind fun p => (blindG ev).locate p.1 1 p.2).map (·, AsyncOperand.src)) = ss.mapM fun c => (D.bind fun dc => (g c dc).mapM fun a => (c.sh a).bind fun p => ev.locate p.1 1 p.2).map (·, AsyncOperand.src) := fun g D =>
      mapM_same fun c hc => by rw [H c hc]
    rw [hb, hc]
    rfl

theorem blindG_step {ev : Env Nat Loc} {s : State} {i : Instr Nat} (h : farG i = true) {told : Told} {pick : Pick} : i.step (blindG ev) s told pick = i.step ev s told pick := by
  cases i
  case ld sem sp n ds a | st sem sp n a xs | atom sem sp n o x a xs | red sem sp n m o a xs | arrive sem sp x a n tx =>
    rcases sp with _ | sp | _
    · cases h
    · cases sp <;> first | rfl | (cases h)
    · rfl
  case mma kd d o a aT b i ms sc en =>
    simp only [Instr.step, show (blindG ev).sides = ev.sides from rfl]
    refine congrArg _ (funext fun x => ?_)
    cases hs : ev.sides with
    | none => rfl
    | some ss => simp only [Option.bind_eq_bind, Option.bind_some, reads_far hs]; rfl
  case tcCp sh d o sd =>
    simp only [Instr.step, show (blindG ev).sides = ev.sides from rfl]
    cases hs : ev.sides with
    | none => rfl
    | some ss =>
      have hb : ∀ c ∈ ss, ∀ x, (c.sh x).bind (fun p => (blindG ev).bytes p.1 4 4 p.2) = (c.sh x).bind fun p => ev.bytes p.1 4 4 p.2 := fun c hc x => by
        cases h1 : c.sh x with
        | none => rfl
        | some p =>
          simp only [Option.bind_some, Env.bytes]
          simp only [sides_glob hs c hc x p h1, Bool.cond_false]
      refine congrArg _ (funext fun v => congrArg _ (funext fun q => congrArg _ (funext fun dc => congrArg _ (funext fun _ => ?_))))
      simp only [Option.bind_eq_bind, Option.bind_some]
      refine congrArg (fun z => Option.bind z _) (mapM_same fun x hx => ?_)
      obtain ⟨⟨c, q'⟩, u⟩ := x
      have hc : c ∈ ss := by
        have := List.fst_mem_of_mem_zipIdx hx
        simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at this
        obtain ⟨c', hc', _, -, rfl, -⟩ := this; exact hc'
      refine congrArg (fun z => Option.bind z _) (congrArg _ (mapM_same fun y _ => ?_))
      exact hb c hc _
  case commit mb cm =>
    simp only [Instr.step]
    refine congrArg _ (funext fun v => congrArg _ (funext fun cv => ?_))
    have hd : (blindG ev).dests .cluster cv = ev.dests .cluster cv := by cases cv <;> rfl
    rw [hd]
    refine congrArg _ (funext fun _ => congrArg (fun z => Option.bind z _) (mapM_same fun x hx => ?_))
    obtain ⟨⟨dw, ad⟩, u⟩ := x
    obtain rfl : dw = .cluster := by
      have := List.fst_mem_of_mem_zipIdx hx
      cases cv <;> simp [Env.dests] at this
      · exact this.1
      · obtain ⟨_, -, h, -⟩ := this; exact h.symm
    rfl
  all_goals first | (cases h; done) | skip
  all_goals rfl

variable {k : Job} {C : Calls} {t : Thread k}

theorem locateIn_far {V : Vars} {K : Clusters} {c u : Nat} {w : Win} {al n : Nat} {i b : Nat} : V.locateIn K c u w al n ≠ some (.heap i b) := fun h => locateIn_byte h i b rfl
/-- A window that names a byte of an allocation is one of global memory, and the address is the allocation's. -/
theorem locate_heap {w : Win} {al n i b : Nat} (h : (env k t).locate w al n = some (k.own (.heap i b))) : glob w = true ∧ k.ℓ.allocLoc al n = some (.heap i b) := by
  rw [env_locate] at h
  obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 h
  obtain rfl : p = .heap i b := (Prod.mk.inj e).2
  have hp : k.ℓ.locate k.g.d t.1 t.2 w al n = some (.heap i b) := hp
  unfold KLaunch.locate at hp
  split at hp
  · dsimp only at hp
    split at hp
    · rename_i h1; cases hp; exact absurd h1 locateIn_far
    · exact ⟨rfl, hp⟩
  · dsimp only at hp
    split at hp
    · rename_i h1; cases hp; exact absurd h1 locateIn_far
    · exact ⟨rfl, hp⟩
  · exact absurd hp locateIn_far

/-- Without global memory, a thread names none of it. -/
theorem blindG_within : Within (blindG (env k t)) (¬Hp k ·) where
  locate {w al n l} hl := by
    rintro ⟨i, b, rfl⟩
    dsimp only at hl
    cases hw : glob w with
    | true => rw [hw] at hl; cases hl
    | false => rw [hw] at hl; have := (locate_heap hl).1; rw [hw] at this; cases this
  multi _ hf := nomatch hf
  bar b := by rintro ⟨_, _, e⟩; have : (env k t).bar b = _ := e; rw [env_bar] at this; cases this
  round b := by rintro ⟨_, _, e⟩; have : (env k t).round b = _ := e; rw [env_round] at this; cases this
  meet m n := by rintro ⟨_, _, e⟩; have : (env k t).meet m n = _ := e; rw [env_meet] at this; cases this
  alloc l h := by
    rintro ⟨_, _, rfl⟩
    have h : (env k t).alloc = _ := h
    rw [env_alloc] at h
    obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 h
    have : some (if k.g.d.paired then Front.Loc.alloc (evenCta k.ℓ.clusters t.1) 2 else .alloc t.1 1) = some p := hp
    cases this
    split at e <;> cases e
  wg l h := by rintro ⟨_, _, rfl⟩; have h : (env k t).wg = _ := h; rw [env_wg] at h; cases h
  hand p h := by
    have h : (env k t).pair = some p := h
    rw [env_pair] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    have : (if k.g.d.paired then some (pairOf k.ℓ.clusters t.1) else none) = some p := hp
    split at this <;> cases this
    rintro ⟨_, _, e⟩; cases e
  peer p h l l' hl := by
    have h : (env k t).pair = some p := h
    rw [env_pair] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    have : (if k.g.d.paired then some (pairOf k.ℓ.clusters t.1) else none) = some p := hp
    split at this <;> cases this
    rintro ⟨_, _, rfl⟩
    dsimp only at hl
    split at hl
    · obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.1 hl
      cases e
      cases hl : l.2 <;> rw [hl] at hq <;> simp [pairOf] at hq
    · cases hl

/-- **A line without a window of global memory touches none.** -/
theorem far_foot {ρ : Valuation} {s z : State} {r : Rec} (N : Nx (env k t) ρ s r z) (hv : Valid (env k t) s r z) (h : farG (line s.pc).2 = true) : AllIn (¬Hp k ·) r := by
  refine foot (ev := blindG (env k t)) (A := (¬Hp k ·)) (s := s) (z := z) blindG_within ?_
  have hf := N.fetch
  generalize line s.pc = l at hf h
  obtain ⟨g, i⟩ := l
  unfold Valid at hv ⊢
  rw [hf] at hv
  rw [show (blindG (env k t)).code[s.pc]? = some (g, i) from hf]
  obtain ⟨told, pick, hv⟩ := hv
  refine ⟨told, pick, ?_⟩
  unfold step at hv ⊢
  rw [show g.eval (blindG (env k t)) s = g.eval (env k t) s from rfl, blindG_step h]
  exact hv

/-- Lines that write there by an operand. -/
def gwr : Instr Nat → Bool | .st _ sp .. | .atom _ sp .. | .red _ sp .. => glob sp | _ => false
theorem taps_there : ((List.range len).all fun p => !tapG (line p).2 || (line p).1.isNone && !(gtaps (line p).2).isEmpty) = true := by decide +kernel

theorem bytes_heap {w : Win} {n v : Nat} {ls : List Loc} (h : (env k t).bytes w n n v = some ls) {a x : Nat} (hl : k.own (.heap a x) ∈ ls) : ∃ j < n, k.ℓ.allocLoc 1 (v + j) = some (.heap a x) := by
  obtain ⟨j, h1, h2⟩ := mem_bytes h hl
  exact ⟨j, h1, (locate_heap h2).2⟩
theorem elems_heap {w : Win} {n m v : Nat} {ls : List (List Loc)} {fp : List Loc} (h : (env k t).elems w n m v = some ls) (hf : fp ∈ ls) {a x : Nat} (hl : k.own (.heap a x) ∈ fp) : ∃ j < n * m, k.ℓ.allocLoc 1 (v + j) = some (.heap a x) := by
  obtain ⟨j, h1, h2⟩ := mem_elems h hf hl
  exact ⟨j, h1, (locate_heap h2).2⟩

/-- **What a line touches by an operand** lies there; it starts no copy. -/
theorem tap_heap {ρ : Valuation} {s z : State} {r : Rec} (N : Nx (env k t) ρ s r z) (hv : Valid (env k t) s r z) (h : tapG (line s.pc).2 = true) : r.unit = [] ∧ ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → ∀ a x, k.own (.heap a x) ∈ b.fp →
    (b.op.writes = true → gwr (line s.pc).2 = true) ∧ ∃ y ∈ gtaps (line s.pc).2, ∃ v j, s.val (env k t) y.1 = some v ∧ j < y.2 ∧ k.ℓ.allocLoc 1 (v + j) = some (.heap a x) := by
  have ht := List.all_eq_true.1 taps_there _ (List.mem_range.2 N.lt)
  rw [h, Bool.not_true, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none] at ht
  obtain ⟨hg, ht⟩ := ht
  obtain ⟨g, i, hl⟩ : ∃ g i, line s.pc = (g, i) := ⟨_, _, rfl⟩
  rw [hl] at h ht hg ⊢
  dsimp only at h ht hg ⊢
  subst hg
  obtain ⟨told, pick, hv⟩ := N.step_of hl hv
  cases i with
  | ld sem sp n ds a =>
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, rfl, -⟩ := hv
    refine ⟨rfl, fun st hst b hb a' x hm => ?_⟩
    simp only [List.mem_singleton] at hst; subst hst
    obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6
    refine ⟨fun h => (by cases h), ?_⟩
    obtain ⟨j, h4, h5⟩ := elems_heap h1 (List.fst_mem_of_mem_zipIdx h5) hm
    rcases sp with _ | sp | _
    · exact ⟨_, List.mem_singleton.2 rfl, v, j, hv1, h4, h5⟩
    · cases sp <;> first | cases h; done | exact ⟨_, List.mem_singleton.2 rfl, v, j, hv1, h4, h5⟩
    · cases h
  | st sem sp n a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, ys, -, rfl, -⟩ := hv
    refine ⟨rfl, fun st hst b hb a' x hm => ?_⟩
    simp only [List.mem_singleton] at hst; subst hst
    obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6
    refine ⟨fun _ => h, ?_⟩
    obtain ⟨j, h4, h5⟩ := elems_heap h1 (List.of_mem_zip h5).1 hm
    rcases sp with _ | sp | _
    · exact ⟨_, List.mem_singleton.2 rfl, v, j, hv1, h4, h5⟩
    · cases sp <;> first | cases h; done | exact ⟨_, List.mem_singleton.2 rfl, v, j, hv1, h4, h5⟩
    · cases h
  | atom sem sp n o0 x a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, ys, -, _, -, rfl, -⟩ := hv
    refine ⟨rfl, fun st hst b hb a' x hm => ?_⟩
    simp only [List.mem_singleton] at hst; subst hst
    simp only [List.mem_singleton, Ev.acc.injEq] at hb; subst hb
    refine ⟨fun _ => h, ?_⟩
    obtain ⟨j, h4, h5⟩ := bytes_heap h1 hm
    rcases sp with _ | sp | _
    · cases ht
    · cases sp <;> first | cases h; done | exact ⟨_, List.mem_singleton.2 rfl, v, j, hv1, h4, h5⟩
    · cases h
  | red sem sp n m o0 a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, ys, -, _, -, rfl, -⟩ := hv
    refine ⟨rfl, fun st hst b hb a' x hm => ?_⟩
    simp only [List.mem_singleton] at hst; subst hst
    obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6
    refine ⟨fun _ => h, ?_⟩
    obtain ⟨j, h4, h5⟩ := elems_heap h1 (List.fst_mem_of_mem_zipIdx h5) hm
    rcases sp with _ | sp | _
    · cases ht
    · cases sp <;> first | cases h; done | exact ⟨_, List.mem_singleton.2 rfl, v, j, hv1, h4, h5⟩
    · cases h
  | spin sem sp n x a body p pos =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, hv1, ls, h1, _, -, _, -, rfl, -⟩ := hv
    refine ⟨rfl, fun st hst b hb a' x hm => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    have : b.fp = ls ∧ b.op.writes = false := by rcases hst with rfl | rfl <;> simp only [List.mem_singleton, Ev.acc.injEq] at hb <;> subst hb <;> exact ⟨rfl, rfl⟩
    refine ⟨fun h => (by rw [this.2] at h; cases h), ?_⟩
    rw [this.1] at hm
    obtain ⟨j, h4, h5⟩ := bytes_heap h1 hm
    rcases sp with _ | sp | _
    · cases ht
    · cases sp <;> first | cases h; done | exact ⟨_, List.mem_singleton.2 rfl, v, j, hv1, h4, h5⟩
    · cases h
  | _ => cases h

/-- **What a bulk copy touches of global memory**: bytes that it writes or reads, a barrier's, or a tile's map that lies in memory. -/
theorem copy_heap {ρ : Valuation} {s z : State} {r : Rec} (N : Nx (env k t) ρ s r z) (hv : Valid (env k t) s r z) {g : Guard Nat} {dw sw : Win} {dst src : Src Nat} {sz : Span Nat} {mb : Option (Src Nat)} (hl : line s.pc = (g, .cpBulk dw sw dst src sz mb none false)) :
    (∀ st ∈ r.own, ∀ b, Ev.acc b ∉ st) ∧ ∀ un ∈ r.unit, ∀ b ∈ un, ∀ a x, k.own (.heap a x) ∈ b.fp → ∃ vd vs, s.val (env k t) dst = some vd ∧ s.val (env k t) src = some vs ∧
      ((env k t).tmap (if sw = .sp .global then vs else vd) = none ∧ b.op.writes = false ∧ (∃ j < 128, k.ℓ.allocLoc 1 ((if sw = .sp .global then vs else vd) + j) = some (.heap a x)) ∨
        ∃ M ps, (env k t).copies s dw sw vd vs M sz = some ps ∧ (M = (env k t).tmap (if sw = .sp .global then vs else vd) ∨ (env k t).tmap (if sw = .sp .global then vs else vd) = none ∧ ∃ l, (env k t).bytes (.sp .global) 128 128 (if sw = .sp .global then vs else vd) = some l) ∧
          (b.op.writes = true ∧ glob dw = true ∧ ((∃ p ∈ ps, k.ℓ.allocLoc 1 p.2 = some (.heap a x)) ∨ mb ≠ none) ∨ b.op.writes = false ∧ glob sw = true ∧ ∃ p ∈ ps, ∃ q, p.1 = some q ∧ k.ℓ.allocLoc 1 q = some (.heap a x))) := by
  have h0 := List.all_eq_true.1 guarded s.pc (List.mem_range.2 N.lt)
  rw [hl] at h0
  obtain rfl : g = none := by cases g with | none => rfl | some _ => cases h0
  clear h0
  obtain ⟨told, pick, h1⟩ := N.step_of hl hv
  simp only [Instr.step] at h1
  replace h1 := Option.bind_eq_some_iff.1 h1; obtain ⟨vd, hvd, h1⟩ := h1
  replace h1 := Option.bind_eq_some_iff.1 h1; obtain ⟨vs, hvs, h1⟩ := h1
  replace h1 := Option.bind_eq_some_iff.1 h1; obtain ⟨vm, hvm, h1⟩ := h1
  replace h1 := Option.bind_eq_some_iff.1 h1; obtain ⟨_, -, h1⟩ := h1
  replace h1 := Option.bind_eq_some_iff.1 h1; obtain ⟨_, -, h1⟩ := h1
  replace h1 := Option.bind_eq_some_iff.1 h1; obtain ⟨_, -, h1⟩ := h1
  replace h1 := Option.bind_eq_some_iff.1 h1; obtain ⟨lm, hlm, h1⟩ := h1
  replace h1 := Option.bind_eq_some_iff.1 h1; obtain ⟨cm, hcm, h1⟩ := h1
  obtain rfl : none = cm := Option.some.inj hcm
  clear hcm
  replace h1 := Option.bind_eq_some_iff.1 h1; obtain ⟨_, -, h1⟩ := h1
  have h1 := (Prod.mk.inj (Option.some.inj h1)).1
  obtain ⟨A, hA⟩ : ∃ A, A = if sw = .sp .global then vs else vd := ⟨_, rfl⟩
  rw [← hA] at h1 hlm
  have hown : ∀ st ∈ r.own, ∀ b, Ev.acc b ∉ st := by
    have h2 := ite_cases h1
    rcases h2 with h2 | h2 <;> rw [← h2]
    · simp only [List.mem_singleton]; rintro st rfl b hb; obtain ⟨_, -, h⟩ := List.mem_map.1 hb; cases h
    · simp only [StepOut.fail, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro st (rfl | rfl) b hb
      · obtain ⟨_, -, h⟩ := List.mem_map.1 hb; cases h
      · simp at hb
  refine ⟨hown, fun un h2 b h3 a x hm => ⟨vd, vs, hvd, hvs, ?_⟩⟩
  rw [← hA]
  clear hA
  obtain ⟨M, hM⟩ : ∃ M : Option Tmap, M = (if lm.isSome then (match told.unit 0 0 with | .num n => (env k t).mapOf n | _ => none) else (env k t).tmap A) := ⟨_, rfl⟩
  have hlm' : (lm = none ∧ M = (env k t).tmap A) ∨ (env k t).tmap A = none ∧ ∃ l, lm = some l ∧ (env k t).bytes (.sp .global) 128 128 A = some l := by
    have hs : ∀ {p : Prop} [Decidable p] {x y : Option (Option (List Loc))}, (if p then x else y) = some lm → p ∧ x = some lm ∨ y = some lm := fun {p _ x y} h => by
      split at h
      · exact .inl ⟨‹_›, h⟩
      · exact .inr h
    rcases hs hlm with ⟨h4, h5⟩ | h5
    · rw [Bool.and_eq_true] at h4
      obtain ⟨l, h5, h6⟩ := Option.map_eq_some_iff.1 h5
      exact .inr ⟨by simpa using h4.2, l, h6.symm, h5⟩
    · obtain rfl : none = lm := Option.some.inj h5
      exact .inl ⟨rfl, hM⟩
  have hM' : M = (env k t).tmap A ∨ (env k t).tmap A = none ∧ ∃ l, (env k t).bytes (.sp .global) 128 128 A = some l := by
    rcases hlm' with ⟨-, h⟩ | ⟨h, l, -, h'⟩ <;> [exact .inl h; exact .inr ⟨h, l, h'⟩]
  have feeds : ∀ b ∈ lm.toList.map fun l => (⟨l, .read .weak (.feed (.map A)) (told.unit 0 0)⟩ : Access Loc Nat .unit), k.own (.heap a x) ∈ b.fp → (env k t).tmap A = none ∧ b.op.writes = false ∧ ∃ j < 128, k.ℓ.allocLoc 1 (A + j) = some (.heap a x) := fun b hb hl => by
    obtain ⟨l, h4, rfl⟩ := List.mem_map.1 hb
    rcases hlm' with ⟨rfl, -⟩ | ⟨h5, l', rfl, h6⟩
    · cases h4
    · obtain rfl : l' = l := by simpa [eq_comm] using h4
      exact ⟨h5, rfl, bytes_heap h6 hl⟩
  have h1u := ite_unit h1
  have hu : ∃ X, r.unit = Option.getD X (((env k t).dests dw none).map fun _ => lm.toList.map fun l => (⟨l, .read .weak (.feed (.map A)) (told.unit 0 0)⟩ : Access Loc Nat .unit)) ∧
      ∀ us, X = some us → ∀ un ∈ us, ∀ b ∈ un, k.own (.heap a x) ∈ b.fp → b ∈ (lm.toList.map fun l => (⟨l, .read .weak (.feed (.map A)) (told.unit 0 0)⟩ : Access Loc Nat .unit)) ∨
        ∃ ps, (env k t).copies s dw sw vd vs M sz = some ps ∧ (b.op.writes = true ∧ glob dw = true ∧ ((∃ p ∈ ps, k.ℓ.allocLoc 1 p.2 = some (.heap a x)) ∨ mb ≠ none) ∨ b.op.writes = false ∧ glob sw = true ∧ ∃ p ∈ ps, ∃ q, p.1 = some q ∧ k.ℓ.allocLoc 1 q = some (.heap a x)) := by
    refine ⟨_, h1u.symm, fun us hus un hun b hb hl => ?_⟩
    replace hus := Option.bind_eq_some_iff.1 hus; obtain ⟨ps, hps, hus⟩ := hus
    have hps : (env k t).copies s dw sw vd vs M sz = some ps := by rw [hM]; exact hps
    replace hus := Option.bind_eq_some_iff.1 hus; obtain ⟨ls, hls, hus⟩ := hus
    simp only [Env.dests, List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil] at hus
    replace hus := Option.bind_eq_some_iff.1 hus; obtain ⟨u, hu, hus⟩ := hus
    replace hus := Option.bind_eq_some_iff.1 hus; obtain ⟨_, hn, hus⟩ := hus
    cases hn; cases hus
    obtain rfl := List.mem_singleton.1 hun
    replace hu := Option.bind_eq_some_iff.1 hu; obtain ⟨ld, h7, hu⟩ := hu
    replace hu := Option.bind_eq_some_iff.1 hu; obtain ⟨lf, h8, hu⟩ := hu
    replace hu := Option.bind_eq_some_iff.1 hu; obtain ⟨sg, h9, hu⟩ := hu
    cases hu
    have loc : ∀ {ps' : List (Option Nat × Nat)} {ls : List Loc}, (∀ p ∈ ps', p ∈ ps) → (ps'.mapM fun p => (some p.2 >>= fun a => (env k t).locate dw 1 a)) = some ls → k.own (.heap a x) ∈ ls → glob dw = true ∧ ∃ p ∈ ps, k.ℓ.allocLoc 1 p.2 = some (.heap a x) := fun h0 h1 h2 => by
      obtain ⟨p, h4, h3⟩ := mapM_mem h1 _ h2
      obtain ⟨h5, h6⟩ := locate_heap h3
      exact ⟨h5, p, h0 p h4, h6⟩
    simp only [List.mem_append] at hb
    rcases hb with ((hb | hb) | hb) | hb
    · exact .inl hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · obtain ⟨q, h4, h3⟩ := mapM_mem hls _ hl
        obtain ⟨h5, h6⟩ := locate_heap h3
        obtain ⟨p, h10, h11⟩ := List.mem_filterMap.1 h4
        exact .inr ⟨ps, hps, .inr ⟨rfl, h5, p, (by have hp := h10; simp at hp; exact hp.1), q, h11, h6⟩⟩
      · obtain ⟨h5, h6⟩ := loc (fun p hp => by have hp := hp; simp at hp; exact hp.1) h7 hl
        exact .inr ⟨ps, hps, .inl ⟨rfl, h5, .inl h6⟩⟩
    · cases mb with
      | none => cases hvm; cases h9; cases hb
      | some mq =>
        simp only [Option.mapM_some, Option.bind_eq_bind, Option.map_eq_map, Option.map_eq_some_iff] at hvm
        obtain ⟨m, hm1, rfl⟩ := hvm
        simp only [Option.mapM_some, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ite_false, Option.pure_def] at h9
        cases hq : (env k t).mbar dw m with
        | none => rw [hq] at h9; cases h9
        | some l1 =>
          rw [hq] at h9; cases h9
          obtain rfl := List.mem_singleton.1 hb
          obtain ⟨j, h3, h4⟩ := mem_bytes hq hl
          exact .inr ⟨ps, hps, .inl ⟨rfl, (locate_heap h4).1, .inr (by simp)⟩⟩
    · split at hb
      · cases hb
      · obtain rfl := List.mem_singleton.1 hb
        obtain ⟨h5, h6⟩ := loc (fun p hp => by have hp := hp; simp at hp; exact hp.1) h8 hl
        exact .inr ⟨ps, hps, .inl ⟨rfl, h5, .inl h6⟩⟩
  obtain ⟨X, hX, hw2⟩ := hu
  rw [hX] at h2
  cases X with
  | some us =>
    rcases hw2 us rfl un h2 b h3 hm with h4 | ⟨ps, h4, h5⟩
    · exact .inl (feeds _ h4 hm)
    · exact .inr ⟨M, ps, h4, hM', h5⟩
  | none =>
    simp only [Option.getD_none, List.mem_map] at h2
    obtain ⟨_, -, rfl⟩ := h2
    exact .inl (feeds _ h3 hm)
end Lachesis.MegaMoeEightGpus
