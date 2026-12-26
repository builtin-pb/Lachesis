import Proofs.Kit.Warp.Footprint

/-!
# The places of a step are those that its thread's surroundings name

Whatever a line does, each place that its record names is one that its environment gives: a window's byte, or one of the words it names; for blocks in pairs too. So a thread of one launch names nothing of another's (`Order.lean`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Warp

variable {L : Type} [DecidableEq L] {ev : Env Reg L} {A : L → Prop} {s z : TState Reg} {r : StepOut L} {i : Instr Reg}

/-- All places that an environment names have `A`. -/
structure Within (ev : Env Reg L) (A : L → Prop) : Prop where
  locate : ∀ {w al n l}, ev.locate w al n = some l → A l
  multi : ∀ f ∈ ev.multi, ∀ {al n l}, f al n = some l → A l
  bar : ∀ b, A (ev.bar b)
  round : ∀ m, A (ev.round m)
  meet : ∀ m n, A (ev.meet m n)
  alloc : ∀ l, ev.alloc = some l → A l
  wg : ∀ l, ev.wg = some l → A l
  hand : ∀ p, ev.pair = some p → A p.hand
  peer : ∀ p, ev.pair = some p → ∀ l l', p.peer l = some l' → A l'

/-- All places that a record's accesses name have it. -/
def AllIn (A : L → Prop) (r : StepOut L) : Prop := (∀ us ∈ r.unit, ∀ b ∈ us, ∀ l ∈ b.fp, A l) ∧ ∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → ∀ l ∈ b.fp, A l

/-- The lines that ask whether blocks are in pairs, and the loops that wait. -/
def pairLine : Instr Reg → Bool
  | .alloc .. | .dealloc .. | .mma .. | .tcCp .. | .relinquish | .waitLoop .. | .spin .. | .casSpin .. | .multimem .. => true
  | _ => false

theorem step_unpaired (hi : pairLine i = false) {told : Told} {pick : Pick} : Instr.step { ev with pair := none, multi := [] } s told pick i = Instr.step ev s told pick i := by
  cases i
  case alloc | dealloc | mma | tcCp | relinquish | waitLoop | spin | casSpin | multimem => cases hi
  all_goals rfl

theorem placed_within (h : Within ev A) {wr : Bool} {l : L} (hp : Placed { ev with pair := none } i wr l) : A l := by
  rcases hp with ⟨_, _, _, h1, -⟩ | ⟨b, rfl⟩ | ⟨m, rfl⟩ | h1 | h1
  exacts [h.locate h1, h.bar b, h.round m, h.alloc _ h1, h.wg _ h1]

theorem sync_within (h : Within ev A) {m x : Nat} {ord : Bool} {told : Told} : ∀ st ∈ syncEvs ev s m x ord told, ∀ b, Ev.acc b ∈ st → ∀ l ∈ b.fp, A l := by
  intro st hst b he l hl
  have := h.meet m s.meets
  cases ord <;> simp [syncEvs, meetEv] at hst <;> rcases hst with rfl | rfl <;> simp at he <;> subst he <;> simp at hl <;> subst hl <;> assumption

theorem Fp.within (h : Within ev A) (hf : Warp.Fp (Placed { ev with pair := none } i) { ev with pair := none } s (i.maskAt { ev with pair := none } s) r) : AllIn A r := by
  obtain ⟨hu, pre, sync, post, he, hs, h1, h2⟩ := hf
  have key : ∀ {sy la b}, Beside (Placed { ev with pair := none } i) { ev with pair := none } s (i.maskAt { ev with pair := none } s) sy la (.acc b) → ∀ l ∈ b.fp, A l := by
    intro sy la b hb l hl
    rcases hb with hb | ⟨-, -, hb, -⟩
    · exact placed_within h (hb l hl)
    · rw [hb, List.mem_singleton] at hl; subst hl; exact h.meet _ _
  refine ⟨fun us hus b hb l hl => placed_within h (hu us hus b hb l hl), fun st hst b hb => ?_⟩
  rw [he] at hst
  rcases List.mem_append.1 hst with hst | hst
  · rcases List.mem_append.1 hst with hst | hst
    · exact key (h1 st hst _ hb)
    · rcases hs with rfl | ⟨x, ord, told, rfl⟩
      · cases hst
      · exact sync_within h st hst b hb
  · exact key (h2 st hst _ hb)

theorem bytes_nm (h : Within ev A) {w : Win} {al m n : Nat} {ls : List L} (hb : ev.bytes w al m n = some ls) : ∀ l ∈ ls, A l := fun l hl => by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨_, -, hb⟩ := hb
  obtain ⟨_, -, hb⟩ := mapM_mem hb l hl
  exact h.locate hb

theorem meetStep_within (h : Within ev A) {x : Nat} {ord ok : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev L))} {so : Option (TState Reg)}
    (hrest : ∀ st ∈ rest, ∀ b, Ev.acc b ∈ st → ∀ l ∈ b.fp, A l) (hs : meetStep ev s i x ord told pick rest so ok = some (r, z)) : AllIn A r := by
  obtain ⟨-, rfl, -⟩ := meetStep_read hs
  have both : ∀ st ∈ syncEvs ev s (i.maskAt ev s) x ord told ++ rest, ∀ b, Ev.acc b ∈ st → ∀ l ∈ b.fp, A l := fun st hst => (List.mem_append.1 hst).elim (sync_within h st) (hrest st)
  cases hk : MeetOk s told.ins && ok
  · refine ⟨by simp [StepOut.fail], ?_⟩
    simp [StepOut.fail, meetEv]
  cases so
  · refine ⟨by simp [StepOut.fail], fun st hst b hb => ?_⟩
    rcases List.mem_append.1 (show st ∈ (syncEvs ev s (i.maskAt ev s) x ord told ++ rest) ++ [[.fail]] from hst) with hst | hst
    · exact both st hst b hb
    · rw [List.mem_singleton] at hst; subst hst; simp at hb
  · exact ⟨by simp, both⟩

theorem tcStep_within (h : Within ev A) {x : Nat} {told : Told} {pick : Pick} {rest : Unit → Option (List (List (Ev L)))} {after : List (List (Ev L))}
    (hrest : ∀ rs, rest () = some rs → ∀ st ∈ rs, ∀ b, Ev.acc b ∈ st → ∀ l ∈ b.fp, A l) (hafter : ∀ st ∈ after, ∀ b, Ev.acc b ∈ st → ∀ l ∈ b.fp, A l)
    (hs : tcStep ev s i x told pick rest after = some (r, z)) : AllIn A r := by
  unfold tcStep at hs
  by_cases hl : ev.leads = true
  · simp only [hl, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨rs, hrs, hs⟩ := hs
    exact meetStep_within h (fun st hst => (List.mem_append.1 hst).elim (hrest rs hrs st) (hafter st)) hs
  · simp only [hl, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, List.nil_append] at hs
    exact meetStep_within h hafter hs

theorem sides_nm (h : Within ev A) {ss : List (Side L)} (hs : ev.sides = some ss) : ∀ c ∈ ss, ∀ l l', c.tm l = some l' → A l → A l' := by
  intro c hc l l' hl hn
  unfold Env.sides at hs
  split at hs
  · cases hs; rw [List.mem_singleton] at hc; subst hc; cases hl; exact hn
  · rename_i p hp
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
    obtain ⟨rk, -, rfl⟩ := hs
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp only at hl <;> split at hl
    all_goals first | (cases hl; exact hn) | exact h.peer _ hp _ _ hl

theorem span_nm (W : Within ev A) {a m c : Nat} {ls : List L} (h : ev.span a m c = some ls) : ∀ l ∈ ls, A l := by
  intro l hl
  obtain ⟨_, -, hj⟩ := mapM_mem h l hl
  exact W.locate hj

theorem tms_nm (h : Within ev A) {ss : List (Side L)} (hs : ev.sides = some ss) {c : Side L} (hc : c ∈ ss) {ls ls' : List L} (hl : ∀ l ∈ ls, A l) (hm : ls.mapM c.tm = some ls') : ∀ l ∈ ls', A l := by
  intro l hl'
  obtain ⟨l0, h0, he⟩ := mapM_mem hm l hl'
  exact sides_nm h hs c hc _ _ he (hl _ h0)

theorem locs_nm (W : Within ev A) {ts : List Nat} {ls : List L} (h : ts.mapM (ev.locate (.sp .tmem) 1) = some ls) : ∀ l ∈ ls, A l := by
  intro l hl
  obtain ⟨_, -, hj⟩ := mapM_mem h l hl
  exact W.locate hj

theorem mmaCells_nm (h : Within ev A) {ss : List (Side L)} (hs : ev.sides = some ss) {c : Side L} (hc : c ∈ ss) {x : Mma} {a b : Nat} {ds : List L} (hm : ev.mmaCells x c.tm a b = some ds) : ∀ l ∈ ds, A l := by
  intro l hl
  unfold Env.mmaCells at hm
  obtain ⟨_, -, he⟩ := mapM_mem hm l hl
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  obtain ⟨l0, h0, he⟩ := he
  exact sides_nm h hs c hc _ _ he (h.locate h0)

theorem mmaReads_nm (h : Within ev A) {ss : List (Side L)} (hs : ev.sides = some ss) {x : Mma} {b : Nat} {rs : List (List L × AsyncOperand)} (hm : ev.mmaReads x ss b = some rs) : ∀ p ∈ rs, ∀ l ∈ p.1, A l := by
  unfold Env.mmaReads at hm
  simp only [Option.bind_eq_bind] at hm
  obtain ⟨c, hc, hm⟩ := Option.bind_eq_some_iff.1 hm
  have hc := List.mem_of_getElem? hc
  have h' := h
  have sh : ∀ {c : Side L} {D : Option Desc} {g : Desc → List Nat} {fp : List L}, (D.bind fun dc => (g dc).mapM fun a => (c.sh a).bind fun p => ev.locate p.1 1 p.2) = some fp → ∀ l ∈ fp, A l := by
    intro c D g fp h l hl
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := mapM_mem h l hl
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact h'.locate h
  intro p hp l hl
  split at hm
  all_goals
    obtain ⟨as, has, hm⟩ := Option.bind_eq_some_iff.1 hm
    obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.1 hm
    split at hm
  all_goals
    obtain ⟨cs, hcs, hm⟩ := Option.bind_eq_some_iff.1 hm
    obtain ⟨fs, hfs, hm⟩ : ∃ fs, (∀ q ∈ fs, ∀ l ∈ q.1, A l) ∧ some (as :: bs ++ cs ++ fs) = some rs := by
      split at hm
      · exact ⟨[], by simp, by simpa using hm⟩
      · obtain ⟨fa, hfa, hm⟩ := Option.bind_eq_some_iff.1 hm
        obtain ⟨fb, hfb, hm⟩ := Option.bind_eq_some_iff.1 hm
        refine ⟨_, ?_, by simpa only [Option.pure_def, Option.bind_some] using hm⟩
        obtain ⟨_, a1, a2⟩ := Option.bind_eq_some_iff.1 hfa
        obtain ⟨_, b1, b2⟩ := Option.bind_eq_some_iff.1 hfb
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
        rintro q (rfl | rfl)
        exacts [tms_nm h hs hc (locs_nm h a1) a2, tms_nm h hs hc (locs_nm h b1) b2]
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
         exact tms_nm h hs hc (span_nm h hsp) hsl l hl)
      | (simp only [Option.map_eq_some_iff] at has
         obtain ⟨fp, hfp, rfl⟩ := has
         exact sh hfp l hl)
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨c', -, hpc⟩ := mapM_mem hbs p hp
      simp only [Option.map_eq_some_iff] at hpc
      obtain ⟨fp, hfp, rfl⟩ := hpc
      exact sh hfp l hl
    · first
      | (simp only [Option.map_eq_some_iff] at hcs
         obtain ⟨ds, hds, rfl⟩ := hcs
         split at hp
         · cases hp
         · rw [List.mem_singleton] at hp; subst hp
           exact mmaCells_nm h hs hc hds l hl)
      | (simp only [Option.pure_def, Option.some.injEq] at hcs; subst hcs; cases hp)

/-- **A step names no other place.** -/
theorem foot (h : Within ev A) (hv : Valid ev s r z) : AllIn A r := by
  unfold Valid at hv
  split at hv
  case h_2 => cases hv
  rename_i g i hc
  obtain ⟨told, pick, hst⟩ := hv
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
  obtain ⟨b, -, hst⟩ := hst
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨rfl, -⟩ := hst
    exact ⟨by simp, by simp⟩
  | true =>
    simp only [↓reduceIte] at hst
    have plain : (∀ us ∈ r.unit, ∀ b ∈ us, ∀ l ∈ b.fp, A l) → (∀ st ∈ r.own, ∀ b, Ev.acc b ∈ st → ∀ l ∈ b.fp, A l) → AllIn A r := fun h1 h2 =>
      ⟨h1, h2⟩
    by_cases hp : pairLine i = false
    · rw [← step_unpaired hp] at hst
      exact Fp.within h (Warp.instr_fp (env := { ev with pair := none, multi := [] }) rfl hst)
    · cases i <;> simp only [pairLine, not_true_eq_false, Bool.true_eq_false, not_false_eq_true] at hp
      case multimem =>
        obtain ⟨h1, h2⟩ := multimem_names hst
        exact plain (by simp [h1]) fun st hs b hb l hl => let ⟨f, hf, _, e⟩ := h2 st hs b hb l hl; h.multi f hf e
      case waitLoop | spin | casSpin =>
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
        casesm* _ ∧ _, ∃ _, _; subst_vars
        refine plain (by simp) (fun st hst e he => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl <;> (cases List.mem_singleton.1 he; exact (bytes_nm h ‹_›))
      case mma =>
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
        obtain ⟨x, -, ss, hs, _, -, f, -, us, hu, rfl, -⟩ := hst
        refine plain (fun u hu' b hb l hl => ?_) (fun st hst e he => ?_)
        · obtain ⟨j, -, hj⟩ := mapM_mem hu u hu'
          simp only [Option.bind_eq_some_iff, Option.some.injEq] at hj
          obtain ⟨rs, hrs, c, hc, ds, hds, rfl⟩ := hj
          rcases List.mem_append.1 hb with hb | hb
          · obtain ⟨⟨⟨fp, op⟩, j⟩, hm, rfl⟩ := List.mem_map.1 hb
            exact mmaReads_nm h hs hrs _ (List.fst_mem_of_mem_zipIdx hm) l hl
          · split at hb
            · cases hb
            · rw [List.mem_singleton] at hb; subst hb
              exact mmaCells_nm h hs (List.mem_of_getElem? hc) hds l hl
        · rw [List.mem_singleton] at hst; subst hst
          simp at he
      case tcCp =>
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
        obtain ⟨_, -, _, -, _, -, _, -, ss, hs, us, hu, rfl, -⟩ := hst
        refine plain (fun u hu' b hb l hl => ?_) (fun st hst e he => ?_)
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
            obtain ⟨_, -, h3⟩ := h3
            exact bytes_nm h h3 l hl
          · exact tms_nm h hs hc (locs_nm h h1) h2 l hl
        · rw [List.mem_singleton] at hst; subst hst
          simp at he
      case alloc a n =>
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
        obtain ⟨_, -, _, -, la, hla, _, -, ld, hld, ss, hs, hst⟩ := hst
        have hla' : A la := h.alloc _ hla
        have hand : ∀ p, ev.pair = some p → A p.hand := h.hand
        refine tcStep_within h (fun rs hrs st hst e he => ?_) (fun st hst e he => ?_) hst
        · split at hrs
          · simp only [Option.pure_def, Option.some.injEq] at hrs
            subst hrs
            simp only [List.mem_append, List.mem_map, Option.mem_toList, List.mem_singleton] at hst
            rcases hst with (((⟨p, hp, rfl⟩ | rfl) | ⟨p, hp, rfl⟩) | rfl)
            · cases List.mem_singleton.1 he; exact fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact hand p hp
            · cases List.mem_singleton.1 he; exact (bytes_nm h hld)
            · cases List.mem_singleton.1 he; exact fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact hand p hp
            · cases List.mem_singleton.1 he; exact fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact h.meet _ _
          · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrs
            obtain ⟨_, -, cs, hcs, rfl⟩ := hrs
            simp only [List.mem_append, List.mem_cons, List.mem_map, Option.mem_toList, List.mem_singleton, List.not_mem_nil, or_false] at hst
            rcases hst with ((((((rfl | rfl) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | rfl) | hst) | rfl)
            · cases List.mem_singleton.1 he; exact fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact hla'
            · cases List.mem_singleton.1 he
              refine fun l hl => ?_
              obtain ⟨row, hrow, hlr⟩ := List.mem_flatten.1 hl
              obtain ⟨c, hc, hrw⟩ := mapM_mem hcs row hrow
              obtain ⟨sp, hsp, hrw⟩ := Option.bind_eq_some_iff.1 hrw
              exact tms_nm h hs hc (span_nm h hsp) hrw l hlr
            · cases List.mem_singleton.1 he; exact fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact hand p hp
            · cases List.mem_singleton.1 he; exact fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact hand p hp
            · cases List.mem_singleton.1 he; exact (bytes_nm h hld)
            · split at hst
              · cases hst
              · simp only [List.mem_map, Option.mem_toList] at hst
                obtain ⟨p, hp, rfl⟩ := hst
                cases List.mem_singleton.1 he; exact fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact hand p hp
            · cases List.mem_singleton.1 he; exact fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact h.meet _ _
        · rw [List.mem_singleton] at hst; subst hst
          cases List.mem_singleton.1 he
          exact fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact h.meet _ _
      case dealloc a n =>
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
        obtain ⟨_, -, _, -, _, -, la, hla, hst⟩ := hst
        have hla' : A la := h.alloc _ hla
        refine tcStep_within h (fun rs hrs st hst e he => ?_) (fun st hst e he => ?_) hst
        · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrs
          obtain ⟨cs, hcs, rfl⟩ := hrs
          rw [List.mem_singleton] at hst; subst hst
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with he | he <;> cases he
          · exact fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact hla'
          · exact (span_nm h hcs)
        · obtain rfl := Env.mem_peerWait hst; cases List.mem_singleton.1 he
          exact fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact hla'
      case relinquish =>
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
        obtain ⟨la, hla, hst⟩ := hst
        have hla' : A la := h.alloc _ hla
        refine tcStep_within h (fun rs hrs st hst e he => ?_) (fun st hst e he => ?_) hst
        · cases hrs
          rw [List.mem_singleton] at hst; subst hst
          cases List.mem_singleton.1 he
          exact fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact hla'
        · obtain rfl := Env.mem_peerWait hst; cases List.mem_singleton.1 he
          exact fun l hl => by obtain rfl := List.mem_singleton.1 hl; exact hla'

theorem next_within (h : Within ev A) (hv : Next ev s r z) : AllIn A r := by
  rcases hv with hv | hv
  · exact foot h hv
  · cases hv with
    | error => exact ⟨by simp [StepOut.fail], fun st hst b hb => by simp [StepOut.fail] at hst; subst hst; simp at hb⟩
    | unset _ _ _ d _ =>
      obtain ⟨h1, h2⟩ := foot h d
      refine ⟨h1, fun st hst b hb => ?_⟩
      rcases List.mem_append.1 hst with hst | hst
      · exact h2 st hst b hb
      · rw [List.mem_singleton] at hst; subst hst; simp at hb
end Lachesis.MegaMoeEightGpus
