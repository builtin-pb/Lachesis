import Kernels.MegaMoe.Plain8

/-! # What accesses are: their places, and the barriers' updates

An access has a place, but for tiles cut off at a map's end; a barrier's update is an arrival or a completion's signal, at a word of 205,632 to 205,936. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem bytes_ne {e : Env Nat Loc} {sp : Win} {al m n : Nat} {ls : List Loc} (h : e.bytes sp al m n = some ls) (hm : 0 < m) : ls ≠ [] := by
  obtain ⟨_, -, h⟩ := bind_iff.1 h
  have := (Front.mapM_getElem? h).1
  rw [List.length_range] at this
  rintro rfl; simp at this; omega
theorem elems_ne {e : Env Nat Loc} {sp : Win} {w m n : Nat} {ls : List (List Loc)} (h : e.elems sp w m n = some ls) (hw : 0 < w) {fp : List Loc} (hf : fp ∈ ls) : fp ≠ [] := by
  obtain ⟨_, -, h⟩ := bind_iff.1 h
  obtain ⟨_, -, h⟩ := mapM_mem h fp hf
  have := (Front.mapM_getElem? h).1
  rw [List.length_range] at this
  rintro rfl; simp at this; omega

/-- A word that a barrier's address names, in a window of shared memory. -/
theorem mb_named (h : Setup k d C) {t : Thread k} {sp : Win} (hs : sp = .sp .shared ∨ sp = .cluster) {v : Nat} {fp : List Loc} (hb : (env k d t).mbar sp v = some fp) : ∃ c o, o + 8 ≤ smBytes ∧ v = adr c o ∧ fp = mb c o := by
  obtain ⟨_, -, hb⟩ := bind_iff.1 hb
  have hg := Front.mapM_getElem? hb
  have at_ : ∀ j < 8, ∃ l, fp[j]? = some l ∧ (env k d t).locate sp 1 (v + j) = some l := fun j hj => by
    have h1 := hg.2 j
    rw [List.getElem?_range hj, Option.bind_some] at h1
    cases h2 : (env k d t).locate sp 1 (v + j) with
    | none =>
      rw [h2] at h1
      have := hg.1; rw [List.length_range] at this
      rw [eq_comm, List.getElem?_eq_none_iff] at h1; omega
    | some l => exact ⟨l, by rw [← h1, h2], rfl⟩
  have inv : ∀ j < 8, ∃ c o, ld c = ld t.1 ∧ o < smBytes ∧ v + j = adr c o ∧ fp[j]? = some (sm c o) := fun j hj => by
    obtain ⟨l, h1, h2⟩ := at_ j hj
    rcases hs with rfl | rfl
    · obtain ⟨o, h3, h4, rfl⟩ := h.own_inv t h2; exact ⟨_, o, rfl, h3, h4, h1⟩
    · obtain ⟨c, o, h5, -, h3, h4, rfl⟩ := h.both_inv t h2; exact ⟨c, o, h5, h3, h4, h1⟩
  obtain ⟨c, o, h1, h2, h3, h4⟩ := inv 0 (by decide)
  have hsm : smBytes = 205940 := rfl
  have h3 : v = adr c o := h3
  have same : ∀ j < 8, o + j < smBytes ∧ fp[j]? = some (sm c (o + j)) := fun j hj => by
    obtain ⟨c', o', g1, g2, g3, g4⟩ := inv j hj
    rw [h3, adr_def, adr_def] at g3
    unfold ld at h1 g1
    obtain rfl : o' = o + j := by omega
    obtain rfl : c' = c := by omega
    exact ⟨g2, g4⟩
  refine ⟨c, o, by have := (same 7 (by decide)).1; omega, h3, List.ext_getElem? fun j => ?_⟩
  by_cases hj : j < 8
  · rw [(same j hj).2]; simp [mb, hj]
  · have := hg.1; rw [List.length_range] at this
    rw [List.getElem?_eq_none_iff.2 (by omega), List.getElem?_eq_none_iff.2 (by simp [mb]; omega)]

/-- An update of an mbarrier. -/
def mbI : Upd → Bool | .mb .. | .mbInc => true | _ => false
/-- The word that an operand of line `p` names, or the same place in a block of the pair. -/
def Named8 (k : KLaunch) (d : KDecoded) (t : Thread k) (s : State) (fp : List Loc) : Prop := ∃ q ∈ mbOps s.pc, ∃ v v' sp, s.val (env k d t) q = some v ∧ v' % 2 ^ 24 = v % 2 ^ 24 ∧ (sp = .sp .shared ∨ sp = .cluster) ∧ (env k d t).mbar sp v' = some fp

theorem flat_ne {α : Type} {ls : List (List α)} {l : List α} (h : l ∈ ls) (hl : l ≠ []) : ls.flatten ≠ [] := by
  intro h0; exact hl (List.flatten_eq_nil_iff.1 h0 l h)
theorem units_pos {n u : Nat} (h : nUnits n = some u) : 0 < u := by
  unfold nUnits at h
  split at h
  · rename_i hn; cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  · cases h
theorem span_ne {e : Env Nat Loc} {a m c : Nat} {ls : List Loc} (h : e.span a m c = some ls) (hm : 0 < m) (hc : 0 < c) : ls ≠ [] := by
  have h1 := (Front.mapM_getElem? h).1
  rintro rfl
  rw [List.length_nil, eq_comm, List.length_eq_zero_iff, List.flatMap_eq_nil_iff] at h1
  have := h1 0 (List.mem_range.2 hm)
  rw [List.map_eq_nil_iff] at this
  exact absurd (List.mem_range.2 hc : 0 ∈ List.range c) (by rw [this]; simp)
theorem mapM_ne {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} (h : xs.mapM f = some ys) (hx : xs ≠ []) : ys ≠ [] := by
  have := (Front.mapM_getElem? h).1
  rintro rfl; exact hx (List.length_eq_zero_iff.1 this.symm)

/-- An access of a meeting's record: at its word, or a later stage's. -/
theorem meet_in {e : Env Nat Loc} {s s' : State} {r : Rec} {i : Instr Nat} {x : Nat} {ord : Bool} {told : Told} {pick : Pick} {rest : List (List (Ev Loc))} {so : Option State} {ok : Bool} (h : meetStep e s i x ord told pick rest so ok = some (r, s')) {st : List (Ev Loc)} (hst : st ∈ r.own) {b : Access Loc Empty .thread} (hb : Ev.acc b ∈ st) :
    (b.fp = [e.meet (i.maskAt e s) s.meets] ∧ ∀ sm u w v, b.op = .rmw sm u w v → mbI u = false) ∨ ∃ st ∈ rest, Ev.acc b ∈ st := by
  obtain ⟨_, rfl, h1, -⟩ := meet_any h
  have key : ∀ {l2 : List (List (Ev Loc))}, st ∈ syncEvs e s (i.maskAt e s) x ord told ++ (rest ++ l2) → (∀ st ∈ l2, st = [.fail]) → (b.fp = [e.meet (i.maskAt e s) s.meets] ∧ ∀ sm u w v, b.op = .rmw sm u w v → mbI u = false) ∨ ∃ st ∈ rest, Ev.acc b ∈ st := fun {l2} h2 hl => by
    rcases List.mem_append.1 h2 with h2 | h2
    · left
      simp only [syncEvs, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false, meetEv, reduceCtorEq, false_or, Ev.acc.injEq] at hb <;> subst hb
      · exact ⟨rfl, fun sm u w v e => by cases e; rfl⟩
      · exact ⟨rfl, fun sm u w v e => by cases e⟩
    · rcases List.mem_append.1 h2 with h2 | h2
      · exact .inr ⟨st, h2, hb⟩
      · rw [hl st h2, List.mem_singleton] at hb; cases hb
  split at h1
  · split at h1
    · rw [← h1] at hst; exact key (l2 := []) (by simpa using hst) (by simp)
    · rw [← h1] at hst; exact key (l2 := [[.fail]]) (by simpa [StepOut.fail] using hst) (by simp)
  · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1
    rw [← h1] at hst
    simp only [StepOut.fail, List.cons_append, List.nil_append, meetEv, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl <;> rw [List.mem_singleton] at hb <;> cases hb

/-- **What a thread's own access is**: it has a place; and if it updates an mbarrier, it is an arrival at its line's word. -/
theorem own_shape (h : Setup k d C) {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k} (N : Nx (env k d t) ρ s r s') (hv : Valid (env k d t) s r s') {st : List (Ev Loc)} (hst : st ∈ r.own) {b : Access Loc Empty .thread} (hb : Ev.acc b ∈ st) :
    b.fp ≠ [] ∧ (∀ sm u w v, b.op = .rmw sm u w v → mbI u = true → Named8 k d t s b.fp) := by
  have hsh := List.all_eq_true.1 forms_ok s.pc (List.mem_range.2 N.lt)
  obtain ⟨g, i, hl⟩ : ∃ g i, line s.pc = (g, i) := ⟨_, _, rfl⟩
  rw [hl] at hsh
  obtain rfl := bare N hv hl hst
  have mt : ∀ {i' : Instr Nat} {x ord told pick rest so ok}, meetStep (env k d t) s i' x ord told pick rest so ok = some (r, s') → (∀ st ∈ rest, ∀ b : Access Loc Empty .thread, Ev.acc b ∈ st → b.fp ≠ [] ∧ ∀ sm u w v, b.op = .rmw sm u w v → mbI u = false) → b.fp ≠ [] ∧ (∀ sm u w v, b.op = .rmw sm u w v → mbI u = true → Named8 k d t s b.fp) := fun h1 h2 => by
    suffices b.fp ≠ [] ∧ ∀ sm u w v, b.op = .rmw sm u w v → mbI u = false from ⟨this.1, fun sm u w v e hu => by rw [this.2 sm u w v e] at hu; cases hu⟩
    rcases meet_in h1 hst hb with ⟨h3, h4⟩ | ⟨st', h3, h4⟩
    · exact ⟨by rw [h3]; simp, h4⟩
    · exact h2 st' h3 b h4
  have quiet : (∀ st ∈ r.own, ∀ b, Ev.acc b ∉ st) → b.fp ≠ [] ∧ (∀ sm u w v, b.op = .rmw sm u w v → mbI u = true → Named8 k d t s b.fp) := fun h1 => (h1 st hst b hb).elim
  have hv0 := hv
  obtain ⟨told, pick, hv⟩ := N.step_of hl hv
  cases i with
  | cpBulk dw sw dst src sz mb cm gg =>
    obtain ⟨rfl, rfl⟩ : cm = none ∧ gg = false := by
      cases cm <;> cases gg <;> first | exact ⟨rfl, rfl⟩ | cases hsh
    obtain ⟨_, _, _, -, -, -, h3, -⟩ := Lie.bulk_units hv
    exact quiet h3
  | ld sem sp n ds a =>
    simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, -, ls, h1, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6
    exact ⟨elems_ne h1 (Nat.le_of_ble_eq_true hsh) (List.fst_mem_of_mem_zipIdx h5), fun _ _ _ _ e => by cases e⟩
  | st sem sp n a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, -, ls, h1, ys, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6
    exact ⟨elems_ne h1 (Nat.le_of_ble_eq_true hsh) (List.of_mem_zip h5).1, fun _ _ _ _ e => by cases e⟩
  | atom sem sp n o0 x a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, -, ls, h1, ys, -, _, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    simp only [List.mem_singleton, Ev.acc.injEq] at hb; subst hb
    exact ⟨bytes_ne h1 (Nat.le_of_ble_eq_true hsh), fun _ _ _ _ e hu => by cases e; cases hu⟩
  | red sem sp n m o0 a xs =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, -, ls, h1, ys, -, _, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    obtain ⟨⟨l, j⟩, h5, h6⟩ := List.mem_map.1 hb
    injection h6 with h6; subst h6
    exact ⟨elems_ne h1 (Nat.le_of_ble_eq_true hsh) (List.fst_mem_of_mem_zipIdx h5), fun _ _ _ _ e hu => by cases e; cases hu⟩
  | spin sem sp n x a body p pos =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, -, ls, h1, _, -, _, -, rfl, -⟩ := hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl <;> simp only [List.mem_singleton, Ev.acc.injEq] at hb <;> subst hb <;> exact ⟨bytes_ne h1 (Nat.le_of_ble_eq_true hsh), fun _ _ _ _ e => by cases e⟩
  | waitLoop o0 sc x a ph q body p pos hint =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, -, ls, h1, _, -, _, -, _, -, _, -, rfl, -⟩ := hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl <;> simp only [List.mem_singleton, Ev.acc.injEq] at hb <;> subst hb <;> exact ⟨bytes_ne h1 (by decide), fun _ _ _ _ e => by cases e⟩
  | mbInit a n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, -, ls, h1, _, -, _, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    simp only [List.mem_singleton, Ev.acc.injEq] at hb; subst hb
    exact ⟨bytes_ne h1 (by decide), fun _ _ _ _ e => by cases e⟩
  | arrive sem sp x a n tx =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, h0, ls, h1, _, -, _, -, _, -, rfl, -⟩ := hv
    simp only [List.mem_singleton] at hst; subst hst
    simp only [List.mem_singleton, Ev.acc.injEq] at hb; subst hb
    refine ⟨bytes_ne h1 (by decide), fun _ _ _ _ _ _ => ⟨a, by unfold mbOps; rw [hl]; simp, v, v, sp, h0, rfl, ?_, h1⟩⟩
    rcases sp with _ | z | _ <;> first | (cases hsh; done) | exact .inr rfl | (cases z <;> first | (cases hsh; done) | exact .inl rfl)
  | stAsync n a xs mb =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨v, -, q, -, _, -, ls, -, ys, -, lm, -, rfl, -⟩ := hv
    exact quiet (by simp)
  | mma => obtain ⟨_, _, _, _, _, _, -, -, -, h3⟩ := N.rec_mma hl hv0; exact quiet (by rw [h3]; simp)
  | tcCp => obtain ⟨_, _, _, _, -, -, -, -, h3, -⟩ := N.rec_cp hl hv0; exact quiet (by rw [h3]; simp)
  | commit a m =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨_, -, _, -, _, -, _, -, rfl, -⟩ := hv
    exact quiet (by simp)
  | tcLd sh pk ds a o hh =>
    obtain rfl : pk = false := by cases pk <;> first | rfl | cases hsh
    obtain ⟨_, _, _, r1, -, -, h3, _, _, _, _, h4⟩ := N.rec_tcLd hl hv0
    rw [h3] at hst
    rcases List.mem_cons.1 hst with h5 | h5
    · subst h5; rw [List.mem_singleton] at hb; cases hb
    · rcases meet_in h4 h5 hb with ⟨h6, h7⟩ | ⟨_, h6, -⟩
      · exact ⟨by rw [h6]; simp, fun sm u w v e hu => by rw [h7 sm u w v e] at hu; cases hu⟩
      · cases h6
  | stmatrix n tr a xs =>
    obtain ⟨_, ws, _, _, rest, _, -, h3, h4⟩ := N.rec_stm hl hv0
    refine mt h3 fun st h5 b h6 => ?_
    rcases h4 with rfl | ⟨ls, h7, rfl⟩
    · cases h5
    · rw [List.mem_singleton] at h5; subst h5
      obtain ⟨⟨fp, w⟩, h8, h9⟩ := List.mem_map.1 h6
      injection h9 with h9; subst h9
      obtain ⟨_, _, _, _, _, -, -, -, h10⟩ := mem_cells h7 (List.of_mem_zip h8).1
      exact ⟨bytes_ne h10 (Nat.le_of_ble_eq_true hsh), fun _ _ _ _ e => by cases e⟩
  | alloc a n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨_, -, u, hu, la, -, _, -, ls4, hld, ss, hs, hv⟩ := hv
    obtain ⟨rs, hrs, hv⟩ := tcStep_iff hv
    refine mt hv fun st h5 b h6 => ?_
    rcases List.mem_append.1 h5 with h5 | h5
    swap
    · rw [List.mem_singleton] at h5; subst h5; rw [List.mem_singleton, Ev.acc.injEq] at h6; subst h6; exact ⟨by simp, fun _ _ _ _ e => by cases e⟩
    split at hrs
    swap
    · cases hrs; cases h5
    split at hrs
    · simp only [Option.pure_def, Option.some.injEq] at hrs
      subst hrs
      simp only [List.mem_append, List.mem_map, Option.mem_toList, List.mem_singleton] at h5
      rcases h5 with (((⟨p, hp, rfl⟩ | rfl) | ⟨p, hp, rfl⟩) | rfl) <;> rw [List.mem_singleton, Ev.acc.injEq] at h6 <;> subst h6
      · exact ⟨by simp, fun _ _ _ _ e => by cases e⟩
      · exact ⟨bytes_ne hld (by decide), fun _ _ _ _ e => by cases e⟩
      · exact ⟨by simp, fun _ _ _ _ e => by cases e⟩
      · exact ⟨by simp, fun _ _ _ _ e => by cases e; rfl⟩
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrs
      obtain ⟨_, -, cs, hcs, rfl⟩ := hrs
      simp only [List.mem_append, List.mem_map, Option.mem_toList, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at h5
      rcases h5 with ((((((rfl | rfl) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | rfl) | h5) | rfl)
      · rw [List.mem_singleton, Ev.acc.injEq] at h6; subst h6; exact ⟨by simp, fun _ _ _ _ e => by cases e; rfl⟩
      · rw [List.mem_singleton, Ev.acc.injEq] at h6; subst h6
        refine ⟨?_, fun _ _ _ _ e => by cases e; rfl⟩
        have hne : cs ≠ [] := mapM_ne hcs (by rw [h.sides_eq t] at hs; cases hs; simp)
        obtain ⟨row, cs', rfl⟩ := List.exists_cons_of_ne_nil hne
        obtain ⟨c, -, hrw⟩ := mapM_mem hcs row (List.mem_cons_self ..)
        obtain ⟨sp, hsp, hrw⟩ := Option.bind_eq_some_iff.1 hrw
        exact flat_ne (List.mem_cons_self ..) (mapM_ne hrw (span_ne hsp (by decide) (Nat.mul_pos (by decide) (units_pos hu))))
      · rw [List.mem_singleton, Ev.acc.injEq] at h6; subst h6; exact ⟨by simp, fun _ _ _ _ e => by cases e⟩
      · rw [List.mem_singleton, Ev.acc.injEq] at h6; subst h6; exact ⟨by simp, fun _ _ _ _ e => by cases e⟩
      · rw [List.mem_singleton, Ev.acc.injEq] at h6; subst h6; exact ⟨bytes_ne hld (by decide), fun _ _ _ _ e => by cases e⟩
      · split at h5
        · cases h5
        · simp only [List.mem_map, Option.mem_toList] at h5
          obtain ⟨p, hp, rfl⟩ := h5
          rw [List.mem_singleton, Ev.acc.injEq] at h6; subst h6; exact ⟨by simp, fun _ _ _ _ e => by cases e⟩
      · rw [List.mem_singleton, Ev.acc.injEq] at h6; subst h6; exact ⟨by simp, fun _ _ _ _ e => by cases e; rfl⟩
  | dealloc a n =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨_, -, _, -, u, hu, la, -, hv⟩ := hv
    obtain ⟨rs, hrs, hv⟩ := tcStep_iff hv
    refine mt hv fun st h5 b h6 => ?_
    rcases List.mem_append.1 h5 with h5 | h5
    · split at hrs
      swap
      · cases hrs; cases h5
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrs
      obtain ⟨cs, hcs, rfl⟩ := hrs
      rw [List.mem_singleton] at h5; subst h5
      simp only [List.mem_cons, List.not_mem_nil, or_false, Ev.acc.injEq] at h6
      rcases h6 with rfl | rfl
      · exact ⟨by simp, fun _ _ _ _ e => by cases e; rfl⟩
      · exact ⟨span_ne hcs (by decide) (Nat.mul_pos (by decide) (units_pos hu)), fun _ _ _ _ e => by cases e; rfl⟩
    · unfold Env.peerWait at h5
      split at h5
      · rw [List.mem_singleton] at h5; subst h5
        rw [List.mem_singleton, Ev.acc.injEq] at h6; subst h6; exact ⟨by simp, fun _ _ _ _ e => by cases e⟩
      · cases h5
  | trap => cases hv
  | alu | approx | unpack | policy | bra | mapa | prefetchMap =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    have hr0 : r = ⟨[], []⟩ := by casesm* _ ∧ _, ∃ _, _ <;> (symm; assumption)
    rw [hr0] at hst; cases hst
  | fence | groupCommit | launchDependents | asyncWait | exit =>
    simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
    exact quiet (by rw [← hv.1]; simp)
  | barWarp => exact mt (barWarp_step hv) (by simp)
  | shfl | vote | redux | elect =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    casesm* _ ∧ _, ∃ _, _ <;> exact mt (by assumption) (by simp)
  | tcWait => exact mt hv (by simp)
  | setmaxnreg =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨l, -, hv⟩ := hv
    refine mt hv fun st h1 b h2 => ?_
    rw [List.mem_singleton] at h1; subst h1; rw [List.mem_singleton, Ev.acc.injEq] at h2; subst h2; exact ⟨by simp, fun _ _ _ _ e => by cases e; rfl⟩
  | cluArrive | cluWait =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨_, -, hv⟩ := hv
    refine mt hv fun st h1 b h2 => ?_
    rw [List.mem_singleton] at h1; subst h1; rw [List.mem_singleton, Ev.acc.injEq] at h2; subst h2; exact ⟨by simp, fun _ _ _ _ e => by cases e <;> rfl⟩
  | bar b0 n f =>
    cases f with
    | arrive | red => cases hsh
    | sync =>
    simp only [Instr.step, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at hv
    obtain ⟨id, -, _, -, _, -, hv⟩ := hv
    refine mt hv fun st h1 b h2 => ?_
    simp only [barEvs] at h1
    rcases List.mem_append.1 h1 with h1 | h1
    · rw [List.mem_singleton] at h1; subst h1; rw [List.mem_singleton, Ev.acc.injEq] at h2; subst h2; exact ⟨by simp, fun _ _ _ _ e => by cases e; rfl⟩
    · split at h1
      · rw [List.mem_singleton] at h1; subst h1; rw [List.mem_singleton, Ev.acc.injEq] at h2; subst h2; exact ⟨by simp, fun _ _ _ _ e => by cases e⟩
      · cases h1
  | _ => cases hsh
end Lachesis.MegaMoe
