import Kernels.MegaMoeEightGpus.Plain3
import Kernels.MegaMoeEightGpus.PlainT3
import Kernels.MegaMoeEightGpus.PlainT4
import Kernels.MegaMoeEightGpus.Rounds
import Kernels.MegaMoeEightGpus.Room
import Kernels.MegaMoeEightGpus.Reads

/-! # Of what shape an access is

A thread's own access has a place; and it updates an mbarrier only at the word that its line names. A line's own copies read, write a number or what a read beside them found, or signal at the line's barrier: no map is read from memory, for nothing of global memory lies where `cvta` puts a map's address. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k}

theorem mbs_ok {p : Nat} (hp : p < len) : p ∈ [4911, 5685, 6495, 6500] ∨ mbOk p = true := by
  have h := List.all_eq_true.1 mb_none p (List.mem_range.2 hp)
  simp only [Bool.or_eq_true, List.any_eq_true, Nat.beq_eq] at h
  rcases h with (h | h) | h
  · right; unfold mbOk; rw [List.isEmpty_iff.1 h]; rfl
  · right
    obtain ⟨_, h, rfl⟩ := h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    have hl : mbL.length = 92 := by decide
    have at_ : ∀ {j}, ((mbL.drop j).take 12).all mbOk = true → j ≤ i → i < j + 12 → mbOk mbL[i] = true := fun {j} h h1 h2 => by
      refine List.all_eq_true.1 h _ (List.mem_iff_getElem?.2 ⟨i - j, ?_⟩)
      rw [List.getElem?_take, List.getElem?_drop, show j + (i - j) = i by omega, List.getElem?_eq_getElem hi]
      split
      · rfl
      · omega
    rcases (by omega : i < 12 ∨ 12 ≤ i ∧ i < 24 ∨ 24 ≤ i ∧ i < 36 ∨ 36 ≤ i ∧ i < 48 ∨ 48 ≤ i ∧ i < 60 ∨ 60 ≤ i ∧ i < 72 ∨ 72 ≤ i ∧ i < 84 ∨ 84 ≤ i) with h | h | h | h | h | h | h | h
    exacts [at_ mbs0 (Nat.zero_le _) h, at_ mbs1 h.1 h.2, at_ mbs2 h.1 h.2, at_ mbs3 h.1 h.2, at_ mbs4 h.1 h.2, at_ mbs5 h.1 h.2, at_ mbs6 h.1 h.2, at_ mbs7 h (by omega)]
  · obtain ⟨_, h, rfl⟩ := h; exact .inl h

/-- The tiles' maps are at addresses that `cvta` gives. -/
theorem tile_copies_ok : ((List.range len).all fun p => match line p with
  | (_, .cpBulk _ sw dst src (.tile _) _ _ _) => (rd (bankAt p) (if sw = .sp .global then src else dst)).any fun t => (mapT t).isSome
  | (_, .cpBulk _ _ _ _ (.im2col ..) _ _ _) => false
  | _ => true) = true := by decide +kernel

/-- **What a bulk copy starts**: a read of what it copies, its write, a signal at its barrier, and zeros where a tile is cut off. No map of it lies in memory. -/
theorem bulk_rec (h : Setup k C) (N : Nx (env k t) ρ s r s') (hv : Valid (env k t) s r s') {dw sw : Win} {dst src : Src Nat} {sz : Span Nat} {mb : Option (Src Nat)} (hl : line s.pc = (none, .cpBulk dw sw dst src sz mb none false)) :
    ∃ vd vs vm ps ls ld lf sg u0 u1, s.val (env k t) dst = some vd ∧ s.val (env k t) src = some vs ∧ mb.mapM (s.val (env k t)) = some vm ∧ (env k t).copies s dw sw vd vs ((env k t).tmap (if sw = .sp .global then vs else vd)) sz = some ps ∧
      ((ps.filter (·.1.isSome)).filterMap (·.1)).mapM ((env k t).locate sw 1) = some ls ∧ (ps.filter (·.1.isSome)).mapM (fun p => (env k t).locate dw 1 p.2) = some ld ∧ (ps.filter (!·.1.isSome)).mapM (fun p => (env k t).locate dw 1 p.2) = some lf ∧
      vm.mapM (fun m => ((env k t).mbar dw m).map fun l => Access.signal l (.mb 0 (-ps.length)) u1) = some sg ∧
      r = ⟨[[.issue (if vm.isSome then .bulkMb else .bulkGroup)]], [[⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld, .copy 0⟩] ++ sg.toList ++ (if lf.isEmpty then [] else [⟨lf, .write .weak 0⟩])]⟩ := by
  refine N.rec_bulk hl hv ?_
  cases sz with
  | bytes n => exact .inl ⟨_, rfl⟩
  | im2col cs os =>
    have hT := List.all_eq_true.1 tile_copies_ok _ (List.mem_range.2 N.lt)
    rw [hl] at hT; cases hT
  | tile bs =>
    refine .inr fun v hval => ?_
    by_contra hn
    have hT := List.all_eq_true.1 tile_copies_ok _ (List.mem_range.2 N.lt)
    rw [hl] at hT
    obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 hT
    obtain ⟨v0, h2⟩ := Option.isSome_iff_exists.1 h2
    have h3 := (mapT_ok h2 ρ).1
    have h4 := rd_ok N.win N.lt32 N.on.2 h1
    rw [hval] at h4
    rw [← Option.some.inj h4] at h3
    obtain ⟨told, pick, hst⟩ := N.step_of hl hv
    simp only [Instr.step] at hst
    obtain ⟨vd, hvd, hst⟩ := bind_iff.1 hst
    obtain ⟨vs, hvs, hst⟩ := bind_iff.1 hst
    obtain ⟨vm, hvm, hst⟩ := bind_iff.1 hst
    obtain ⟨_, -, hst⟩ := bind_iff.1 hst
    obtain ⟨_, -, hst⟩ := bind_iff.1 hst
    obtain ⟨_, -, hst⟩ := bind_iff.1 hst
    obtain ⟨lm, hlm, hst⟩ := bind_iff.1 hst
    have hA : (if sw = .sp .global then vs else vd) = v := by
      split at hval
      · rw [ite_eq_left ‹_›]; exact Option.some.inj (hvs.symm.trans hval)
      · rw [ite_eq_right ‹_›]; exact Option.some.inj (hvd.symm.trans hval)
    rw [hA] at hlm
    rw [Option.not_isSome_iff_eq_none] at hn
    rw [hn] at hlm
    simp only [Option.isNone_none, Bool.true_and, Bool.and_true, ite_true] at hlm
    obtain ⟨l, h5, -⟩ := Option.map_eq_some_iff.1 hlm
    exact noglobal h h3 (by decide) h5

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
theorem mb_named (h : Setup k C) {t : Thread k} {sp : Win} (hs : sp = .sp .shared ∨ sp = .cluster) {v : Nat} {fp : List Loc} (hb : (env k t).mbar sp v = some fp) : ∃ c o, o + 8 ≤ smBytes ∧ v = adr c o ∧ fp = mb k c o := by
  obtain ⟨_, -, hb⟩ := bind_iff.1 hb
  have hg := Front.mapM_getElem? hb
  have at_ : ∀ j < 8, ∃ l, fp[j]? = some l ∧ (env k t).locate sp 1 (v + j) = some l := fun j hj => by
    have h1 := hg.2 j
    rw [List.getElem?_range hj, Option.bind_some] at h1
    cases h2 : (env k t).locate sp 1 (v + j) with
    | none =>
      rw [h2] at h1
      have := hg.1; rw [List.length_range] at this
      rw [eq_comm, List.getElem?_eq_none_iff] at h1; omega
    | some l => exact ⟨l, by rw [← h1, h2], rfl⟩
  have inv : ∀ j < 8, ∃ c o, ld c = ld t.1 ∧ o < smBytes ∧ v + j = adr c o ∧ fp[j]? = some (sm k c o) := fun j hj => by
    obtain ⟨l, h1, h2⟩ := at_ j hj
    rcases hs with rfl | rfl
    · obtain ⟨o, h3, h4, rfl⟩ := h.own_inv t h2; exact ⟨_, o, rfl, h3, h4, h1⟩
    · obtain ⟨c, o, h5, -, h3, h4, rfl⟩ := h.both_inv t h2; exact ⟨c, o, h5, h3, h4, h1⟩
  obtain ⟨c, o, h1, h2, h3, h4⟩ := inv 0 (by decide)
  have hsm : smBytes = 229764 := rfl
  have h3 : v = adr c o := h3
  have same : ∀ j < 8, o + j < smBytes ∧ fp[j]? = some (sm k c (o + j)) := fun j hj => by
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
def Named8 (k : Job) (t : Thread k) (s : State) (fp : List Loc) : Prop := ∃ q ∈ mbOps s.pc, ∃ v v' sp, s.val (env k t) q = some v ∧ v' % 2 ^ 24 = v % 2 ^ 24 ∧ (sp = .sp .shared ∨ sp = .cluster) ∧ (env k t).mbar sp v' = some fp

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
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hst
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
  rcases meet_two h with ⟨l2, hl, h1⟩ | h1 <;> rw [h1] at hst
  · rcases List.mem_append.1 hst with h2 | h2
    · left
      simp only [syncEvs, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false, meetEv, reduceCtorEq, false_or, Ev.acc.injEq] at hb <;> subst hb
      · exact ⟨rfl, fun sm u w v e => by cases e; rfl⟩
      · exact ⟨rfl, fun sm u w v e => by cases e⟩
    · rcases List.mem_append.1 h2 with h2 | h2
      · exact .inr ⟨st, h2, hb⟩
      · rcases hl with rfl | rfl
        · cases h2
        · rw [List.mem_singleton.1 h2, List.mem_singleton] at hb; cases hb
  · simp only [meetEv, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl <;> rw [List.mem_singleton] at hb <;> cases hb

/-- **What a thread's own access is**: it has a place; and if it updates an mbarrier, it is an arrival at its line's word. -/
theorem own_shape (h : Setup k C) {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k} (N : Nx (env k t) ρ s r s') (hv : Valid (env k t) s r s') {st : List (Ev Loc)} (hst : st ∈ r.own) {b : Access Loc Empty .thread} (hb : Ev.acc b ∈ st) :
    b.fp ≠ [] ∧ (∀ sm u w v, b.op = .rmw sm u w v → mbI u = true → Named8 k t s b.fp) := by
  have hsh := List.all_eq_true.1 forms_ok s.pc (List.mem_range.2 N.lt)
  obtain ⟨g, i, hl⟩ : ∃ g i, line s.pc = (g, i) := ⟨_, _, rfl⟩
  rw [hl] at hsh
  obtain rfl := bare N hv hl hst
  have mt : ∀ {i' : Instr Nat} {x ord told pick rest so ok}, meetStep (env k t) s i' x ord told pick rest so ok = some (r, s') → (∀ st ∈ rest, ∀ b : Access Loc Empty .thread, Ev.acc b ∈ st → b.fp ≠ [] ∧ ∀ sm u w v, b.op = .rmw sm u w v → mbI u = false) → b.fp ≠ [] ∧ (∀ sm u w v, b.op = .rmw sm u w v → mbI u = true → Named8 k t s b.fp) := fun h1 h2 => by
    suffices b.fp ≠ [] ∧ ∀ sm u w v, b.op = .rmw sm u w v → mbI u = false from ⟨this.1, fun sm u w v e hu => by rw [this.2 sm u w v e] at hu; cases hu⟩
    rcases meet_in h1 hst hb with ⟨h3, h4⟩ | ⟨st', h3, h4⟩
    · exact ⟨by rw [h3]; simp, h4⟩
    · exact h2 st' h3 b h4
  have quiet : (∀ st ∈ r.own, ∀ b, Ev.acc b ∉ st) → b.fp ≠ [] ∧ (∀ sm u w v, b.op = .rmw sm u w v → mbI u = true → Named8 k t s b.fp) := fun h1 => (h1 st hst b hb).elim
  have hv0 := hv
  obtain ⟨told, pick, hv⟩ := N.step_of hl hv
  cases i with
  | cpBulk dw sw dst src sz mb cm gg =>
    obtain ⟨rfl, rfl⟩ : cm = none ∧ gg = false := by
      cases cm <;> cases gg <;> first | exact ⟨rfl, rfl⟩ | cases hsh
    obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, h3⟩ := bulk_rec h N hv0 hl
    exact quiet (by rw [h3]; simp)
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
      simp only [List.mem_append, List.mem_cons, List.mem_map, Option.mem_toList, List.mem_singleton, List.not_mem_nil, or_false] at h5
      rcases h5 with ((((((rfl | rfl) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | rfl) | h5) | rfl)
      · rw [List.mem_singleton, Ev.acc.injEq] at h6; subst h6; exact ⟨by simp, fun _ _ _ _ e => by cases e; rfl⟩
      · rw [List.mem_singleton, Ev.acc.injEq] at h6; subst h6
        refine ⟨?_, fun _ _ _ _ e => by cases e; rfl⟩
        have hne : cs ≠ [] := mapM_ne hcs (by obtain ⟨_, _, h6, -⟩ := h.sides_eq t; rw [h6] at hs; cases hs; simp)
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
  | shfl | vote | redux | elect =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    casesm* _ ∧ _, ∃ _, _ <;> exact mt (by assumption) (by simp)
  | tcWait => simp only [Instr.step] at hv; exact mt hv (by simp)
  | barWarp =>
    simp only [Instr.step] at hv
    obtain ⟨_, -, hv⟩ := bind_iff.1 hv
    obtain ⟨_, -, hv⟩ := bind_iff.1 hv
    exact mt hv (by simp)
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
/-- **What an access of a line's own copies is**: a plain read; a plain write, of a number or of what a read beside it found; or a signal at the line's barrier. -/
theorem unit_shape (h : Setup k C) {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k} (N : Nx (env k t) ρ s r s') (hv : Valid (env k t) s r s') {un : List (Access Loc Nat .unit)} (hun : un ∈ r.unit) {b : Access Loc Nat .unit} (hb : b ∈ un) :
    (∃ o v, b.op = .read .weak (.feed o) v) ∨ (∃ n, b.op = .write .weak n) ∨ (∃ c b1 o v, b.op = .copy c ∧ un[c]? = some b1 ∧ b1.op = .read .weak (.feed o) v) ∨ (∃ u v, b = Access.signal b.fp u v) ∧ b.fp ≠ [] ∧ Named8 k t s b.fp := by
  have hsh := List.all_eq_true.1 forms_ok s.pc (List.mem_range.2 N.lt)
  obtain ⟨g, i, hl⟩ : ∃ g i, line s.pc = (g, i) := ⟨_, _, rfl⟩
  rw [hl] at hsh
  have none_ : r.unit = [] → False := fun h1 => by rw [h1] at hun; cases hun
  obtain rfl : g = none := by
    cases g with
    | none => rfl
    | some g =>
      exfalso
      have hg := List.all_eq_true.1 guarded s.pc (List.mem_range.2 N.lt)
      rw [hl] at hg
      have hv1 := hv
      unfold Valid at hv1
      rw [N.fetch, hl] at hv1
      obtain ⟨told, pick, hv1⟩ := hv1
      simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv1
      obtain ⟨gb, -, hv1⟩ := hv1
      cases gb with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv1; exact none_ (by rw [← hv1.1])
      | true =>
        simp only [↓reduceIte] at hv1
        cases i <;> first
          | (cases hg; done)
          | (simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv1
             casesm* _ ∧ _, ∃ _, _ <;> exact none_ (by rw [← ‹(_ : Rec) = r›]))
  have hv0 := hv
  obtain ⟨told, pick, hv⟩ := N.step_of hl hv
  have mt : ∀ {i' : Instr Nat} {x ord told pick rest so ok}, meetStep (env k t) s i' x ord told pick rest so ok = some (r, s') → False := fun h1 => none_ (meet_unit h1)
  cases i with
  | cpBulk dw sw dst src sz mb cm gg =>
    obtain ⟨rfl, rfl⟩ : cm = none ∧ gg = false := by
      cases cm <;> cases gg <;> first | exact ⟨rfl, rfl⟩ | cases hsh
    obtain ⟨vd, vs, vm, ps, ls, ld, lf, sg, u0, u1, -, -, hvm, -, -, -, -, hsg, h3⟩ := bulk_rec h N hv0 hl
    rw [h3, List.mem_singleton] at hun; subst hun
    rcases List.mem_append.1 hb with hb | hb
    swap
    · split at hb
      · cases hb
      · rw [List.mem_singleton] at hb; subst hb; exact .inr (.inl ⟨0, rfl⟩)
    rcases List.mem_append.1 hb with hb | hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact .inl ⟨_, _, rfl⟩
      · exact .inr (.inr (.inl ⟨0, _, _, _, rfl, rfl, rfl⟩))
    · obtain ⟨m, l, rfl, h2, rfl⟩ : ∃ m l, vm = some m ∧ (env k t).mbar dw m = some l ∧ b = Access.signal l (.mb 0 (-ps.length)) u1 := by
        rw [Option.mem_toList] at hb; obtain rfl := hb
        cases vm with
        | none => simp at hsg
        | some m =>
          simp only [Option.mapM_some, Option.bind_eq_bind, Option.map_eq_map, Option.map_eq_some_iff, Option.some.injEq, exists_eq_right] at hsg
          obtain ⟨l, h4, h5⟩ := hsg
          exact ⟨m, l, rfl, h4, h5.symm⟩
      refine .inr (.inr (.inr ⟨⟨_, _, rfl⟩, bytes_ne h2 (by decide), ?_⟩))
      cases mb with
      | none => cases hvm
      | some q =>
        simp only [Option.mapM_some, Option.bind_eq_bind, Option.map_eq_map, Option.map_eq_some_iff] at hvm
        obtain ⟨m', h3', h4⟩ := hvm
        obtain rfl := Option.some.inj h4
        have hdw : dw = .cluster := by
          have ho := List.all_eq_true.1 bulks_ok _ (List.mem_range.2 N.lt)
          rw [hl] at ho
          rcases dw with _ | sp | _
          · cases ho
          · cases sp <;> cases sw <;> first | cases ho | (rename_i z; cases z <;> cases ho)
          · rfl
        subst hdw
        exact ⟨q, by unfold mbOps; rw [hl]; simp, _, _, .cluster, h3', rfl, .inr rfl, h2⟩
  | stAsync n a xs mb =>
    obtain ⟨v, q, ls, ys, lm, u, -, h1, -, -, h2, h3⟩ := N.rec_async hl hv0
    rw [h3, List.mem_singleton] at hun; subst hun
    rcases List.mem_append.1 hb with h4 | h4
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h4; exact .inr (.inl ⟨_, rfl⟩)
    · rw [List.mem_singleton] at h4; subst h4
      exact .inr (.inr (.inr ⟨⟨_, _, rfl⟩, bytes_ne h2 (by decide), mb, by unfold mbOps; rw [hl]; simp, q, q, .cluster, h1, rfl, .inr rfl, h2⟩))
  | mma =>
    obtain ⟨x, ss, rs, ds, v, u, -, -, h2, h3⟩ := N.rec_mma hl hv0
    rw [h3] at hun
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hun
    rcases List.mem_append.1 hb with h4 | h4
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h4; exact .inl ⟨_, _, rfl⟩
    · split at h4
      · cases h4
      · rw [List.mem_singleton] at h4; subst h4; exact .inr (.inl ⟨_, rfl⟩)
  | tcCp =>
    obtain ⟨_, _, _, _, -, -, -, -, -, -, h3⟩ := N.rec_cp hl hv0
    obtain ⟨_, -, _, -, ls, cs, u, rfl, -⟩ := h3 un hun
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact .inl ⟨_, _, rfl⟩
    · exact .inr (.inr (.inl ⟨0, _, _, _, rfl, rfl, rfl⟩))
  | tcLd sh pk ds a o hh =>
    obtain rfl : pk = false := by cases pk <;> first | rfl | cases hsh
    obtain ⟨_, _, _, _, -, -, h3, -⟩ := N.rec_tcLd hl hv0
    rw [h3, List.mem_singleton] at hun; subst hun
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb; exact .inl ⟨_, _, rfl⟩
  | commit a m =>
    cases m with
    | none => cases hsh
    | some m =>
      obtain ⟨v, vm, us, h1, -, h2, -⟩ := N.rec_commit hl hv0
      obtain ⟨⟨⟨dw, ad⟩, u⟩, h5, h6⟩ := mapM_mem h2 _ hun
      obtain ⟨p, hd⟩ : ∃ p, (dw, ad) = (Win.cluster, fun n => do guard ((env k t).locate .cluster 1 n).isSome; (env k t).mapa n p) := by
        have := List.fst_mem_of_mem_zipIdx h5
        simp only [Env.dests, List.mem_map] at this
        obtain ⟨p, -, h⟩ := this; exact ⟨p, h.symm⟩
      cases hd
      obtain ⟨a1, ha1, h6⟩ := bind_iff.1 h6
      obtain ⟨_, hg, ha1⟩ := bind_iff.1 ha1
      obtain ⟨l1, h7, h6⟩ := bind_iff.1 h6
      cases h6
      rw [List.mem_singleton] at hb; subst hb
      obtain ⟨l0, hg⟩ := Option.isSome_iff_exists.1 (guard_iff.1 hg)
      obtain ⟨c, o, -, -, ho, rfl, -⟩ := h.both_inv t hg
      have hp : p < 2 := by by_contra hp; rw [h.mapa_none t (by omega)] at ha1; cases ha1
      have ho : o < 229764 := ho
      rw [adr_def, Nat.add_assoc, h.mapa t (by omega) hp] at ha1
      cases ha1
      exact .inr (.inr (.inr ⟨⟨_, _, rfl⟩, bytes_ne h7 (by decide), a, by unfold mbOps; rw [hl]; simp, _, _, .cluster, h1, by rw [adr_def]; omega, .inr rfl, h7⟩))
  | bar b0 n f =>
    exfalso
    cases f with
    | arrive | red => cases hsh
    | sync =>
      simp only [Instr.step, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at hv
      obtain ⟨id, -, _, -, _, -, hv⟩ := hv
      exact mt hv
  | tcWait => simp only [Instr.step] at hv; exact (mt hv).elim
  | barWarp =>
    simp only [Instr.step] at hv
    obtain ⟨_, -, hv⟩ := bind_iff.1 hv
    obtain ⟨_, -, hv⟩ := bind_iff.1 hv
    exact (mt hv).elim
  | alloc | dealloc =>
    exfalso
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    casesm* _ ∧ _, ∃ _, _
    obtain ⟨_, -, hv⟩ := tcStep_iff (by assumption)
    exact mt hv
  | shfl | vote | redux | elect | setmaxnreg | cluArrive | cluWait | stmatrix =>
    exfalso
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    casesm* _ ∧ _, ∃ _, _ <;> exact mt (by assumption)
  | trap => cases hv
  | _ =>
    first
    | cases hsh; done
    | (exfalso
       simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv
       casesm* _ ∧ _, ∃ _, _ <;> exact none_ (by rw [← ‹(_ : Rec) = r›]))

namespace World
theorem unit_valid {t : Thread k} {n u j : Nat} {rc : Rec} {b0 : Access Loc Nat .unit} (hr : (W.runs t)[n]? = some rc) (h : (rc.unit[u]?).bind (·[j]?) = some b0) : Valid (env k t) (W.st t n) rc (W.st t (n + 1)) ∧ ∃ un, rc.unit[u]? = some un ∧ un[j]? = some b0 := by
  obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨?_, un, h8, h9⟩
  have N := W.nx hr
  rcases N.next with hv | hf
  · exact hv
  · rw [(N.fails rfl hf).1] at h8; simp at h8

/-- **What a copy writes is what a read of its own found.** -/
theorem copy_from {e i0 : W.E} {fp : List Loc} {q : W.E} (h : W.H.ev e = .unit i0 ⟨fp, .copy q⟩) (hM : W.Mine e) : ∃ (b : Access Loc W.E .unit) (i1 : W.E) (o : AsyncOperand) (v : Val), W.H.ev q = .unit i1 b ∧ b.op = .read .weak (.feed o) v := by
  obtain ⟨name, -, h2⟩ := W.named
  obtain ⟨t, n, u, j, rc, b0, h3, h4, h5, h6, h7⟩ := Prog.unit_name h2 h
  obtain ⟨t, rfl⟩ : ∃ t' : Thread k, t = k.th t' := by
    obtain ⟨t', ⟨_, _, _, h'⟩ | ⟨i1, _, n', _, h', h0⟩⟩ := hM.cases
    · rw [h] at h'; cases h'
    · rw [h] at h'; cases h'
      obtain ⟨a, c, -, h12, -⟩ := Prog.own_name h2 h0
      rw [h6] at h12; cases h12; exact ⟨t', rfl⟩
  obtain ⟨hv, un, h8, h9⟩ := unit_valid h4 h5
  injection h7 with h10 h11
  obtain ⟨c, hc, hq⟩ : ∃ c, b0.op = .copy c ∧ name q = .unit t n u c := by
    cases ho : b0.op <;> rw [ho] at h11 <;> simp [Op.mapR] at h11
    exact ⟨_, rfl, h11⟩
  rcases unit_shape W.set (W.nx h4) hv (List.mem_of_getElem? h8) (List.mem_of_getElem? h9) with ⟨_, _, h12⟩ | ⟨_, h12⟩ | ⟨c', b1, o, v, h12, h13, h14⟩ | ⟨⟨_, _, h12⟩, -⟩
  · rw [hc] at h12; cases h12
  · rw [hc] at h12; cases h12
  · rw [hc] at h12; cases h12
    have h15 := h2 q
    rw [hq] at h15
    simp only [Prog.evAt, h4, h8, h13, Option.bind_some, Option.map_some, Option.some.injEq] at h15
    cases hev : W.H.ev q with
    | init l v => rw [hev] at h15; cases h15
    | own t r k x => rw [hev] at h15; cases h15
    | unit i1 b =>
      rw [hev] at h15
      simp only [Event.mapE] at h15
      injection h15 with h16 h17
      injection h17 with h18 h19
      refine ⟨b, i1, o, v, rfl, ?_⟩
      rw [h14] at h19
      rcases b with ⟨f, op⟩
      cases op <;> simp [Op.mapR] at h19 ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h19; exact ⟨rfl, rfl, rfl⟩
  · rw [h12] at hc; cases hc

theorem op_and8 (x : Nat) : AluOp.apply (.and 32) [x, 8] = 8 * (x / 8 % 2) := by
  rw [op_and, show x &&& 8 = x &&& 2 ^ 3 by rfl, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ 3) with h | h <;> rw [h] <;> simp <;> omega
theorem free_num {R c a A : Nat} (hc : c < 2) (hR : R < 2) (hA : A = (R * 2 ^ 24 + 1024 + 8 * c + 229584) % 2 ^ 32) (ha : a = 0 * 2 ^ 24 + A % 2 ^ 24) : A < 2 ^ 25 ∧ (a + 0) % 2 ^ 32 = 1024 + 229584 + 8 * c := by omega
/-- **Where the epilogue gives an accumulator back**: one of two words. -/
theorem free_op {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {x : Nat × Nat × Nat × Nat} (hpc : W.pc t i = x.1) (hL : x ∈ freeL) {q : Src Nat} (hq : q ∈ mbOps (W.pc t i)) : (W.st t i).val (env k t) q = some (1024 + 229584 + 8 * (W.ρ t i 144545 % 2)) := by
  obtain ⟨p, a, b, x⟩ := x
  have h := List.all_eq_true.1 free_lines _ hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, ble_dec, blt_dec] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  have hpc : W.pc t i = p := hpc
  rw [hpc, h9, List.mem_singleton] at hq; subst hq
  have T := W.way t
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hb : W.ρ t i 4 = rk t * 2 ^ 24 := (fit hi.le hp (by unfold tlen at h7; omega)).1.base 4 rfl
  have ev : freeT.eval (W.ρ t i) = (rk t * 2 ^ 24 + 1024 + 8 * (W.ρ t i 144545 % 2) + 229584) % 2 ^ 32 := by
    unfold freeT
    have hr := rk_lt t
    rw [show (1024 : Int) = ((1024 : Nat) : Int) from rfl]
    simp only [Term.eval, ofInt_add, op_add, op_mov, op_and8, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), hb]
    omega
  have hn : ∀ y, y = 0 * 2 ^ 24 + freeT.eval (W.ρ t i) % 2 ^ 24 → _ := fun y hy => free_num (Nat.mod_lt _ Nat.two_pos) (rk_lt t) ev hy
  have hg := T.gave_mapa (W.set.hmap t) hi.le hpc (h7.trans (by decide)) h5 (by omega) h1 h2 h3 h8 rfl (hn _ rfl).1 (by simp only [Term.eval]; decide)
  rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = p from hpc]; exact h4), show (0 : Int) = ((0 : Nat) : Int) from rfl]
  simp only [Term.eval, ofInt_add]
  exact congrArg some (hn _ hg).2

/-- A line's barrier lies among the barriers. -/
theorem named_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {fp : List Loc} (h : Named8 k t (W.st t i) fp) : ∃ c o, 229440 ≤ o ∧ o < 229760 ∧ sm k c o ∈ fp := by
  obtain ⟨q, hq, v, v', sp, h1, h2, h3, h4⟩ := h
  have hN := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨c, o, h5, h6, h7⟩ := mb_named W.set h3 h4
  have h5 : o + 8 ≤ 229764 := h5
  suffices 230464 ≤ v % 2 ^ 24 ∧ v % 2 ^ 24 + 8 ≤ 230784 by
    rw [h6, adr_def] at h2
    exact ⟨c, o, by omega, by omega, by rw [h7]; exact mem_mb.2 ⟨rfl, le_rfl, by omega⟩⟩
  have hc := hN.lt
  rcases mbs_ok hN.lt with hok | hok
  · obtain ⟨x, hx, hxp⟩ := free_all _ hok
    have := free_op hi hp hxp.symm hx hq
    rw [h1] at this
    have := Option.some.inj this
    have := rk_lt t
    omega
  · have h8 := List.all_eq_true.1 hok q hq
    rw [Bool.and_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at h8
    obtain ⟨tm, h9, h10⟩ := (Option.any_eq_true _ _).1 h8.2
    obtain ⟨_, h11, -⟩ := tried hi hp h8.1 h10
    have h12 := rd_ok hN.win hN.lt32 hN.on.2 h9
    rw [h1] at h12
    rw [Option.some.inj h12]
    simpa only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] using h11
end World
end Lachesis.MegaMoeEightGpus
