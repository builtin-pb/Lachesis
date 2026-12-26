import Kernels.MegaMoeEightGpus.OwnTab
import Kernels.MegaMoeEightGpus.OwnRow2
import Kernels.MegaMoeEightGpus.UnitV
import Kernels.MegaMoeEightGpus.FineL

/-! # Which units read the shared array, and where -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- A line that `special` does not name starts nothing but writes. -/
theorem unit_writes {t : Thread k} {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) (hk : special (line (W.pc t i)).2 = false) {un : List (Access Loc Nat .unit)} (hu : un ∈ rc.unit) {b0 : Access Loc Nat .unit} (hb : b0 ∈ un) : b0.op.writes = true := by
  have N := W.nx hr
  obtain ⟨g, i', hln⟩ : ∃ g i', line (W.pc t i) = (g, i') := ⟨_, _, rfl⟩
  have hln' : line (W.st t i).pc = (g, i') := hln
  rw [hln] at hk
  by_contra hno
  have none_ : rc.unit = [] → False := fun h => by rw [h] at hu; cases hu
  have hv' := hv
  unfold Valid at hv'
  rw [N.fetch, hln'] at hv'
  obtain ⟨told, pick, hv'⟩ := hv'
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv'
  obtain ⟨gb, -, hv'⟩ := hv'
  cases gb with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv'; exact none_ (by rw [← hv'.1])
  | true =>
  simp only [↓reduceIte] at hv'
  cases i' with
  | cpBulk | commit | alloc | stmatrix | mma | tcCp | dealloc | tcLd | prefetchMap => cases hk
  | stAsync n a xs mb =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv'
    obtain ⟨v, hv1, q, hq, _, -, ls, h1, ys, -, lm, h2, rfl, -⟩ := hv'
    simp only [List.mem_singleton] at hu; subst hu
    rcases List.mem_append.1 hb with h4 | h4
    · obtain ⟨⟨l, y⟩, h5, rfl⟩ := List.mem_map.1 h4
      exact hno rfl
    · rw [List.mem_singleton.1 h4] at hno; exact hno rfl
  | trap => cases hv'
  | tcWait => exact none_ (meet_unit hv')
  | bar b n f =>
    cases f with
    | arrive | red => cases hk
    | sync =>
    simp only [Instr.step, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at hv'
    obtain ⟨id, -, _, -, _, -, hv'⟩ := hv'
    exact none_ (meet_unit hv')
  | barWarp | shfl | vote | redux | elect | setmaxnreg | cluArrive | cluWait =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv'
    casesm* _ ∧ _, ∃ _, _ <;> exact none_ (meet_unit (by assumption))
  | _ =>
    first
    | cases hk; done
    | (simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hv'
       casesm* _ ∧ _, ∃ _, _ <;> exact none_ (by rw [← ‹(_ : Rec) = rc›]))

/-- An address in the pair's windows is of one block and place. -/
theorem adr_same {c c' i o o' : Nat} (h : ld c' = ld c) (hi : i < 2) (h1 : o' < smBytes) (h2 : o < smBytes) (h3 : adr (ld c + i) o = adr c' o') : c' = ld c + i ∧ o' = o := by
  have hsm : smBytes = 229764 := rfl
  rw [adr_def, adr_def] at h3; unfold ld at *; omega

theorem tile_mid {vs a r o c : Nat} (h1 : 1024 + 30720 ≤ vs % 2 ^ 24) (h2 : vs % 2 ^ 24 + 16384 ≤ 1024 + 229376) (h3 : vs ≤ a) (h4 : a < vs + r) (h5 : r ≤ 16384) (h6 : o < smBytes) (h7 : a = adr c o) (h8 : c % 2 < 2) : 30720 ≤ o ∧ o < 229376 := by
  have hsm : smBytes = 229764 := rfl
  rw [adr_def] at h7; omega

/-- The bytes of a matrix that a side reads are of one block, between the bounds. -/
theorem sh_mid (h : Setup k C) {t : Thread k} {cc : Lachesis.Side Loc} (hc : ∃ i < 2, ∀ q, 1024 ≤ q → q < 1024 + smBytes → cc.sh ((env k t).window + q) = some ((.cluster : Win), adr (ld t.1 + i) (q - 1024))) {v m e K : Nat} {P : Nat → Bool} (he : e = 1) (hK : K = 32) (hv : midA v 128 = true) (hm : m ≤ 128) {ls : List Loc}
    (hl : ((Desc.of v).bind fun dc => ((List.range m).flatMap fun r => ((List.range K).filter P).flatMap fun q => (List.range e).map fun j => (env k t).window + dc.address false e r q + j).mapM fun a => do let (w, a) ← cc.sh a; (env k t).locate w 1 a) = some ls) :
    ∃ i < 2, ∀ l ∈ ls, ∃ o, l = sm k (ld t.1 + i) o ∧ 30720 ≤ o ∧ o < 229376 := by
  subst he hK
  obtain ⟨i, hi, hc⟩ := hc
  refine ⟨i, hi, fun l hll => ?_⟩
  unfold midA at hv
  split at hv
  swap
  · cases hv
  rename_i dc hdc
  rw [hdc, Option.bind_some] at hl
  obtain ⟨x, hx, hx2⟩ := mapM_mem hl l hll
  obtain ⟨r, h1, h2⟩ := List.mem_flatMap.1 hx
  obtain ⟨q, h3, h4⟩ := List.mem_flatMap.1 h2
  obtain ⟨j, h5, rfl⟩ := List.mem_map.1 h4
  have h1 := List.mem_range.1 h1
  have h3 := (List.mem_filter.1 h3).1
  have h5 : j = 0 := by have := List.mem_range.1 h5; omega
  subst h5
  have h6 := List.all_eq_true.1 (List.all_eq_true.1 hv r (List.mem_range.2 (by omega))) q h3
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h6
  have hsm : smBytes = 229764 := rfl
  generalize dc.address false 1 r q = v at *
  rw [Nat.add_zero, hc v (by omega) (by omega)] at hx2
  replace hx2 := bind_iff.1 hx2
  obtain ⟨⟨w', a'⟩, h7, hx2⟩ := hx2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h7)
  obtain ⟨c', o', h10, -, h8, h9, rfl⟩ := h.both_inv t hx2
  obtain ⟨rfl, rfl⟩ := adr_same h10 hi h8 (by omega) h9
  exact ⟨_, rfl, by omega, by omega⟩

theorem own128 (h : Setup k C) {t : Thread k} {v : Nat} {l : Loc} (hl : (env k t).locate (.sp .shared) 128 v = some l) : v % 128 = 0 := by
  rw [env_at] at hl
  obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.1 hl
  replace hl := hp
  change (k.g.d.vars k.ℓ.dyn).locateIn k.ℓ.clusters t.1 t.2 (.sp .shared) 128 v = _ at hl
  simp only [Vars.locateIn, h.rank (h.cta t)] at hl
  split at hl
  · rw [Vars.locate, h.alone.sharedVars] at hl
    simp [smemVar] at hl
    obtain ⟨⟨h1, h2⟩, h3⟩ := hl
    change (v % 2 ^ 24 - 1024) % 128 = 0 at h2
    have h1' : 1024 ≤ v % 2 ^ 24 := h1.1
    omega
  · cases hl

/-- The heights that the matrix unit is given, as its descriptor. -/
theorem mma_is (h : Setup k C) {t : Thread k} {s : State} {a x b i en sa sb : Src Nat} {va vx vb vi ve : Nat} {X : Mma} (h1 : s.val (env k t) a = some va) (h2 : s.val (env k t) x = some vx) (h3 : s.val (env k t) b = some vb) (h4 : s.val (env k t) i = some vi) (h5 : s.val (env k t) en = some ve)
    (h6 : s.val (env k t) sa = some 392) (h7 : s.val (env k t) sb = some 384) (ha : va = 0 ∨ va = 192) (hi : isInst vi = true) (hX : (env k t).mmaOf s .mxf8f6f4 a 0 x none b i [] (some ((sa, 0), (sb, 0))) en = some X) : ∃ at' n ia ib acc, n ≤ 192 ∧ X = mmaX at' va vx vb n 1 ia ib acc := by
  unfold isInst at hi
  split at hi
  swap
  · cases hi
  rename_i q code ia ib hq
  obtain ⟨dt, at', bt, tA, tB, n, m, sat⟩ := q
  simp only [Bool.and_eq_true, Nat.beq_eq, ble_dec, blt_dec, decide_eq_true_eq, Bool.not_eq_true'] at hi
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hia⟩, hib⟩, hn1⟩, hn2⟩, hn3⟩ := hi
  have e0 : tmemAt va 0 0 = va := by unfold tmemAt; rcases ha with rfl | rfl <;> decide
  have hX' : (env k t).mmaOf s .mxf8f6f4 a 0 x none b i [] (some ((sa, 0), (sb, 0))) en = some (mmaX at' va vx vb n 1 ia ib (ve != 0)) := by
    unfold Env.mmaOf
    refine bind_eq h2 (bind_eq h4 ?_)
    simp only [hq, h1, h3, h5, h6, h7, e0, show tmemAt 392 0 0 = 392 by decide, show tmemAt 384 0 0 = 384 by decide, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.mapM_nil]
    rfl
  exact ⟨at', n, ia, ib, _, hn2, Option.some.inj (hX.symm.trans hX')⟩

/-- What the matrix unit reads of shared memory. -/
theorem mma_mid (h : Setup k C) {t : Thread k} {ss : List (Lachesis.Side Loc)} (hs : (env k t).sides = some ss) {at' va vx vb n code ia ib j : Nat} {acc : Bool} (hn : n ≤ 192) (hx : midA vx 128 = true) (hb : midA vb 128 = true) {rs : List (List Loc × AsyncOperand)}
    (hr : (env k t).mmaReads (mmaX at' va vx vb n code ia ib acc) ss j = some rs) {p : List Loc × AsyncOperand} (hp : p ∈ rs) {c o : Nat} (hm : sm k c o ∈ p.1) : (∀ l ∈ p.1, ∃ o', l = sm k c o') ∧ 30720 ≤ o ∧ o < 229376 := by
  obtain ⟨hlen, hsd⟩ := side_of h hs
  have one : ∀ {ls : List Loc}, (∃ i < 2, ∀ l ∈ ls, ∃ o, l = sm k (ld t.1 + i) o ∧ 30720 ≤ o ∧ o < 229376) → sm k c o ∈ ls → (∀ l ∈ ls, ∃ o', l = sm k c o') ∧ 30720 ≤ o ∧ o < 229376 := fun {ls} ⟨i, _, h1⟩ h2 => by
    obtain ⟨o1, h3, h4⟩ := h1 _ h2
    obtain ⟨rfl, rfl⟩ := sm_inj h3
    exact ⟨fun l hl => let ⟨o2, h5, _⟩ := h1 l hl; ⟨o2, h5⟩, h4⟩
  unfold Env.mmaReads at hr
  replace hr := bind_iff.1 hr
  obtain ⟨cc, hcc, hr⟩ := hr
  have hcm := List.mem_of_getElem? hcc
  replace hr := bind_iff.1 hr
  obtain ⟨as, has, hr⟩ := hr
  replace hr := bind_iff.1 hr
  obtain ⟨bs, hbs, hr⟩ := hr
  have tms : ∀ {ts : List Nat} {ls : List Loc}, ((ts.mapM ((env k t).locate (.sp .tmem) 1)).bind fun x => x.mapM cc.tm) = some ls → sm k c o ∈ ls → False := fun h1 h2 => by
    obtain ⟨xs, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨l0, h5, h6⟩ := mapM_mem h4 _ h2
    obtain ⟨_, -, h7⟩ := mapM_mem h3 _ h5
    exact side_ns h hs hcm h6 (tmem_ns h h7) _ _ rfl
  have mats : p ∈ as :: bs → (∀ l ∈ p.1, ∃ o', l = sm k c o') ∧ 30720 ≤ o ∧ o < 229376 := fun hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · obtain ⟨ls, h1, rfl⟩ := Option.map_eq_some_iff.1 has
      rw [hlen] at h1
      exact one (sh_mid h (hsd cc hcm) (e := (mmaX at' va vx vb n code ia ib acc).kind.bytes) (by change MmaKind.bytes .mxf8f6f4 = 1; decide) (by change MmaKind.k .mxf8f6f4 * MmaKind.bits .mxf8f6f4 / 8 / MmaKind.bytes .mxf8f6f4 = 32; decide) hx (m := 256 / 2) (by decide) h1) hm
    · obtain ⟨c', hc', h0⟩ := mapM_mem hbs _ hp
      obtain ⟨ls, h1, rfl⟩ := Option.map_eq_some_iff.1 h0
      rw [hlen] at h1
      exact one (sh_mid h (hsd c' hc') (e := (mmaX at' va vx vb n code ia ib acc).kind.bytes) (by change MmaKind.bytes .mxf8f6f4 = 1; decide) (by change MmaKind.k .mxf8f6f4 * MmaKind.bits .mxf8f6f4 / 8 / MmaKind.bytes .mxf8f6f4 = 32; decide) hb (m := n / 2) (by omega) h1) hm
  cases acc
  all_goals
    dsimp only [mmaX] at hr
    simp only [ite_true, Bool.false_eq_true, ite_false] at hr
    replace hr := bind_iff.1 hr
    obtain ⟨cs, hcs, hr⟩ := hr
    replace hr := bind_iff.1 hr
    obtain ⟨f1, h1, hr⟩ := hr
    replace hr := bind_iff.1 hr
    obtain ⟨f2, h2, hr⟩ := hr
    cases hr
    rcases List.mem_append.1 hp with hp | hp
    swap
    · exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact tms h1 hm
      · exact tms h2 hm
    rcases List.mem_append.1 hp with hp | hp
    · exact mats hp
  · cases hcs; cases hp
  · exfalso
    obtain ⟨ds, h1, rfl⟩ := Option.map_eq_some_iff.1 hcs
    split at hp
    · cases hp
    · rw [List.mem_singleton.1 hp] at hm
      obtain ⟨⟨r1, n1⟩, -, h8⟩ := mapM_mem h1 _ hm
      replace h8 := bind_iff.1 h8
      obtain ⟨l1, h9, h8⟩ := h8
      exact side_ns h hs hcm h8 (tmem_ns h h9) _ _ rfl

/-- **A unit's reading of shared memory** stays in one block's array; it is of a row's copy out of a warp's place, or above those places and below the barriers. -/
theorem feeds (TN : ToldAll W) {e i0 : W.E} {b : Access Loc W.E .unit} (hev : W.H.ev e = .unit i0 b) (hw : b.op.writes = false) {c o : Nat} (hm : sm k c o ∈ b.fp) :
    ∃ (t : Thread k) (i : Nat) (y : Ev Loc), W.H.ev i0 = .own t (t, i) 0 y ∧ i < (W.runs t).length ∧ W.Past t i ∧ (∀ l ∈ b.fp, ∃ o', l = sm k c o') ∧ (W.pc t i = 757 ∨ 30720 ≤ o ∧ o < 229376) := by
  obtain ⟨t, n, u, j, rc, b0, x, hr, h3, h4, h5, h6, h7, h8, h9, -⟩ := unit_pos hev (.inl ⟨_, by rwa [sm_def] at hm⟩)
  obtain ⟨un, h10, h11⟩ := Option.bind_eq_some_iff.1 h3
  have h10 := List.mem_of_getElem? h10
  have h11 := List.mem_of_getElem? h11
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have hp := past_of h4
  have N := W.nx hr
  have hv : Valid (env k t) (W.st t n) rc (W.st t (n + 1)) := by
    rcases N.next with hv | hf
    · exact hv
    · rw [(N.fails rfl hf).1] at h10; simp at h10
  rw [h6] at hm ⊢
  rw [h9] at hw
  clear h6 h7 h8 h9 hev h3
  refine ⟨t, n, x, h4, hi, hp, ?_⟩
  cases hk : special (line (W.pc t n)).2 with
  | false => rw [unit_writes hr hv hk h10 h11] at hw; cases hw
  | true =>
  obtain ⟨g, i', hln⟩ : ∃ g i', line (W.pc t n) = (g, i') := ⟨_, _, rfl⟩
  have hln' : line (W.st t n).pc = (g, i') := hln
  have hlt : W.pc t n < len := N.lt
  have hkk := List.all_eq_true.1 special_kinds _ (List.mem_range.2 hlt)
  have hw0 := List.all_eq_true.1 wr_forms _ (List.mem_range.2 hlt)
  have hg0 := List.all_eq_true.1 special_plain _ (List.mem_range.2 hlt)
  rw [hk] at hkk hg0
  rw [hln] at hkk hw0 hg0
  simp only [Bool.not_true, Bool.false_or, Option.isNone_iff_eq_none] at hkk hg0
  subst hg0
  have meets : rc.unit = [] → False := fun h => by rw [h] at h10; cases h10
  cases i' with
  | cpBulk dw sw dst src sz mb cm gg =>
    have hb := List.all_eq_true.1 bulkSrc_ok _ (List.mem_range.2 hlt)
    unfold bulkSrc at hb
    rw [hln] at hb
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hb
    obtain ⟨⟨⟨⟨-, rfl⟩, rfl⟩, hsz⟩, hb⟩ := hb
    obtain ⟨vd, vs, vm, ps, ls, ld', lf, sg, u0, u1, -, hvs, -, hps, hls, -, -, hsg, rfl⟩ := N.rec_bulk hln' hv (by
      cases sz with
      | bytes n => exact .inl ⟨n, rfl⟩
      | im2col => cases hsz
      | tile bs =>
        refine .inr fun v hv' => ?_
        have := tile_map hi hp (TN t n hi hp) hln
        unfold TState.num at this
        rwa [hv'] at this)
    rw [List.mem_singleton.1 h10] at h11
    have hb0 : b0 = ⟨ls, .read .weak (.feed .src) u0⟩ := by
      rcases List.mem_append.1 h11 with h11 | h11
      · rcases List.mem_append.1 h11 with h11 | h11
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h11
          rcases h11 with rfl | rfl
          · rfl
          · cases hw
        · exfalso
          rw [Option.mem_toList] at h11
          cases vm with
          | none => cases hsg; cases h11
          | some m =>
            simp only [Option.mapM_some, Option.bind_eq_bind] at hsg
            replace hsg := Option.map_eq_some_iff.1 hsg
            obtain ⟨l1, h12, rfl⟩ := hsg
            obtain ⟨l2, -, rfl⟩ := Option.map_eq_some_iff.1 h12
            cases h11; cases hw
      · split at h11
        · cases h11
        · rw [List.mem_singleton.1 h11] at hw; cases hw
    subst hb0
    rcases hb with rfl | ⟨rfl, hb⟩
    · obtain ⟨a, -, h12⟩ := mapM_mem hls _ hm
      exact (W.set.global_ne t h12).elim
    · obtain ⟨a, h13, h12⟩ := mapM_mem hls _ hm
      obtain ⟨o1, h14, h15, h16⟩ := W.set.own_inv t h12
      obtain ⟨rfl, rfl⟩ := sm_inj h16
      refine ⟨fun l hl => ?_, ?_⟩
      · obtain ⟨a', -, h17⟩ := mapM_mem hls _ hl
        obtain ⟨o2, -, -, h18⟩ := W.set.own_inv t h17
        exact ⟨o2, h18⟩
      cases sz with
      | im2col => cases hsz
      | bytes n =>
        left
        exact Nat.beq_eq.mp hb
      | tile bs =>
        right
        simp only [Bool.and_eq_true, Nat.beq_eq, ble_dec, blt_dec, decide_eq_true_eq, Option.any_eq_true] at hb
        obtain ⟨⟨⟨h17, h24⟩, hl65⟩, tm, h18, h19⟩ := hb
        obtain ⟨cs, rfl⟩ := List.length_eq_one_iff.1 h17
        obtain ⟨σ, h20, -⟩ := tried hi hp ⟨h24, hl65⟩ h19
        have h21 := rd_ok N.win N.lt32 N.on.2 h18
        rw [hvs] at h21
        rw [← Option.some.inj h21] at h20
        simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h20
        rw [Env.copies_tile] at hps
        replace hps := bind_iff.1 hps
        obtain ⟨cs', -, hps⟩ := hps
        replace hps := bind_iff.1 hps
        obtain ⟨m, h22, hps⟩ := hps
        replace hps := bind_iff.1 hps
        obtain ⟨_, -, hps⟩ := hps
        rw [ite_eq_right (by decide)] at hps
        replace hps := bind_iff.1 hps
        obtain ⟨_, h23, hps⟩ := hps
        have h23 := (guard_iff.1 h23).1
        obtain ⟨l0, h23⟩ := Option.isSome_iff_exists.1 h23
        replace hps := bind_iff.1 hps
        obtain ⟨qs, h25, hps⟩ := hps
        cases hps
        obtain ⟨p, h26, h27⟩ := List.mem_filterMap.1 h13
        have h26 := (List.mem_filter.1 h26).1
        obtain ⟨⟨g1, a1⟩, h28, h29⟩ := List.mem_filterMap.1 h26
        obtain ⟨g2, -, rfl⟩ := Option.map_eq_some_iff.1 h29
        cases h27
        obtain ⟨h30, h31⟩ := tile_room h25 (own128 W.set h23) _ h28
        have h32 := (placed_room (tmap_placed W.set h22)).1
        exact tile_mid h20.1 h20.2 h30 h31 h32 h14 h15 (rk_lt t)
  | commit a m =>
    cases m with
    | none => cases hw0
    | some m =>
      obtain ⟨_, _, _, -, -, h12, -⟩ := N.rec_commit hln' hv
      obtain ⟨⟨⟨dw, ad⟩, u⟩, -, h13⟩ := mapM_mem h12 _ h10
      replace h13 := bind_iff.1 h13
      obtain ⟨_, -, h13⟩ := h13
      replace h13 := bind_iff.1 h13
      obtain ⟨_, -, h13⟩ := h13
      cases h13
      rw [List.mem_singleton.1 h11] at hw; cases hw
  | mma kd a o1 a1 aT bb i ms sc en =>
    have h := List.all_eq_true.1 units_ok _ (List.mem_range.2 hlt)
    unfold unitOk at h
    rw [hln] at h
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Nat.beq_eq, Option.isNone_iff_eq_none, List.isEmpty_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h24⟩, hl65⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h1⟩, h2⟩, h3⟩, h4'⟩, hreg⟩, h5⟩ := h
    split at h5
    swap
    · cases h5
    rename_i sa oa sb ob
    simp only [Bool.and_eq_true, Nat.beq_eq] at h5
    obtain ⟨⟨⟨rfl, rfl⟩, h5⟩, h6⟩ := h5
    obtain ⟨ta, a1', a2⟩ := (Option.any_eq_true _ _).1 h1
    obtain ⟨tx, x1, x2⟩ := (Option.any_eq_true _ _).1 h2
    obtain ⟨tb, b1, b2⟩ := (Option.any_eq_true _ _).1 h3
    obtain ⟨ti, i1, i2⟩ := (Option.any_eq_true _ _).1 h4'
    obtain ⟨ts, s1, s2⟩ := (Option.any_eq_true _ _).1 h5
    obtain ⟨tr, r1, r2⟩ := (Option.any_eq_true _ _).1 h6
    obtain ⟨_, a3, -⟩ := tried hi hp ⟨h24, hl65⟩ a2
    obtain ⟨_, x3, -⟩ := tried hi hp ⟨h24, hl65⟩ x2
    obtain ⟨_, b3, -⟩ := tried hi hp ⟨h24, hl65⟩ b2
    simp only [Bool.or_eq_true, Nat.beq_eq] at a3
    obtain ⟨v, x4, x5⟩ := List.any_eq_true.1 x3
    obtain ⟨w, b4, b5⟩ := List.any_eq_true.1 b3
    rw [Nat.beq_eq] at x5 b5
    rw [Bool.and_eq_true] at i2
    have hh := (TN t n hi hp).height ⟨_, _, _, _, _, _, _, _, _, _, congrArg Prod.snd hln⟩
    have hinst : isInst (ti.eval (W.ρ t n)) = true := by
      rw [only_eval i2.1]; exact List.all_eq_true.1 i2.2 _ (inst_at hi hreg hh)
    obtain ⟨te, -, hen⟩ := N.reads hln' en (by simp [Instr.srcs])
    have lit : ∀ {q : Src Nat} {tm : Term} {m : Nat}, rd (bankAt (W.pc t n)) q = some tm → sameT (strip tm) (.lit m) = true → (W.st t n).val (env k t) q = some m := fun h1 h2 => by
      rw [rd_ok N.win N.lt32 N.on.2 h1, ← strip_eval, sameT_eq h2]; rfl
    obtain ⟨X, ss, rs, ds, v1, u1, g1, g2, g3, rfl⟩ := N.rec_mma hln' hv
    obtain ⟨at', n1, ia, ib, acc, g4, rfl⟩ := mma_is W.set (rd_ok N.win N.lt32 N.on.2 a1') (rd_ok N.win N.lt32 N.on.2 x1) (rd_ok N.win N.lt32 N.on.2 b1) (rd_ok N.win N.lt32 N.on.2 i1) hen (lit s1 s2) (lit r1 r2) a3 hinst g1
    obtain ⟨j1, g5, rfl⟩ := List.mem_map.1 h10
    obtain ⟨g6, -⟩ := g3 j1 (List.mem_range.1 g5)
    rcases List.mem_append.1 h11 with h11 | h11
    · obtain ⟨⟨p, q⟩, g7, rfl⟩ := List.mem_map.1 h11
      have := mma_mid W.set g2 g4 (x5 ▸ List.all_eq_true.1 mids_ok.1 v (List.mem_append_left _ x4)) (b5 ▸ List.all_eq_true.1 mids_ok.1 w (List.mem_append_right _ b4)) g6 (List.fst_mem_of_mem_zipIdx g7) hm
      exact ⟨this.1, .inr this.2⟩
    · split at h11
      · cases h11
      · rw [List.mem_singleton.1 h11] at hw; cases hw
  | tcCp sh a o1 q =>
    have h := List.all_eq_true.1 units_ok _ (List.mem_range.2 hlt)
    unfold unitOk at h
    rw [hln] at h
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Nat.beq_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨⟨-, h24⟩, hl65⟩, rfl⟩, rfl⟩, -⟩, h2⟩ := h
    obtain ⟨tb, b1, b2⟩ := (Option.any_eq_true _ _).1 h2
    obtain ⟨_, b3, -⟩ := tried hi hp ⟨h24, hl65⟩ b2
    obtain ⟨v, b4, b5⟩ := List.any_eq_true.1 b3
    rw [Nat.beq_eq] at b5
    obtain ⟨v0, w, dc, ss, -, g2, g3, g4, -, -, g5⟩ := N.rec_cp hln' hv
    rw [rd_ok N.win N.lt32 N.on.2 b1, b5] at g2
    cases g2
    obtain ⟨cc, hc, q, -, ls, cs, u, rfl, g6, -⟩ := g5 un h10
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h11
    rcases h11 with rfl | rfl
    swap
    · cases hw
    have hmid := List.all_eq_true.1 mids_ok.2 v b4
    unfold midS at hmid
    rw [g3] at hmid
    obtain ⟨lls, g7, rfl⟩ := Option.map_eq_some_iff.1 g6
    obtain ⟨i, hi2, hsh⟩ := (side_of W.set g4).2 cc hc
    have hsm : smBytes = 229764 := rfl
    have key : ∀ l ∈ lls.flatten, ∃ o, l = sm k (ld t.1 + i) o ∧ 30720 ≤ o ∧ o < 229376 := fun l hl => by
      obtain ⟨l1, g8, g9⟩ := List.mem_flatten.1 hl
      obtain ⟨⟨r, j⟩, k1, k2⟩ := mapM_mem g7 _ g8
      have k3 := List.all_eq_true.1 hmid _ k1
      simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at k3
      simp only at k2
      generalize dc.address false 4 r j = v1 at *
      replace k2 := bind_iff.1 k2
      obtain ⟨⟨w', a'⟩, k4, k2⟩ := k2
      rw [hsh v1 (by omega) (by omega)] at k4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj k4)
      obtain ⟨j', k5, k6⟩ := mem_bytes k2 g9
      obtain ⟨c', o', k7, -, k8, k9, rfl⟩ := W.set.both_inv t k6
      rw [adr_add] at k9
      obtain ⟨rfl, rfl⟩ := adr_same k7 hi2 k8 (by omega) k9
      exact ⟨_, rfl, by omega, by omega⟩
    obtain ⟨o1, k1, k2⟩ := key _ hm
    obtain ⟨rfl, rfl⟩ := sm_inj k1
    exact ⟨fun l hl => let ⟨o2, h5, _⟩ := key l hl; ⟨o2, h5⟩, .inr k2⟩
  | tcLd sh pk ds a o1 hh0 =>
    cases pk with
    | true => cases hw0
    | false =>
    obtain ⟨v, ls, u, r1, -, h12, rfl, -⟩ := N.rec_tcLd hln' hv
    exfalso
    rw [List.mem_singleton.1 h10] at h11
    obtain ⟨⟨l, _⟩, h13, rfl⟩ := List.mem_map.1 h11
    unfold Env.tcCells at h12
    obtain ⟨a', -, h14⟩ := mapM_mem h12 _ (List.fst_mem_of_mem_zipIdx h13)
    split at h14
    · exact tmem_ns W.set h14 _ _ (List.mem_singleton.1 hm).symm
    · cases h14
  | stmatrix n' tr a xs =>
    obtain ⟨_, _, _, _, _, _, -, h12, -⟩ := N.rec_stm hln' hv
    exact (meets (meet_unit h12)).elim
  | alloc a n' =>
    obtain ⟨told, pick, h⟩ := N.step_of hln' hv
    simp only [Instr.step] at h
    replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
    obtain ⟨rs, -, h1⟩ := tcStep_iff h
    exact (meets (meet_unit h1)).elim
  | dealloc a n' =>
    obtain ⟨told, pick, h⟩ := N.step_of hln' hv
    simp only [Instr.step] at h
    replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
    obtain ⟨rs, -, h1⟩ := tcStep_iff h
    exact (meets (meet_unit h1)).elim
  | prefetchMap a =>
    obtain ⟨told, pick, h1⟩ := N.step_of hln' hv
    simp only [Instr.step] at h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    have h1 := (Prod.mk.inj (Option.some.inj h1)).1
    exact (meets (by rw [← h1])).elim
  | ld =>
    obtain ⟨_, _, _, _, -, -, h, -⟩ := N.rec_ld hln' hv
    exact (meets (by rw [h])).elim
  | st =>
    obtain ⟨told, pick, h⟩ := N.step_of hln' hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    casesm* _ ∧ _, ∃ _, _ <;> exact (meets (by rw [← ‹(_ : Rec) = rc›])).elim
  | bar q0 n0 f =>
    rw [hln] at hk
    cases f with
    | sync => cases hk
    | _ =>
      obtain ⟨told, pick, h⟩ := N.step_of hln' hv
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      casesm* _ ∧ _, ∃ _, _ <;> exact (meets (by first | exact meet_unit ‹_› | rw [← ‹(_ : Rec) = rc›])).elim
  | _ => rw [hln] at hk; first | cases hk; done | cases hkk
end World
end Lachesis.MegaMoeEightGpus
