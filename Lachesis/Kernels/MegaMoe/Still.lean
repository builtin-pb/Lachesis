import Kernels.MegaMoe.Spec

/-! # Nothing writes the parameters -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- A window that a line may write. -/
def winW : Win → Bool | .sp .shared | .sp .global | .cluster | .sp .tmem => true | _ => false
def wrOk : Instr Nat → Bool
  | .st _ sp .. | .atom _ sp .. | .red _ sp .. | .arrive _ sp .. => winW sp
  | .cpBulk dw sw _ _ _ _ none false => winW dw && winW sw
  | .cpBulk .. | .bar _ _ (.red ..) | .bar _ _ .arrive | .tcLd _ true .. | .commit _ none => false
  | .alu .. | .approx .. | .unpack .. | .policy .. | .bra .. | .fence .. | .mbInit .. | .waitLoop .. | .stAsync .. | .bar .. | .cluArrive .. | .cluWait | .barWarp .. | .shfl .. | .vote .. | .redux .. | .elect .. | .mapa .. | .groupCommit .. | .asyncWait .. | .tcWait .. | .setmaxnreg | .exit | .trap | .ld .. | .spin .. | .commit .. | .mma .. | .tcCp .. | .tcLd .. | .stmatrix .. | .alloc .. | .dealloc .. | .prefetchMap .. => true
  | _ => false
theorem wr_forms : ((List.range len).all fun p => wrOk (line p).2) = true := by decide +kernel

theorem guarded : ((List.range len).all fun p => match line p with | (some _, .bra _) | (some _, .alu ..) | (none, _) => true | _ => false) = true := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call}

theorem tcStep_iff {e : Env Nat Loc} {s : State} {i : Instr Nat} {x : Nat} {told : Told} {pick : Pick} {rest : Unit → Option (List (List (Ev Loc)))} {after : List (List (Ev Loc))} {q : Rec × State} (h : tcStep e s i x told pick rest after = some q) :
    ∃ rs, (if e.leads then rest () else some []) = some rs ∧ meetStep e s i x false told pick (rs ++ after) (some s) (ArgOk x told.ins) = some q := by
  unfold tcStep at h
  by_cases hl : e.leads = true
  · simp only [hl, ite_true] at h ⊢; exact bind_iff.1 h
  · simp only [hl, ite_false] at h ⊢; exact bind_iff.1 h

theorem ite_unit {p : Prop} [Decidable p] {a r : Rec} (h : (if p then a else a.fail) = r) : a.unit = r.unit := by split at h <;> rw [← h] <;> rfl
theorem ite_cases {α : Type} {p : Prop} [Decidable p] {a b r : α} (h : (if p then a else b) = r) : a = r ∨ b = r := by split at h <;> simp [h]

/-- A byte of a parameter. -/
def Par (l : Loc) : Prop := ∃ n j, l = .byte n none j

theorem win_np (h : Setup k d C) {t : Thread k} {w : Win} {al v : Nat} {l : Loc} (hw : winW w = true) (hl : (env k d t).locate w al v = some l) : ¬Par l := by
  rintro ⟨n, j, rfl⟩
  rcases w with _ | sp | _
  · cases hw
  · cases sp with
    | shared => obtain ⟨o, -, -, h⟩ := h.own_inv t hl; rw [sm_def] at h; cases h
    | global =>
      rw [h.global] at hl
      unfold KLaunch.allocLoc at hl
      split at hl
      · obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some hl
        simp only at hx
        split at hx <;> cases hx
      · cases hl
    | tmem =>
      change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) al v = _ at hl
      simp only [Vars.locateIn] at hl
      split at hl <;> cases hl
    | _ => cases hw
  · obtain ⟨c, o, -, -, -, -, h⟩ := h.both_inv t hl; rw [sm_def] at h; cases h

variable {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k}

theorem side_np (h : Setup k d C) {ss : List (Lachesis.Side Loc)} (hs : (env k d t).sides = some ss) : ∀ c ∈ ss, ∀ l l', c.tm l = some l' → ¬Par l → ¬Par l' := by
  intro c hc l l' hl hn
  unfold Env.sides at hs
  split at hs
  · cases hs; rw [List.mem_singleton] at hc; subst hc; cases hl; exact hn
  · rename_i p hp
    have hpe : p = pairOf k.clusters t.1 := by
      have : (env k d t).pair = some (pairOf k.clusters t.1) := by
        change (if d.paired then some (pairOf k.clusters t.1.val) else none) = _
        rw [h.dec.paired]; rfl
      exact Option.some.inj (hp.symm.trans this)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
    obtain ⟨rk, -, rfl⟩ := hs
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
    have pr : p.peer l = some l' → ¬Par l' := fun hl => by
      subst hpe
      rintro ⟨_, _, rfl⟩
      cases l <;> simp [pairOf] at hl
    rcases hc with rfl | rfl <;> simp only at hl <;> split at hl
    all_goals first | (cases hl; exact hn) | exact pr hl

theorem tms_np (h : Setup k d C) {ss : List (Lachesis.Side Loc)} (hs : (env k d t).sides = some ss) {c : Lachesis.Side Loc} (hc : c ∈ ss) {ls ls' : List Loc} (hl : ∀ l ∈ ls, ¬Par l) (hm : ls.mapM c.tm = some ls') : ∀ l ∈ ls', ¬Par l := by
  intro l hl'
  obtain ⟨l0, h0, he⟩ := mapM_mem hm l hl'
  exact side_np h hs c hc _ _ he (hl _ h0)

theorem locs_np (h : Setup k d C) {w : Win} (hw : winW w = true) {ts : List Nat} {ls : List Loc} (hm : ts.mapM ((env k d t).locate w 1) = some ls) : ∀ l ∈ ls, ¬Par l := by
  intro l hl
  obtain ⟨_, -, h1⟩ := mapM_mem hm l hl
  exact win_np h hw h1

/-- A matrix store's bytes: of an element at the address that a supplier offers. -/
theorem mem_cells {e : Env Nat Loc} {n : Nat} {tr : Bool} {m : Nat} {ins : Offers} {ls : List (List Loc)} (h : e.matrixCells n tr m ins = some ls) {fp : List Loc} (hf : fp ∈ ls) :
    ∃ (mm q : Nat) (hq : q < 32) (o : Offer) (off : Nat), mm < m ∧ (∃ x < 4 / n, matrixCoord e.lane n tr mm x = (q, off)) ∧ ins ⟨q, hq⟩ = some o ∧ e.bytes (.sp .shared) n n (o.arg + off) = some fp := by
  unfold Env.matrixCells at h
  obtain ⟨mm, h1, zs, h2, h3⟩ := Warp.mem_flatMapM h fp hf
  obtain ⟨x, h4, h5⟩ := mapM_mem h2 fp h3
  simp only at h5
  split at h5
  · rename_i hq
    obtain ⟨o, h6, h7⟩ := Option.bind_eq_some_iff.1 h5
    exact ⟨mm, _, hq, o, _, List.mem_range.1 h1, ⟨x, List.mem_range.1 h4, rfl⟩, h6, h7⟩
  · cases h5

/-- No access that writes is at a parameter. -/
theorem par_kept (h : Setup k d C) (N : Nx (env k d t) ρ s r s') (hv : Valid (env k d t) s r s') {fp : List Loc} (hh : Holds r fp true) {l : Loc} (hl : l ∈ fp) : ¬Par l := by
  have hw := List.all_eq_true.1 wr_forms s.pc (List.mem_range.2 N.lt)
  generalize hln : line s.pc = ln at hw; obtain ⟨g, i⟩ := ln
  have byt : ∀ {sp : Win} {al n v : Nat} {ls : List Loc}, winW sp = true → (env k d t).bytes sp al n v = some ls → l ∈ ls → ¬Par l := fun hs h1 h2 => by
    obtain ⟨j, -, h4⟩ := mem_bytes h1 h2; exact win_np h hs h4
  have elm : ∀ {sp : Win} {n m v : Nat} {ls : List (List Loc)} {fp : List Loc}, winW sp = true → (env k d t).elems sp n m v = some ls → fp ∈ ls → l ∈ fp → ¬Par l := fun hs h1 h2 h3 => by
    obtain ⟨j, -, h4⟩ := mem_elems h1 h2 h3; exact win_np h hs h4
  have mt : ∀ {i' : Instr Nat} {x ord told pick rest so ok}, meetStep (env k d t) s i' x ord told pick rest so ok = some (r, s') → (∀ st ∈ rest, ∀ b : Access Loc Empty .thread, Ev.acc b ∈ st → l ∈ b.fp → ¬Par l) → ¬Par l := fun h1 h2 => by
    rcases meet_acc h1 hh with h3 | ⟨st, h3, b, h4, h5, -⟩
    · rw [h3] at hl; rw [List.mem_singleton.1 hl]; rintro ⟨_, _, h⟩; cases h
    · exact h2 st h3 b h4 (h5 ▸ hl)
  have ne : (∀ (c w μ m : Nat), ¬Par (.meet c w μ m)) ∧ (∀ c i, ¬Par (.bar c i)) ∧ (∀ c n, ¬Par (.cround c n)) ∧ (∀ c g, ¬Par (.wg c g)) ∧ (∀ c n, ¬Par (.alloc c n)) ∧ (∀ c, ¬Par (.hand c)) ∧ ∀ c a b, ¬Par (.cell c a b) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rintro ⟨_, _, h⟩ <;> cases h
  cases g with
  | some g =>
    exfalso
    have hs := shape N.lt
    rw [hln] at hs
    have hgd : (∃ q, i = .bra q) ∨ ∃ o x xs, i = .alu o x xs := by
      have := List.all_eq_true.1 guarded s.pc (List.mem_range.2 N.lt)
      rw [hln] at this
      cases i <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, _, rfl⟩ | cases this
    unfold Valid at hv
    rw [N.fetch, hln] at hv
    obtain ⟨told, pick, hv⟩ := hv
    have hr0 : r = ⟨[], []⟩ := by
      simp only [step] at hv
      replace hv := bind_iff.1 hv
      obtain ⟨gb, -, hv⟩ := hv
      cases gb with
      | false => exact (Prod.mk.inj (Option.some.inj hv)).1.symm
      | true =>
        rcases hgd with ⟨q, rfl⟩ | ⟨o, x, xs, rfl⟩
        · exact (Prod.mk.inj (Option.some.inj hv)).1.symm
        · simp only [ite_true, Instr.step] at hv
          replace hv := bind_iff.1 hv
          obtain ⟨_, -, hv⟩ := hv
          replace hv := bind_iff.1 hv
          obtain ⟨_, -, hv⟩ := hv
          exact (Prod.mk.inj (Option.some.inj hv)).1.symm
    rw [hr0] at hh
    rcases hh with ⟨_, h, -⟩ | ⟨_, h, -⟩ <;> cases h
  | none =>
  cases i with
  | cpBulk dw sw dst src sz mb cm g =>
    cases cm with
    | some _ => cases hw
    | none =>
    cases g with
    | true => cases hw
    | false =>
    have hw : winW dw = true ∧ winW sw = true := by simpa [wrOk] using hw
    obtain ⟨told, pick, h1⟩ := N.step_of hln hv
    simp only [Instr.step] at h1
    replace h1 := bind_iff.1 h1
    obtain ⟨vd, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨vs, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨vm, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨lm, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨cm, hcm, h1⟩ := h1
    obtain rfl : none = cm := Option.some.inj hcm
    clear hcm
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    have h1 := (Prod.mk.inj (Option.some.inj h1)).1
    obtain ⟨A, hA⟩ : ∃ A, A = if sw = .sp .global then vs else vd := ⟨_, rfl⟩
    rw [← hA] at h1
    clear hA
    have h1u := ite_unit h1
    have h1 := ite_cases h1
    have hu : ∃ X, r.unit = Option.getD X (((env k d t).dests dw none).map fun _ => lm.toList.map fun l => (⟨l, .read .weak (.feed (.map A)) (told.unit 0 0)⟩ : Access Loc Nat .unit)) ∧
        ∀ us, X = some us → ∀ un ∈ us, ∀ b ∈ un, b.op.writes = true → ∀ l ∈ b.fp, ¬Par l := by
      refine ⟨_, h1u.symm, fun us hus un hun b hb hbw l hl => ?_⟩
      replace hus := bind_iff.1 hus
      obtain ⟨ps, -, hus⟩ := hus
      replace hus := bind_iff.1 hus
      obtain ⟨ls, -, hus⟩ := hus
      simp only [Env.dests, List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil] at hus
      replace hus := bind_iff.1 hus
      obtain ⟨u, hu, hus⟩ := hus
      replace hus := bind_iff.1 hus
      obtain ⟨_, hn, hus⟩ := hus
      cases hn
      cases hus
      obtain rfl := List.mem_singleton.1 hun
      replace hu := bind_iff.1 hu
      obtain ⟨ld, h7, hu⟩ := hu
      replace hu := bind_iff.1 hu
      obtain ⟨lf, h8, hu⟩ := hu
      replace hu := bind_iff.1 hu
      obtain ⟨sg, h9, hu⟩ := hu
      cases hu
      have loc : ∀ {ps : List (Option Nat × Nat)} {ls : List Loc}, (ps.mapM fun p => (some p.2 >>= fun a => (env k d t).locate dw 1 a)) = some ls → l ∈ ls → ¬Par l := fun h1 h2 => by
        obtain ⟨p, -, h3⟩ := mapM_mem h1 l h2; exact win_np h hw.1 h3
      simp only [List.mem_append] at hb
      rcases hb with ((hb | hb) | hb) | hb
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb; cases hbw
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · cases hbw
        · exact loc h7 hl
      · cases vm with
        | none => cases h9; cases hb
        | some m =>
          simp only [Option.mapM_some, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ite_false, Option.pure_def] at h9
          cases hq : (env k d t).mbar dw m with
          | none => rw [hq] at h9; cases h9
          | some l1 =>
            rw [hq] at h9; cases h9
            obtain rfl := List.mem_singleton.1 hb
            obtain ⟨j, -, h4⟩ := mem_bytes hq hl
            exact win_np h hw.1 h4
      · split at hb
        · cases hb
        · obtain rfl := List.mem_singleton.1 hb; exact loc h8 hl
    obtain ⟨X, hX, hw2⟩ := hu
    have feeds : ∀ b ∈ lm.toList.map fun l => (⟨l, .read .weak (.feed (.map A)) (told.unit 0 0)⟩ : Access Loc Nat .unit), b.op.writes = false := fun b hb => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hb; rfl
    rcases hh with ⟨st, h2, b, h3, rfl, -⟩ | ⟨un, h2, b, h3, rfl, hw3⟩
    · exfalso
      have : r.own = [r.own.headD []] ∨ r.own = [r.own.headD [], [.fail]] := by rcases h1 with h1 | h1 <;> rw [← h1] <;> simp [StepOut.fail]
      have hq : ∀ x ∈ r.own.headD [], ∃ c, x = .issue c := by
        rcases h1 with h1 | h1 <;> rw [← h1] <;> (simp only [StepOut.fail, List.headD_cons, List.cons_append]; intro x hx; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact ⟨_, rfl⟩)
      rcases this with h4 | h4 <;> rw [h4] at h2 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      · subst h2; obtain ⟨c, hc⟩ := hq _ h3; cases hc
      · rcases h2 with rfl | rfl
        · obtain ⟨c, hc⟩ := hq _ h3; cases hc
        · simp at h3
    · have hbw : b.op.writes = true := hw3.2 rfl
      rw [hX] at h2
      cases X with
      | some us => exact hw2 us rfl un h2 b h3 hbw l hl
      | none =>
        simp only [Option.getD_none, List.mem_map] at h2
        obtain ⟨_, -, rfl⟩ := h2
        rw [feeds _ h3] at hbw; cases hbw
  | commit a m =>
    cases m with
    | none => cases hw
    | some m =>
    obtain ⟨v, vm, us, -, -, h1, h2⟩ := N.rec_commit hln hv
    rcases hh with ⟨st, h3, b, h4, rfl, -⟩ | ⟨un, h3, b, h4, rfl, -⟩
    · rw [h2] at h3; rw [List.mem_singleton.1 h3] at h4
      obtain ⟨_, -, h5⟩ := List.mem_map.1 h4; cases h5
    · obtain ⟨⟨⟨dw, ad⟩, u⟩, h5, h6⟩ := mapM_mem h1 _ h3
      have hdw : dw = .cluster := by
        have := List.fst_mem_of_mem_zipIdx h5
        simp only [Env.dests, List.mem_map] at this
        obtain ⟨_, -, h⟩ := this; cases h; rfl
      subst hdw
      replace h6 := bind_iff.1 h6
      obtain ⟨a1, -, h6⟩ := h6
      replace h6 := bind_iff.1 h6
      obtain ⟨l1, h7, h6⟩ := h6
      cases h6
      rw [List.mem_singleton.1 h4] at hl
      exact byt rfl h7 hl
  | mma kd a o a1 aT b i ms sc en =>
    obtain ⟨x, ss, rs, ds, v, u, -, h2, h3, rfl⟩ := N.rec_mma hln hv
    rcases hh with ⟨st, h4, b, h5, rfl, -⟩ | ⟨un, h4, b, h5, rfl, hw3⟩
    · rw [List.mem_singleton.1 h4] at h5
      obtain ⟨_, -, h6⟩ := List.mem_map.1 h5; cases h6
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h4
      rw [List.mem_range] at hj
      obtain ⟨-, c, h6, h7⟩ := h3 j hj
      have hbw := hw3.2 rfl
      rcases List.mem_append.1 h5 with h5 | h5
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h5; cases hbw
      · split at h5
        · cases h5
        · obtain rfl := List.mem_singleton.1 h5
          obtain ⟨⟨r1, n1⟩, -, h8⟩ := mapM_mem h7 l hl
          replace h8 := bind_iff.1 h8
          obtain ⟨l1, h9, h8⟩ := h8
          exact side_np h h2 c (List.mem_of_getElem? h6) _ _ h8 (win_np h rfl h9)
  | tcCp sh a o q =>
    obtain ⟨v, w, dc, ss, -, -, -, h2, h3, -, h4⟩ := N.rec_cp hln hv
    rcases hh with ⟨st, h5, b, h6, rfl, -⟩ | ⟨un, h5, b, h6, rfl, hw3⟩
    · rw [h3] at h5; rw [List.mem_singleton.1 h5] at h6
      obtain ⟨_, -, h6⟩ := List.mem_map.1 h6; cases h6
    · obtain ⟨c, hc, q, -, ls, cs, u, rfl, -, xs, h7, h8⟩ := h4 un h5
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
      rcases h6 with rfl | rfl
      · have := hw3.2 rfl; cases this
      · exact tms_np h h2 hc (locs_np h rfl h7) h8 l hl
  | tcLd sh pk ds a o hh0 =>
    cases pk with
    | true => cases hw
    | false =>
    obtain ⟨v, ls, u, r1, -, -, rfl, told, pick, so, ok, h1⟩ := N.rec_tcLd hln hv
    rcases hh with ⟨st, h2, b, h3, rfl, hw3⟩ | ⟨un, h2, b, h3, rfl, hw3⟩
    · rcases List.mem_cons.1 h2 with rfl | h2
      · simp at h3
      · rcases meet_acc h1 (.inl ⟨st, h2, b, h3, rfl, hw3⟩) with h4 | ⟨_, h4, -⟩
        · rw [h4] at hl; rw [List.mem_singleton.1 hl]; exact ne.1 _ _ _ _
        · cases h4
    · rw [List.mem_singleton.1 h2] at h3
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 h3
      have := hw3.2 rfl; cases this
  | stmatrix n tr a xs =>
    obtain ⟨v, ws, told, pick, rest, so, -, h1, h2⟩ := N.rec_stm hln hv
    refine mt h1 fun st hst b hb hlb => ?_
    rcases h2 with rfl | ⟨ls, h2, rfl⟩
    · cases hst
    · rw [List.mem_singleton.1 hst] at hb
      obtain ⟨⟨fp, y⟩, h3, h4⟩ := List.mem_map.1 hb
      cases h4
      have h5 := (List.of_mem_zip h3).1
      obtain ⟨m, q, hq, o, off, -, -, -, h6⟩ := mem_cells h2 h5
      exact byt rfl h6 hlb
  | alloc a n =>
    obtain ⟨told, pick, h1⟩ := N.step_of hln hv
    simp only [Instr.step] at h1
    replace h1 := bind_iff.1 h1
    obtain ⟨vn, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨kk, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨la, hla, h1⟩ := h1
    obtain rfl := h.alloc_word t hla
    replace h1 := bind_iff.1 h1
    obtain ⟨x, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨ld, hld, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨ss, hss, h1⟩ := h1
    obtain ⟨rs, h2, h1⟩ := tcStep_iff h1
    have hand : ∀ p, (env k d t).pair = some p → ¬Par p.hand := fun p hp => by
      have : (env k d t).pair = some (pairOf k.clusters t.1) := by
        change (if d.paired then some (pairOf k.clusters t.1.val) else none) = _
        rw [h.dec.paired]; rfl
      obtain rfl := Option.some.inj (this.symm.trans hp)
      exact ne.2.2.2.2.2.1 _
    have hld' : ∀ l ∈ ld, ¬Par l := fun l hl => by
      obtain ⟨j, -, h4⟩ := mem_bytes hld hl; exact win_np h rfl h4
    have hrs : ∀ st ∈ rs, ∀ b : Access Loc Empty .thread, Ev.acc b ∈ st → ∀ l ∈ b.fp, ¬Par l := by
      have two : ∀ {l1 l2 : List (List (Ev Loc))}, (∀ st ∈ l1, ∀ b : Access Loc Empty .thread, Ev.acc b ∈ st → ∀ l ∈ b.fp, ¬Par l) → (∀ st ∈ l2, ∀ b : Access Loc Empty .thread, Ev.acc b ∈ st → ∀ l ∈ b.fp, ¬Par l) → ∀ st ∈ l1 ++ l2, ∀ b : Access Loc Empty .thread, Ev.acc b ∈ st → ∀ l ∈ b.fp, ¬Par l := fun h1 h2 st hst => (List.mem_append.1 hst).elim (h1 st) (h2 st)
      have one : ∀ {b0 : Access Loc Empty .thread}, (∀ l ∈ b0.fp, ¬Par l) → ∀ st ∈ [[Ev.acc b0]], ∀ b : Access Loc Empty .thread, Ev.acc b ∈ st → ∀ l ∈ b.fp, ¬Par l := fun h1 st hst b hb => by
        rw [List.mem_singleton.1 hst] at hb
        injection List.mem_singleton.1 hb with hb; subst hb; exact h1
      have hd : ∀ (f : Pair Loc → List (Ev Loc)), (∀ p, ∃ o, f p = [.acc ⟨[p.hand], o⟩]) → ∀ st ∈ (env k d t).pair.toList.map f, ∀ b : Access Loc Empty .thread, Ev.acc b ∈ st → ∀ l ∈ b.fp, ¬Par l := fun f hf st hst b hb l hl => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hst
        obtain ⟨o, ho⟩ := hf p
        rw [ho] at hb
        injection List.mem_singleton.1 hb with hb; subst hb
        rw [List.mem_singleton.1 hl]; exact hand p (Option.mem_toList.1 hp)
      split at h2
      · split at h2
        · cases h2
          exact two (two (two (hd _ fun p => ⟨_, rfl⟩) (one hld')) (hd _ fun p => ⟨_, rfl⟩)) (one fun l hl => by rw [List.mem_singleton.1 hl]; exact ne.1 _ _ _ _)
        · replace h2 := bind_iff.1 h2
          obtain ⟨_, -, h2⟩ := h2
          replace h2 := bind_iff.1 h2
          obtain ⟨cs, h4, h2⟩ := h2
          cases h2
          refine two (two (two (two (two (two (l1 := [_]) (l2 := [_]) (one ?_) (one ?_)) (hd _ fun p => ⟨_, rfl⟩)) (hd _ fun p => ⟨_, rfl⟩)) (one hld')) ?_) (one fun l hl => by rw [List.mem_singleton.1 hl]; exact ne.1 _ _ _ _)
          · intro l hl; rw [List.mem_singleton.1 hl]; exact ne.2.2.2.2.1 _ _
          · intro l hl
            obtain ⟨cl, h5, h6⟩ := List.mem_flatten.1 hl
            obtain ⟨c, hc, h7⟩ := mapM_mem h4 _ h5
            replace h7 := bind_iff.1 h7
            obtain ⟨sp, h8, h7⟩ := h7
            exact tms_np h hss hc (locs_np h rfl h8) h7 l h6
          · split
            · intro st hst; cases hst
            · exact hd _ fun p => ⟨_, rfl⟩
      · cases h2; intro st hst; cases hst
    refine mt h1 fun st hst b hb hlb => ?_
    rcases List.mem_append.1 hst with hst | hst
    · exact hrs st hst b hb l hlb
    · rw [List.mem_singleton.1 hst] at hb
      injection List.mem_singleton.1 hb with hb; subst hb
      rw [List.mem_singleton.1 hlb]; exact ne.1 _ _ _ _
  | dealloc a n =>
    obtain ⟨told, pick, h1⟩ := N.step_of hln hv
    simp only [Instr.step] at h1
    replace h1 := bind_iff.1 h1
    obtain ⟨vt, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨vn, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨kk, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨la, hla, h1⟩ := h1
    obtain rfl := h.alloc_word t hla
    obtain ⟨rs, h2, h1⟩ := tcStep_iff h1
    refine mt h1 fun st hst b hb hlb => ?_
    rcases List.mem_append.1 hst with hst | hst
    · split at h2
      · replace h2 := bind_iff.1 h2
        obtain ⟨cs, h3, h2⟩ := h2
        cases h2
        rw [List.mem_singleton.1 hst] at hb
        simp only [List.mem_cons, List.not_mem_nil, or_false, Ev.acc.injEq] at hb
        rcases hb with rfl | rfl
        · rw [List.mem_singleton.1 hlb]; exact ne.2.2.2.2.1 _ _
        · exact locs_np h rfl h3 l hlb
      · cases h2; cases hst
    · unfold Env.peerWait at hst
      split at hst
      · rw [List.mem_singleton.1 hst] at hb
        injection List.mem_singleton.1 hb with hb; subst hb
        rw [List.mem_singleton.1 hlb]; exact ne.2.2.2.2.1 _ _
      · cases hst
  | st sem sp n a xs =>
    obtain ⟨told, pick, h1⟩ := N.step_of hln hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨v, -, ls, h1, ys, -, rfl, -⟩ := h1
    rcases hh with ⟨st, h2, b, h3, rfl, -⟩ | ⟨_, h2, -⟩
    · rw [List.mem_singleton.1 h2] at h3
      obtain ⟨⟨l1, j⟩, h5, h6⟩ := List.mem_map.1 h3
      injection h6 with h6; subst h6
      exact elm hw h1 (List.of_mem_zip h5).1 hl
    · cases h2
  | atom sem sp n o x a xs =>
    obtain ⟨told, pick, h1⟩ := N.step_of hln hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨v, -, ls, h1, ys, -, _, -, rfl, -⟩ := h1
    rcases hh with ⟨st, h2, b, h3, rfl, -⟩ | ⟨_, h2, -⟩
    · rw [List.mem_singleton.1 h2] at h3
      injection List.mem_singleton.1 h3 with h3; subst h3
      exact byt hw h1 hl
    · cases h2
  | red sem sp n m o a xs =>
    obtain ⟨told, pick, h1⟩ := N.step_of hln hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨v, -, ls, h1, ys, -, _, -, rfl, -⟩ := h1
    rcases hh with ⟨st, h2, b, h3, rfl, -⟩ | ⟨_, h2, -⟩
    · rw [List.mem_singleton.1 h2] at h3
      obtain ⟨⟨l1, j⟩, h5, h6⟩ := List.mem_map.1 h3
      injection h6 with h6; subst h6
      exact elm hw h1 (List.fst_mem_of_mem_zipIdx h5) hl
    · cases h2
  | mbInit a n =>
    obtain ⟨v, ls, vn, c, -, h1, -, -, rfl⟩ := N.rec_init hln hv
    rcases hh with ⟨st, h2, b, h3, rfl, -⟩ | ⟨_, h2, -⟩
    · rw [List.mem_singleton.1 h2] at h3
      injection List.mem_singleton.1 h3 with h3; subst h3
      exact byt rfl h1 hl
    · cases h2
  | arrive sem sp x a n tx =>
    obtain ⟨v, ls, vn, c, vt, u, -, h1, -, -, -, rfl⟩ := N.rec_arrive hln hv
    rcases hh with ⟨st, h2, b, h3, rfl, -⟩ | ⟨_, h2, -⟩
    · rw [List.mem_singleton.1 h2] at h3
      injection List.mem_singleton.1 h3 with h3; subst h3
      exact byt hw h1 hl
    · cases h2
  | stAsync n a xs mb =>
    obtain ⟨v, q, ls, ys, lm, u, -, -, h1, -, h2, rfl⟩ := N.rec_async hln hv
    rcases hh with ⟨st, h3, b, h4, rfl, hw⟩ | ⟨un, h3, b, h4, rfl, hw⟩
    · rw [List.mem_singleton.1 h3] at h4; simp at h4
    · rw [List.mem_singleton.1 h3] at h4
      rcases List.mem_append.1 h4 with h4 | h4
      · obtain ⟨⟨l1, y⟩, h5, rfl⟩ := List.mem_map.1 h4
        exact elm rfl h1 (List.of_mem_zip h5).1 hl
      · rw [List.mem_singleton.1 h4] at hl; exact byt rfl h2 hl
  | waitLoop o0 sc x a ph q body p0 pos hint =>
    obtain ⟨v, ls, vq, u0, u1, -, -, -, rfl⟩ := N.rec_wait hln hv
    exfalso
    rcases hh with ⟨st, h2, b, h3, rfl, hw3⟩ | ⟨_, h2, -⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      have := hw3.2 rfl
      rcases h2 with rfl | rfl <;> (injection List.mem_singleton.1 h3 with h3; subst h3; cases this)
    · cases h2
  | spin sem sp n x a body p pos =>
    exfalso
    obtain ⟨told, pick, h1⟩ := N.step_of hln hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨v, -, ls, h1, _, -, _, -, rfl, -⟩ := h1
    rcases hh with ⟨st, h2, b, h3, rfl, hw3⟩ | ⟨_, h2, -⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      have := hw3.2 rfl
      rcases h2 with rfl | rfl <;> (injection List.mem_singleton.1 h3 with h3; subst h3; cases this)
    · cases h2
  | ld sem sp n ds a =>
    exfalso
    obtain ⟨v, ls, u, pk, -, -, rfl, -⟩ := N.rec_ld hln hv
    rcases hh with ⟨st, h2, b, h3, rfl, hw3⟩ | ⟨_, h2, -⟩
    · rw [List.mem_singleton.1 h2] at h3
      obtain ⟨_, -, h6⟩ := List.mem_map.1 h3
      injection h6 with h6; subst h6
      have := hw3.2 rfl; cases this
    · cases h2
  | prefetchMap a =>
    obtain ⟨told, pick, h1⟩ := N.step_of hln hv
    simp only [Instr.step] at h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    have h1 := (Prod.mk.inj (Option.some.inj h1)).1
    rw [← h1] at hh
    rcases hh with ⟨_, h, -⟩ | ⟨_, h, -⟩ <;> cases h
  | barWarp => obtain ⟨told, pick, h1⟩ := N.step_of hln hv; exact mt (barWarp_step h1) (by simp)
  | tcWait => obtain ⟨told, pick, h1⟩ := N.step_of hln hv; exact mt h1 (by simp)
  | shfl | vote | redux | elect =>
    obtain ⟨told, pick, h1⟩ := N.step_of hln hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    casesm* _ ∧ _, ∃ _, _ <;> exact mt (by assumption) (by simp)
  | cluArrive | cluWait =>
    obtain ⟨told, pick, h1⟩ := N.step_of hln hv
    simp only [Instr.step] at h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    refine mt h1 fun st hst b hb hlb => ?_
    rw [List.mem_singleton.1 hst] at hb
    injection List.mem_singleton.1 hb with hb; subst hb
    rw [List.mem_singleton.1 hlb]; exact ne.2.2.1 _ _
  | setmaxnreg =>
    obtain ⟨told, pick, h1⟩ := N.step_of hln hv
    simp only [Instr.step] at h1
    replace h1 := bind_iff.1 h1
    obtain ⟨la, hla, h1⟩ := h1
    cases hla
    refine mt h1 fun st hst b hb hlb => ?_
    rw [List.mem_singleton.1 hst] at hb
    injection List.mem_singleton.1 hb with hb; subst hb
    rw [List.mem_singleton.1 hlb]; exact ne.2.2.2.1 _ _
  | bar b n f =>
    cases f with
    | arrive | red => cases hw
    | sync =>
    obtain ⟨told, pick, h1⟩ := N.step_of hln hv
    simp only [Instr.step] at h1
    replace h1 := bind_iff.1 h1
    obtain ⟨id, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨_, -, h1⟩ := h1
    replace h1 := bind_iff.1 h1
    obtain ⟨⟨_, _, _⟩, -, h1⟩ := h1
    refine mt h1 fun st hst b hb hlb => ?_
    have : b.fp = [Loc.bar t.1 id] := by
      simp only [barEvs] at hst
      rcases List.mem_append.1 hst with hst | hst
      · rw [List.mem_singleton.1 hst] at hb
        injection List.mem_singleton.1 hb with hb; subst hb; rfl
      · split at hst
        · rw [List.mem_singleton.1 hst] at hb
          injection List.mem_singleton.1 hb with hb; subst hb; rfl
        · cases hst
    rw [this] at hlb
    rw [List.mem_singleton.1 hlb]; exact ne.2.1 _ _
  | trap => obtain ⟨told, pick, h1⟩ := N.step_of hln hv; cases h1
  | alu | approx | unpack | policy | bra | mapa =>
    exfalso
    obtain ⟨told, pick, h1⟩ := N.step_of hln hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    have hr0 : r = ⟨[], []⟩ := by casesm* _ ∧ _, ∃ _, _ <;> (symm; assumption)
    rw [hr0] at hh
    rcases hh with ⟨_, h, -⟩ | ⟨_, h, -⟩ <;> cases h
  | fence | groupCommit | launchDependents | asyncWait | exit =>
    exfalso
    obtain ⟨told, pick, h1⟩ := N.step_of hln hv
    simp only [Instr.step] at h1
    have h1 := (Prod.mk.inj (Option.some.inj h1)).1
    rw [← h1] at hh
    rcases hh with ⟨st, h2, b, h3, -⟩ | ⟨_, h, -⟩
    · rw [List.mem_singleton.1 h2] at h3; cases List.mem_singleton.1 h3
    · cases h
  | _ => cases hw

variable {W : World k d C}
namespace World

/-- **Where an access comes from**: a record that a step of its thread made, which holds it. -/
theorem source {e : W.E} {l : Loc} (hl : W.H.In e l) (hi : ¬W.H.IsInit e) {w : Bool} (hw : W.H.Writes e ↔ w = true) (hm : W.H.IsMemOp e) :
    ∃ (t : Thread k) (i : Nat) (rc : Rec) (fp : List Loc), (W.runs t)[i]? = some rc ∧ Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) ∧ Holds rc fp w ∧ l ∈ fp ∧ W.Past t i ∧ ∃ e0 j y, W.H.ev e0 = .own t (t, i) j y ∧ (e0 = e ∨ W.H.issueOf e = some e0) := by
  cases hev : W.H.ev e with
  | init l' v => exact absurd ⟨_, _, hev⟩ hi
  | own t r j x =>
    obtain ⟨i, n, rc, rfl, hr, hx⟩ := own_pos hev
    cases x with
    | acc b =>
      refine ⟨t, i, rc, b.fp, hr, valid_of_ev hev (by simp) hr, .inl ?_, ?_, past_of hev, e, j, _, hev, .inl rfl⟩
      · obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
        refine ⟨st, List.mem_of_getElem? h1, b, List.mem_of_getElem? h2, rfl, ?_⟩
        rw [← hw]
        simp only [Exec.Writes, Exec.acc?, hev]
        cases b with | mk fp op => cases op <;> simp [Op.writes, Op.mapR]
      · simp only [Exec.In, Exec.fp, hev] at hl; exact hl
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev] at hm
  | unit i0 b =>
    obtain ⟨t, n, u, j, rc, b0, x, hr, h1, h2, h3, h4, h5, h6, h7, -⟩ := unit_pos hev
    have hv : Valid (env k d t) (W.st t n) rc (W.st t (n + 1)) := by
      obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h1
      have N := W.nx hr
      rcases N.next with hv | hf
      · exact hv
      · rw [(N.fails rfl hf).1] at h8; simp at h8
    refine ⟨t, n, rc, b.fp, hr, hv, .inr ?_, ?_, past_of h2, i0, 0, x, h2, .inr (by simp [Exec.issueOf, hev])⟩
    · obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h1
      refine ⟨un, List.mem_of_getElem? h8, b0, List.mem_of_getElem? h9, h4.symm, ?_⟩
      rw [← h7, ← hw]
      simp only [Exec.Writes, Exec.acc?, hev]
      simp
    · simp only [Exec.In, Exec.fp, hev] at hl; exact hl

/-- A parameter's bytes keep what the host put there. -/
theorem par_init {w e : W.E} {n : String} {j : Nat} (h : W.H.rf w (.byte n none j) e) : W.H.IsInit w := by
  by_contra hi
  obtain ⟨hw, -, hl, -⟩ := W.ha.wf.rf_wf _ _ _ h
  obtain ⟨t, i, rc, fp, hr, hv, hh, hlf, -⟩ := source hl hi (w := true) (by simp [hw]) (.inr hw)
  exact par_kept W.set (W.nx hr) hv hh hlf ⟨_, _, rfl⟩
end World
end Lachesis.MegaMoe
