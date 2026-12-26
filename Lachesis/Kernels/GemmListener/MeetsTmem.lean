import Kernels.GemmListener.Sim

/-! # What the lines that allocate Tensor Memory, wait for others' and give it back do -/

namespace Lachesis.GemmListener
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- Stages of accesses and waits alone. -/
def Plain (rest : List (List (Ev Loc))) : Prop := ∀ st ∈ rest, ∀ y ∈ st, (∃ a, y = .acc a) ∨ ∃ a, y = .asyncWait a

/-! ## The pair -/

theorem leads (h : Setup k d) : (env k d t).leads = decide (ln t = 0) := by
  unfold Env.leads
  rw [h.lanes t, show (List.finRange 32).find? (fun k => full.testBit k.val) = some 0 by decide, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Option.some.injEq]
  exact ⟨fun e => (congrArg Fin.val e).symm, fun e => Fin.ext e.symm⟩

theorem hand_eq : (pairOf k.clusters t.1).hand = .hand (bl k t.1 (lead (rk k t.1))) := by
  unfold bl lead rk; rfl

theorem mate_eq (h : Setup k d) (c : Nat) : rk k c ^^^ 1 = mate (rk k c) := by
  have : ∀ r < 4, r ^^^ 1 = mate r := by decide
  exact this _ (h.rk_lt c)

theorem peer_cell (h : Setup k d) (r q : Nat) : (pairOf k.clusters t.1).peer (.cell t.1 r q) = some (.cell (bl k t.1 (mate (rk k t.1))) r q) := by
  change (peerCta k.clusters t.1).map _ = _
  rw [h.peer, mate_eq h]; rfl
theorem pool_eq (h : Setup k d) : (env k d t).alloc = some (pool k t.1) := by
  change some (if d.paired then _ else _) = _
  rw [h.dec.paired]; unfold pool bl lead rk; rfl

/-- The sides of the pair, as its first block sees them. -/
theorem sides_eq (h : Setup k d) : ∃ s0 s1 : Side Loc, (env k d t).sides = some [s0, s1] ∧ (rk k t.1 % 2 = 0 → s0.tm = some ∧ s1.tm = (pairOf k.clusters t.1).peer) := by
  refine ⟨_, _, by unfold Env.sides; rw [side_eq h, pair_eq h]; simp only [rank_window h, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, fun e => ?_⟩
  simp [e]

/-! ## The cells -/

/-- All of a block's cells from address 0. -/
theorem span_all : (env k d t).span 0 128 512 = some (cells t.1) := by
  unfold Env.span cells
  rw [show ((List.range 128).flatMap fun r => (List.range 512).map (tmemAt 0 r)) = (((List.range 128).flatMap fun r => (List.range 512).map fun q => (r, q)).map fun p => tmemAt 0 p.1 p.2) by
      rw [List.map_flatMap]; simp only [List.map_map]; rfl, List.mapM_map,
    show ((List.range 128).flatMap fun r => (List.range 512).map fun q => Loc.cell t.1 r q) = (((List.range 128).flatMap fun r => (List.range 512).map fun q => (r, q)).map fun p => Loc.cell t.1 p.1 p.2) by
      rw [List.map_flatMap]; simp only [List.map_map]; rfl]
  refine mapM_all fun p hp => ?_
  obtain ⟨r, hr, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  rw [List.mem_range] at hr hq
  have e1 : tmemAt 0 r q = r * 2 ^ 16 + q := by unfold tmemAt; omega
  have e2 : tmemLane (r * 2 ^ 16 + q) = r := by unfold tmemLane; omega
  have e3 : tmemCol (r * 2 ^ 16 + q) = q := by unfold tmemCol; omega
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) 1 (tmemAt 0 r q) = _
  simp only [e1, Vars.locateIn, e2, e3]
  rw [ite_eq_left (by unfold tmemLanes tmemCols; omega)]

/-- What lies behind an address is cells of the block. -/
theorem span_cell {a : Nat} {ls : List Loc} (hs : (env k d t).span a 128 512 = some ls) : ∀ l ∈ ls, ∃ p q, l = .cell t.1 p q := fun l hl => by
  obtain ⟨x, -, hx⟩ := mapM_mem hs l hl
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) 1 x = _ at hx
  simp only [Vars.locateIn] at hx
  split at hx
  · cases hx; exact ⟨_, _, rfl⟩
  · cases hx

/-- Only address 0 has 512 columns behind it. -/
theorem span_zero {a : Nat} {ls : List Loc} (hs : (env k d t).span a 128 512 = some ls) : a % 2 ^ 32 = 0 := by
  have key (r q : Nat) (hr : r < 128) (hq : q < 512) : tmemLane (tmemAt a r q) < 128 ∧ tmemCol (tmemAt a r q) < 512 := by
    unfold Env.span at hs
    obtain ⟨h1, h2⟩ := Front.mapM_getElem? hs
    have hm : tmemAt a r q ∈ (List.range 128).flatMap fun r => (List.range 512).map (tmemAt a r) := List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    have := h2 i
    rw [hi, Option.bind_some, List.getElem?_eq_getElem (by rw [h1]; exact (List.getElem?_eq_some_iff.1 hi).1)] at this
    change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) 1 _ = _ at this
    simp only [Vars.locateIn] at this
    split at this
    · assumption
    · cases this
  have h1 := key 0 0 (by decide) (by decide)
  have h2 := key 0 511 (by decide) (by decide)
  have h3 := key 127 0 (by decide) (by decide)
  unfold tmemAt tmemLane tmemCol at h1 h2 h3
  omega

theorem span_of_zero {a : Nat} (ha : a % 2 ^ 32 = 0) : (env k d t).span a 128 512 = some (cells t.1) := by
  rw [← span_all (k := k) (d := d) (t := t)]
  have : tmemAt a = tmemAt 0 := by funext r q; unfold tmemAt; omega
  unfold Env.span; simp only [this]

theorem cells_peer (h : Setup k d) : (cells t.1).mapM (pairOf k.clusters t.1).peer = some (cells (bl k t.1 (mate (rk k t.1)))) := by
  have e (c : Nat) : cells c = (((List.range 128).flatMap fun r => (List.range 512).map fun q => (r, q)).map fun p => Loc.cell c p.1 p.2) := by
    unfold cells; rw [List.map_flatMap]; simp only [List.map_map]; rfl
  rw [e t.1, e (bl _ _ _), List.mapM_map]
  exact mapM_all fun p _ => peer_cell h p.1 p.2

/-! ## The lines -/

section
variable {env : Env Reg Loc} {s : State} {a e : Src Reg} {A : Nat} {mine : Fp} {la : Loc} {s0 s1 : Side Loc} {p : Pair Loc}

theorem tail_step (ha : s.val env a = some A) (he : s.val env e = some 512) (hl4 : env.bytes (.sp .shared) 4 4 A = some mine) (hs : env.sides = some [s0, s1]) (hal : env.alloc = some la) (hl : env.leads = false) (h32 : env.peers full = 32) (told : Told) (pick : Pick) :
    Instr.step env s told pick (.alloc a e) = meetStep env s (.alloc a e) (Nat.pair 512 A) false told pick [[.acc ⟨[env.meet full s.meets], .read .weak (.wait (.reached 33)) (told.own 6)⟩]] (some s) (ArgOk (Nat.pair 512 A) told.ins) := by
  simp only [Instr.step, ha, he, show nUnits 512 = some 16 from rfl, hal, hl4, hs, h32, Option.bind_eq_bind, Option.bind_some, tcStep, hl]; rfl

theorem odd_step (ha : s.val env a = some A) (he : s.val env e = some 512) (hl4 : env.bytes (.sp .shared) 4 4 A = some mine) (hs : env.sides = some [s0, s1]) (hal : env.alloc = some la) (hl : env.leads = true) (h32 : env.peers full = 32)
    (hp : env.pair = some p) (h1 : env.side = 1) (told : Told) (pick : Pick) :
    Instr.step env s told pick (.alloc a e) = meetStep env s (.alloc a e) (Nat.pair 512 A) false told pick
      [[.acc ⟨[p.hand], .read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) (told.own 7)⟩], [.acc ⟨mine, .write .weak (32 * ((told.own 7).loaded 1 0 - 1))⟩], [.acc ⟨[p.hand], .write (.strong .relaxed .cluster) 0⟩],
        [.acc ⟨[env.meet full s.meets], .rmw .weak .rendezvousArrive none (told.own 5)⟩], [.acc ⟨[env.meet full s.meets], .read .weak (.wait (.reached 33)) (told.own 6)⟩]] (some s) (ArgOk (Nat.pair 512 A) told.ins) := by
  simp only [Instr.step, ha, he, show nUnits 512 = some 16 from rfl, hal, hl4, hs, h32, Option.bind_eq_bind, Option.bind_some, tcStep, hl, hp, h1, beq_self_eq_true, ↓reduceIte, Option.toList_some, List.map_cons, List.map_nil, Option.pure_def]; rfl

theorem even_step (ha : s.val env a = some A) (he : s.val env e = some 512) (hl4 : env.bytes (.sp .shared) 4 4 A = some mine) (hs : env.sides = some [s0, s1]) (hal : env.alloc = some la) (hl : env.leads = true) (h32 : env.peers full = 32)
    (hp : env.pair = some p) (h1 : env.side = 0) (told : Told) (pick : Pick) (hf : (Cond.room 16).eval (told.own 2) = some true → (told.own 2).fits (pick.num 0) 16) :
    Instr.step env s told pick (.alloc a e) = ((env.span (32 * pick.num 0) 128 512).bind (·.mapM s0.tm)).bind fun c0 => ((env.span (32 * pick.num 0) 128 512).bind (·.mapM s1.tm)).bind fun c1 =>
      meetStep env s (.alloc a e) (Nat.pair 512 A) false told pick
        ([[.acc ⟨[la], .rmw .weak (.alloc (pick.num 0) 16) (some (.wait (.room 16))) (told.own 2)⟩],
          [.acc ⟨c0 ++ c1, .rmw .weak (.alloc (pick.num 0) 16) none (told.own 4)⟩], [.acc ⟨[p.hand], .read (.strong .relaxed .cluster) (.wait (.cmp .eq 8 false 0 false)) (told.own 7)⟩], [.acc ⟨[p.hand], .write (.strong .relaxed .cluster) (pick.num 0 + 1)⟩], [.acc ⟨mine, .write .weak (32 * pick.num 0)⟩]] ++
          (if pick.num 1 = 0 then [] else [[.acc ⟨[p.hand], .read (.strong .relaxed .cluster) (.wait (.cmp .eq 8 false 0 false)) (told.own 8)⟩]]) ++
          [[.acc ⟨[env.meet full s.meets], .rmw .weak .rendezvousArrive none (told.own 5)⟩], [.acc ⟨[env.meet full s.meets], .read .weak (.wait (.reached 33)) (told.own 6)⟩]]) (some s) (ArgOk (Nat.pair 512 A) told.ins) := by
  have hg : (guard ((Cond.room 16).eval (told.own 2) = some true → (told.own 2).fits (pick.num 0) 16) : Option Unit) = some () := ite_eq_left hf
  simp only [Instr.step, ha, he, show nUnits 512 = some 16 from rfl, hal, hl4, hs, h32, Option.bind_eq_bind, Option.bind_some, tcStep, hl, hp, h1, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, Option.toList_some, List.map_cons, List.map_nil, Option.pure_def, List.mapM_cons, List.mapM_nil, hg,
    show env.span (unitCols * pick.num 0) tmemLanes (unitCols * 16) = env.span (32 * pick.num 0) 128 512 from rfl]
  generalize env.span (32 * pick.num 0) 128 512 = S
  cases (S.bind fun x => List.mapM s0.tm x) with
  | none => rfl
  | some _ => cases (S.bind fun x => List.mapM s1.tm x) with
    | none => rfl
    | some _ => simp

/-- A base must fit what was read, where one does. -/
theorem even_stuck (ha : s.val env a = some A) (he : s.val env e = some 512) (hl4 : env.bytes (.sp .shared) 4 4 A = some mine) (hs : env.sides = some [s0, s1]) (hal : env.alloc = some la) (hl : env.leads = true)
    (h1 : env.side = 0) (told : Told) (pick : Pick) (hf : ¬((Cond.room 16).eval (told.own 2) = some true → (told.own 2).fits (pick.num 0) 16)) : Instr.step env s told pick (.alloc a e) = none := by
  simp only [Instr.step, ha, he, show nUnits 512 = some 16 from rfl, hal, hl4, hs, Option.bind_eq_bind, Option.bind_some, tcStep, hl, h1, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, guard, hf]; rfl
end

/-- **The allocation**: a lane has a step on what it is told, unless it picks other columns than all, or some that do not fit where others do. -/
theorem alloc_step (h : Setup k d) {s : State} {x y : Src Reg} {q : St} {pc : Nat} (ha : s.val (env k d t) x = some (adr (rk k t.1) ptrAt)) (hb : s.val (env k d t) y = some 512) (told : Told) (pick : Pick) :
    ¬(pick.num 0 = 0 ∧ (Cond.room 16).eval (told.own 2) ≠ some true) ∧ Instr.step (env k d t) s told pick (.alloc x y) = none ∨
      ∃ rest, Instr.step (env k d t) s told pick (.alloc x y) = meetStep (env k d t) s (.alloc x y) (Nat.pair 512 (adr (rk k t.1) ptrAt)) false told pick rest (some s) (ArgOk (Nat.pair 512 (adr (rk k t.1) ptrAt)) told.ins) ∧ Plain rest ∧
        Did k d t.1 (wp t) (ln t) pc s.meets .alloc q ⟨met t.1 (wp t) s.meets pc (Nat.pair 512 (adr (rk k t.1) ptrAt)) false told ++ rest, []⟩ (s.meets + 1) q := by
  have hl4 : (env k d t).bytes (.sp .shared) 4 4 (adr (rk k t.1) ptrAt) = some (by_ t.1 ptrAt 4) := by rw [by_]; exact h.bytesOwn t (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s0, s1, hs, hs'⟩ := sides_eq (t := t) h
  have hal := pool_eq (t := t) h
  have hsd := side_eq (t := t) h
  have hl := leads (t := t) h
  have hself : bl k t.1 (rk k t.1) = t.1 := h.bl_rk t.1.isLt
  by_cases h0 : ln t = 0
  · rw [h0, decide_eq_true rfl] at hl
    rcases Nat.mod_two_eq_zero_or_one (rk k t.1) with e | e
    · obtain ⟨e0, e1⟩ := hs' e
      by_cases hf : (Cond.room 16).eval (told.own 2) = some true → (told.own 2).fits (pick.num 0) 16
      swap
      · exact .inl ⟨fun e => hf fun h => (e.2 h).elim, even_stuck ha hb hl4 hs hal hl (hsd.trans e) told pick hf⟩
      rw [even_step ha hb hl4 hs hal hl (h.peers t) (pair_eq h) (hsd.trans e) told pick hf, e0, e1]
      by_cases hz : 32 * pick.num 0 % 2 ^ 32 = 0
      · refine .inr ?_
        rw [span_of_zero hz, Option.bind_some, Option.bind_some, cells_peer h, show (cells t.1).mapM some = some (cells t.1) by simpa using mapM_all (g := id) (l := cells t.1) (f := some) fun _ _ => rfl, Option.bind_some, Option.bind_some, hand_eq,
          show lead (rk k t.1) = rk k t.1 by unfold lead; omega, hself, show mate (rk k t.1) = rk k t.1 + 1 by unfold mate; rw [ite_eq_left e],
          show (env k d t).meet full s.meets = .meet t.1 (wp t) full s.meets from rfl]
        have D := Did.allocEven (k := k) (d := d) (c := t.1) (w := wp t) (l := ln t) (p := pc) (m := s.meets) (q := q) (told := told) (v0 := told.own 2) (u := told.own 4) (x := told.own 5) (v := told.own 6) (y := told.own 7) (y' := told.own 8) (blk := pick.num 1 != 0) h0 e hz hf
        refine ⟨_, rfl, ?_, ?_⟩
        · by_cases hb : pick.num 1 = 0 <;> simp [Plain, hb]
        · by_cases hb : pick.num 1 = 0 <;> simpa [handWait, handPut, ptrPut, allocAgain, allocLast, hb] using D
      · refine .inl ⟨fun e => hz (by rw [e.1]; rfl), ?_⟩
        cases hS : (env k d t).span (32 * pick.num 0) 128 512 with
        | none => rfl
        | some S => exact (hz (span_zero hS)).elim
    · refine .inr ⟨_, odd_step ha hb hl4 hs hal hl (h.peers t) (pair_eq h) (hsd.trans e) told pick, by simp [Plain], ?_⟩
      rw [hand_eq, show lead (rk k t.1) = rk k t.1 - 1 by unfold lead; omega]
      exact .allocOdd h0 e rfl
  · rw [decide_eq_false h0] at hl
    exact .inr ⟨_, tail_step ha hb hl4 hs hal hl (h.peers t) told pick, by simp [Plain], .allocLane h0⟩

theorem relinquish_step (h : Setup k d) {s : State} (told : Told) (pick : Pick) : Instr.step (env k d t) s told pick .relinquish = meetStep (env k d t) s .relinquish 0 false told pick
    ((if ln t = 0 then [[.acc ⟨[pool k t.1], .rmw .weak (.relinquish (rk k t.1 % 2)) none (told.own 2)⟩]] else []) ++ if pick.num 0 != 0 then [[.acc ⟨[pool k t.1], .read .weak (.wait (.relinquished (1 - rk k t.1 % 2))) (told.own 3)⟩]] else []) (some s) (ArgOk 0 told.ins) := by
  simp only [Instr.step, pool_eq h, side_eq h, pair_eq h, Env.peerWait, Option.isSome_some, Bool.and_true, Option.bind_eq_bind, Option.bind_some, tcStep, leads h, decide_eq_true_eq]
  split <;> rfl

/-- The return of the columns from `A` on: a step only if they are the block's, where the lane is the one that leads. -/
theorem dealloc_step (h : Setup k d) {s : State} {x y : Src Reg} {A : Nat} (ha : s.val (env k d t) x = some A) (hb : s.val (env k d t) y = some 512) (told : Told) (pick : Pick) :
    ln t = 0 ∧ (env k d t).span A 128 512 = none ∧ Instr.step (env k d t) s told pick (.dealloc x y) = none ∨ ∃ mine, (ln t = 0 → (env k d t).span A 128 512 = some mine) ∧
      Instr.step (env k d t) s told pick (.dealloc x y) = meetStep (env k d t) s (.dealloc x y) (Nat.pair 512 A) false told pick
        ((if ln t = 0 then [[.acc ⟨[pool k t.1], .rmw .weak (.dealloc (rk k t.1 % 2) A 16) none (told.own 2)⟩, .acc ⟨mine, .rmw .weak (.dealloc (rk k t.1 % 2) A 16) none (told.own 3)⟩]] else []) ++
          if pick.num 0 != 0 then [[.acc ⟨[pool k t.1], .read .weak (.wait (.freed (1 - rk k t.1 % 2) A 16)) (told.own 4)⟩]] else []) (some s) (ArgOk (Nat.pair 512 A) told.ins) := by
  simp only [Instr.step, ha, hb, show nUnits 512 = some 16 from rfl, pool_eq h, side_eq h, pair_eq h, Env.peerWait, Option.isSome_some, Bool.and_true, Option.bind_eq_bind, Option.bind_some, tcStep, leads h, decide_eq_true_eq,
    show (env k d t).span A tmemLanes (unitCols * 16) = (env k d t).span A 128 512 from rfl]
  by_cases h0 : ln t = 0
  · cases hS : (env k d t).span A 128 512 with
    | none => exact .inl ⟨h0, rfl, by simp [h0]⟩
    | some S => exact .inr ⟨S, fun _ => rfl, by simp only [h0, ↓reduceIte]; rfl⟩
  · exact .inr ⟨[], fun e => (h0 e).elim, by simp only [h0, ↓reduceIte]⟩

end Lachesis.GemmListener
