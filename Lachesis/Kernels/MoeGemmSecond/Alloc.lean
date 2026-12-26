import Kernels.MoeGemmSecond.Meets3

/-! # The rules for the allocation of Tensor Memory and its return -/

namespace Lachesis.MoeGemmSecond
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

section
variable {n pc m cl : Nat} {b b' : Regs} {F F' : List Entry}

theorem pair_eq (h : Setup k d) : (env k d t).pair = some (pairOf k.clusters t.1) := by
  change (if d.paired then _ else _) = _
  rw [h.dec.paired]; rfl

theorem hand_eq (h : Setup k d) : (pairOf k.clusters t.1).hand = .hand (ld t.1) := by
  have := h.cta t
  change Loc.hand (k.clusters.cta t.1 (k.clusters.rank t.1 - k.clusters.rank t.1 % 2)) = _
  rw [h.rank this, show t.1.val % 2 - t.1.val % 2 % 2 = 0 by omega, h.ctaOf this Nat.two_pos]; rfl

/-- The other block of a pair. -/
def mate (c : Nat) : Nat := ld c + (1 - c % 2)

theorem peer_cell (h : Setup k d) (r q : Nat) : (pairOf k.clusters t.1).peer (.cell t.1 r q) = some (.cell (mate t.1) r q) := by
  change (peerCta k.clusters t.1).map _ = _
  rw [h.peer (h.cta t)]; rfl
theorem alloc_eq (h : Setup k d) : (env k d t).alloc = some (pairAlloc t.1) := by
  change some (if d.paired then Loc.alloc (k.clusters.cta t.1 (k.clusters.rank t.1 - k.clusters.rank t.1 % 2)) 2 else _) = _
  rw [h.dec.paired, h.rank (h.cta t), show t.1.val % 2 - t.1.val % 2 % 2 = 0 by omega, h.ctaOf (h.cta t) Nat.two_pos]; rfl

theorem rank_window (h : Setup k d) : (env k d t).rank (env k d t).window = some (t.1.val % 2) := by
  have e (r) (hr : r < 2) : (env k d t).mapa (env k d t).window r = some (r * 2 ^ 24) := by
    have := h.mapa t (c := t.1) (r := r) (x := 0) (by decide) hr
    rw [Nat.add_zero, Nat.add_zero] at this
    rw [h.window t]; exact this
  unfold Env.rank
  rw [List.find?_range_eq_some]
  refine ⟨?_, List.mem_range.2 (by omega), fun j hj => ?_⟩
  · rw [e _ (Nat.mod_lt _ Nat.two_pos), h.window t]; exact beq_self_eq_true _
  · rw [e j (by omega), h.window t, beq_eq_false_iff_ne.2]; · rfl
    rw [Ne, Option.some.injEq]; omega

theorem side_eq (h : Setup k d) : (env k d t).side = t.1.val % 2 := by
  unfold Env.side; rw [pair_eq h, rank_window h]; simp

/-- What the pair's two blocks are to a thread. -/
theorem sides_eq (h : Setup k d) : ∃ s0 s1 : Side Loc, (env k d t).sides = some [s0, s1] ∧
    (∀ c, ld c = ld t.1 → ∀ o < 213820, s0.sh (adr c o) = some (.cluster, adr (ld t.1) o) ∧ s1.sh (adr c o) = some (.cluster, adr (ld t.1 + 1) o)) ∧
    (∀ r q, s0.tm (.cell t.1 r q) = some (.cell (ld t.1) r q) ∧ s1.tm (.cell t.1 r q) = some (.cell (ld t.1 + 1) r q)) := by
  have hr := rank_window (t := t) h
  refine ⟨_, _, by unfold Env.sides; rw [pair_eq h, side_eq h]; simp only [hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_, ?_⟩
  · intro c hc o ho
    have hw (r : Nat) (hr : r < 2) : (env k d t).mapa (adr c o) r = some (r * 2 ^ 24 + (1024 + o)) := by
      rw [adr_own]; exact h.mapa t (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ho 1024) (by decide)) hr
    have e1 : route true (t.1.val % 2) 0 = 0 := by unfold route; simp
    have e2 : route true (t.1.val % 2) 1 = 1 := by unfold route; simp
    simp only [e1, e2, hw 0 Nat.two_pos, hw 1 Nat.one_lt_two, Option.map_some]
    refine ⟨by rw [adr_lead], ?_⟩
    rw [adr_own (ld t.1 + 1), show (ld t.1 + 1) % 2 = 1 by unfold ld; omega]
  · intro r q
    rcases Nat.mod_two_eq_zero_or_one t.1.val with e | e
    · have e1 : ld t.1 = t.1 := by unfold ld; omega
      have e2 : mate t.1 = ld t.1 + 1 := by unfold mate; omega
      have p := peer_cell (t := t) h r q
      rw [e2] at p; simp only [e]; rw [show Loc.cell (ld t.1) r q = .cell t.1 r q by rw [e1]]; exact ⟨rfl, p⟩
    · have e1 : ld t.1 + 1 = t.1 := by unfold ld; omega
      have e2 : mate t.1 = ld t.1 := by unfold mate; omega
      have p := peer_cell (t := t) h r q
      rw [e2] at p; simp only [e]; rw [e1]; exact ⟨p, rfl⟩

theorem cell_loc {a r q : Nat} (hr : r < 128) (hq : q < 512) (ha : a < 2 ^ 16) (e : a = 0) : (env k d t).locate (.sp .tmem) 1 (tmemAt a r q) = some (.cell t.1 r q) := by
  subst e
  have e1 : tmemAt 0 r q = r * 2 ^ 16 + q := by unfold tmemAt; omega
  have e2 : tmemLane (r * 2 ^ 16 + q) = r := by unfold tmemLane; omega
  have e3 : tmemCol (r * 2 ^ 16 + q) = q := by unfold tmemCol; omega
  rw [e1]
  change (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 (.sp .tmem) 1 _ = _
  simp only [Vars.locateIn, e2, e3]
  rw [ite_eq_left (by unfold tmemLanes tmemCols; omega)]

/-- All of a block's cells from address 0. -/
theorem span_all : (env k d t).span 0 128 512 = some (cells t.1) := by
  unfold Env.span cells
  have : ((List.range 128).flatMap fun r => (List.range 512).map (tmemAt 0 r)) = (((List.range 128).flatMap fun r => (List.range 512).map fun q => (r, q)).map fun p => tmemAt 0 p.1 p.2) := by
    rw [List.map_flatMap]; simp only [List.map_map]; rfl
  rw [this, List.mapM_map]
  rw [show ((List.range 128).flatMap fun r => (List.range 512).map fun q => Loc.cell t.1 r q) = (((List.range 128).flatMap fun r => (List.range 512).map fun q => (r, q)).map fun p => Loc.cell t.1 p.1 p.2) by
    rw [List.map_flatMap]; simp only [List.map_map]; rfl]
  refine mapM_all fun p hp => ?_
  obtain ⟨r, hr, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact cell_loc (List.mem_range.1 hr) (List.mem_range.1 hq) (by decide) rfl

/-- Only address 0 has 512 columns behind it. -/
theorem span_zero {a : Nat} {ls : List Loc} (hs : (env k d t).span a 128 512 = some ls) : a % 2 ^ 32 = 0 := by
  have key (r q : Nat) (hr : r < 128) (hq : q < 512) : tmemLane (tmemAt a r q) < 128 ∧ tmemCol (tmemAt a r q) < 512 := by
    unfold Env.span at hs
    obtain ⟨h1, h2⟩ := Front.mapM_getElem? hs
    have hm : tmemAt a r q ∈ (List.range 128).flatMap fun r => (List.range 512).map (tmemAt a r) := List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    have := h2 i
    rw [hi, Option.bind_some] at this
    have hi' : i < ls.length := by rw [h1]; exact (List.getElem?_eq_some_iff.1 hi).1
    rw [List.getElem?_eq_getElem hi'] at this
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

theorem cells_side (h : Setup k d) {s0 s1 : Side Loc} (ht : ∀ r q, s0.tm (.cell t.1 r q) = some (.cell (ld t.1) r q) ∧ s1.tm (.cell t.1 r q) = some (.cell (ld t.1 + 1) r q)) :
    (cells t.1).mapM s0.tm = some (cells (ld t.1)) ∧ (cells t.1).mapM s1.tm = some (cells (ld t.1 + 1)) := by
  have e (c : Nat) : cells c = (((List.range 128).flatMap fun r => (List.range 512).map fun q => (r, q)).map fun p => Loc.cell c p.1 p.2) := by
    unfold cells; rw [List.map_flatMap]; simp only [List.map_map]; rfl
  rw [e t.1, e (ld t.1), e (ld t.1 + 1), List.mapM_map, List.mapM_map]
  exact ⟨mapM_all fun p _ => (ht p.1 p.2).1, mapM_all fun p _ => (ht p.1 p.2).2⟩

/-- What the lane that leads does in the allocation, on what it is told and picks: in the pair's second block it hears the address and stores it; in the first it takes the columns, tells the other and stores it. -/
def leadAlloc (r1 : Bool) (word : Loc) (hand : Loc) (mine : Fp) (meet : Loc) (sp : Nat → Option Fp) (tm0 tm1 : Loc → Option Loc) (told : Told) (pick : Pick) : Option (List (List (Ev Loc))) :=
  let wait (c : Cmp) (j : Nat) : List (Ev Loc) := [.acc ⟨[hand], .read (.strong .relaxed .cluster) (.wait (.cmp c 8 false 0 false)) (told.own j)⟩]
  let put (x : Nat) : List (Ev Loc) := [.acc ⟨[hand], .write (.strong .relaxed .cluster) x⟩]
  let last : List (Ev Loc) := [.acc ⟨[meet], .rmw .weak .rendezvousArrive none (told.own 5)⟩]
  let B := if r1 then (told.own 7).loaded 1 0 - 1 else pick.num 0
  if r1 then some ([wait .ne 7] ++ [[.acc ⟨mine, .write .weak (32 * B)⟩]] ++ [put 0] ++ [last])
  else (guard ((Cond.room 16).eval (told.own 2) = some true → (told.own 2).fits B 16) : Option Unit).bind fun _ => ((sp (32 * B)).bind (·.mapM tm0)).bind fun c0 => ((sp (32 * B)).bind (·.mapM tm1)).bind fun c1 =>
    some ([[.acc ⟨[word], .rmw .weak (.alloc B 16) (some (.wait (.room 16))) (told.own 2)⟩]] ++ [[.acc ⟨[c0, c1].flatten, .rmw .weak (.alloc B 16) none (told.own 4)⟩]] ++
      [wait .eq 7] ++ [put (B + 1)] ++ [[.acc ⟨mine, .write .weak (32 * B)⟩]] ++ (if pick.num 1 = 0 then [] else [wait .eq 8]) ++ [last])

theorem alloc_step {env : Env Reg Loc} {s : State} {a e : Src Reg} {A r : Nat} {mine : Fp} {la : Loc} {s0 s1 : Side Loc} {p : Pair Loc} (ha : s.val env a = some A) (he : s.val env e = some 512) (hl4 : env.bytes (.sp .shared) 4 4 A = some mine)
    (hs : env.sides = some [s0, s1]) (hp : env.pair = some p) (hr : env.side = r) (hal : env.alloc = some la) (h32 : env.peers full = 32)
    (told : Told) (pick : Pick) : Instr.step env s told pick (.alloc a e) =
      (if env.leads then leadAlloc (r == 1) la p.hand mine (env.meet full s.meets) (fun x => env.span x 128 512) s0.tm s1.tm told pick else some []).bind fun r =>
        meetStep env s (.alloc a e) (Nat.pair 512 A) false told pick (r ++ [[.acc ⟨[env.meet full s.meets], .read .weak (.wait (.reached 33)) (told.own 6)⟩]]) (some s) (ArgOk (Nat.pair 512 A) told.ins) := by
  simp only [Instr.step, ha, he, show nUnits 512 = some 16 from rfl, hal, hl4, hs, hp, hr, h32, Option.bind_eq_bind, Option.bind_some, tcStep]
  congr 1
  cases env.leads with
  | false => rfl
  | true =>
    simp only [↓reduceIte, leadAlloc]
    cases hb : (r == 1) with
    | true => simp only [↓reduceIte, Option.toList_some, List.map_cons, List.map_nil, Option.pure_def]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.toList_some, List.map_cons, List.map_nil, Option.pure_def, List.mapM_cons, List.mapM_nil]
      rw [show env.span (unitCols * pick.num 0) tmemLanes (unitCols * 16) = env.span (32 * pick.num 0) 128 512 from rfl]
      generalize env.span (32 * pick.num 0) 128 512 = S
      cases (guard ((Cond.room 16).eval (told.own 2) = some true → (told.own 2).fits (pick.num 0) 16) : Option Unit) with
      | none => rfl
      | some _ => cases (S.bind fun x => List.mapM s0.tm x) with
        | none => rfl
        | some _ => cases (S.bind fun x => List.mapM s1.tm x) with
          | none => rfl
          | some _ => rfl

/-- The allocation. -/
theorem Go.alloc (h : Setup k d) {ph q mm p : Nat} {a e : Src Reg} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .alloc a e)) (hm : mm = m) (e1 : p = pc) (ha : opd (win t) b a = some (adr t.1 ptrAt)) (he : opd (win t) b e = some 512)
    (cont : Go k d t n (pc + 1) (m + 1) cl b F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .alloc p⟩ :: F) := by
  subst e1
  have hl4 := four h t (show ptrAt + 4 ≤ smBytes by decide) (show ptrAt % 4 = 0 by decide)
  obtain ⟨s0, s1, hs, -, ht⟩ := sides_eq (t := t) h
  have key (s : State) (hs' : At s p m cl b) (told : Told) (pick : Pick) := alloc_step (hs'.kn.opd (h.text t) ha) (hs'.kn.opd (h.text t) he) hl4 hs (pair_eq h) (side_eq h) (alloc_eq h) (h.peers t) told pick
  obtain ⟨c0, c1⟩ := cells_side h ht
  have h0 : (env k d t).span (32 * 0) 128 512 = some (cells t.1) := span_all
  have lead (told : Told) (pick : Pick) {r} (hr : leadAlloc (t.1.val % 2 == 1) (pairAlloc t.1) (pairOf k.clusters t.1).hand (by_ t.1 ptrAt 4) (.meet t.1 (wp t) full m) (fun x => (env k d t).span x 128 512) s0.tm s1.tm told pick = some r) :
      ∀ {w' : Val}, ln t = 0 → Did k d t.1 (wp t) (ln t) m (.alloc p) ⟨met t.1 (wp t) m p (Nat.pair 512 (adr t.1 ptrAt)) false told ++ (r ++ [allocLast t.1 (wp t) m w']), []⟩ := by
    intro w' hl
    rw [hand_eq h] at hr
    unfold leadAlloc at hr
    rcases Nat.mod_two_eq_zero_or_one t.1.val with e | e
    · rw [e] at hr
      simp only [show ((0 == 1) = true) = False by decide, ↓reduceIte, Option.bind_eq_some_iff] at hr
      obtain ⟨_, hg, _, ⟨S, hS, h2⟩, _, ⟨S', hS', h3⟩, hr⟩ := hr
      have hfit := (Option.guard_eq_some' _).1 hg
      cases hS.symm.trans hS'
      have hz := span_zero hS
      have hS0 : S = cells t.1 := by
        have : (env k d t).span (32 * pick.num 0) 128 512 = (env k d t).span (32 * 0) 128 512 := by
          have : tmemAt (32 * pick.num 0) = tmemAt (32 * 0) := by funext r q; unfold tmemAt; omega
          unfold Env.span; simp only [this]
        rw [this, h0] at hS; exact (Option.some.inj hS).symm
      subst hS0
      cases c0.symm.trans h2
      cases c1.symm.trans h3
      cases hr
      have eL : MoeGemmSecond.ld t.1 = t.1 := by unfold MoeGemmSecond.ld; omega
      have D := Did.allocEven (k := k) (d := d) (c := t.1) (w := wp t) (l := ln t) (m := m) (site := p) (told := told) (v0 := told.own 2) (u := told.own 4) (x := told.own 5) (v := w') (y := told.own 7) (y' := told.own 8) (blk := pick.num 1 != 0) hl e hz hfit
      rw [eL] at D ⊢
      by_cases hb : pick.num 1 = 0
      · simpa [handWait, handPut, ptrPut, allocAgain, hb] using D
      · simpa [handWait, handPut, ptrPut, allocAgain, hb] using D
    · rw [e] at hr
      simp only [show ((1 == 1) = true) = True by decide, ↓reduceIte] at hr
      cases hr
      exact .allocOdd hl e rfl
  refine .meet h hp hc hm rfl (mk := .imm full) rfl rfl (by simp) fun s hs' => ⟨?_, fun told pick r z hr => ?_⟩
  · have : ∃ r, (if (env k d t).leads then leadAlloc (t.1.val % 2 == 1) (pairAlloc t.1) (pairOf k.clusters t.1).hand (by_ t.1 ptrAt 4) ((env k d t).meet full s.meets) (fun x => (env k d t).span x 128 512) s0.tm s1.tm .all (.all 0) else some []) = some r := by
      split
      · unfold leadAlloc
        rcases Nat.mod_two_eq_zero_or_one t.1.val with e | e
        · rw [e]; simp only [show ((0 == 1) = true) = False by decide, ↓reduceIte]
          rw [h0]
          exact ⟨_, by simp only [guard, Told.all, Cond.eval, show ¬(none = some true) by simp, false_implies, ↓reduceIte, Option.pure_def, Option.bind_some, c0, c1]; rfl⟩
        · rw [e]; simp only [show ((1 == 1) = true) = True by decide, ↓reduceIte]; exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨r, hr⟩ := this
    have := key s hs' .all (.all 0)
    rw [hr, Option.bind_some] at this
    exact ⟨_, _, _, _, _, _, _, this⟩
  · rw [key s hs', Option.bind_eq_some_iff] at hr
    obtain ⟨r', hl, hr⟩ := hr
    have hmeet : (env k d t).meet full s.meets = .meet t.1 (wp t) full m := by rw [hs'.mt]; rfl
    rw [hmeet] at hl hr
    refine ⟨_, _, _, _, _, hr, by simp [Act.off], rfl, fun hf => ?_, fun _ => ⟨?_, _, rfl, _, _, _, hs'.meet, cont⟩⟩
    · exact all_of fun q o hq => by simpa using (hf q o hq).2 _ rfl
    · rw [leads h] at hl
      by_cases h0 : ln t = 0
      · simp only [h0, decide_true, ↓reduceIte] at hl
        exact lead told pick hl h0
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hl
        cases hl
        exact .allocLane h0

theorem dealloc_step {env : Env Reg Loc} {s : State} {a e : Src Reg} {mine : Fp} {la : Loc} {p : Pair Loc} {r : Nat} (ha : s.val env a = some 0) (he : s.val env e = some 512) (hs : env.span 0 128 512 = some mine)
    (hp : env.pair = some p) (hr : env.side = r) (hal : env.alloc = some la) (told : Told) (pick : Pick) : Instr.step env s told pick (.dealloc a e) =
        meetStep env s (.dealloc a e) (Nat.pair 512 0) false told pick ((if env.leads then [[.acc ⟨[la], .rmw .weak (.dealloc r 0 16) none (told.own 2)⟩, .acc ⟨mine, .rmw .weak (.dealloc r 0 16) none (told.own 3)⟩]] else []) ++
          if pick.num 0 != 0 then [[.acc ⟨[la], .read .weak (.wait (.freed (1 - r) 0 16)) (told.own 4)⟩]] else []) (some s) (ArgOk (Nat.pair 512 0) told.ins) := by
  have hs' : env.span 0 tmemLanes (unitCols * 16) = some mine := hs
  simp only [Instr.step, ha, he, show nUnits 512 = some 16 from rfl, hal, hs', hp, hr, Env.peerWait, Option.bind_eq_bind, Option.bind_some, tcStep]
  cases env.leads <;> cases (pick.num 0 != 0) <;> rfl

theorem Go.dealloc (h : Setup k d) {ph q mm p : Nat} {a e : Src Reg} (hp : Nat.blt pc 1536 = true) (hc : line pc = (none, .dealloc a e)) (hm : mm = m) (e1 : p = pc) (ha : opd (win t) b a = some 0) (he : opd (win t) b e = some 512)
    (cont : Go k d t n (pc + 1) (m + 1) cl b F) : Go k d t (n + 1) pc m cl b (⟨ph, q, mm, .dealloc p⟩ :: F) := by
  subst e1
  have key (s : State) (hs' : At s p m cl b) (told : Told) (pick : Pick) := dealloc_step (hs'.kn.opd (h.text t) ha) (hs'.kn.opd (h.text t) he) (span_all (k := k) (d := d) (t := t)) (pair_eq h) (side_eq h) (alloc_eq h) told pick
  refine .meet h hp hc hm rfl (mk := .imm full) rfl rfl (by simp) fun s hs' => ⟨⟨.all, .all, _, _, _, _, _, key s hs' _ _⟩, fun told pick r z hr => ?_⟩
  rw [key s hs', leads h] at hr
  refine ⟨_, _, _, _, _, hr, by simp [Act.off], rfl, fun hf => ?_, fun _ => ⟨?_, _, rfl, _, _, _, hs'.meet, cont⟩⟩
  · exact all_of fun q o hq => by simpa using (hf q o hq).2 _ rfl
  · have := Did.dealloc (k := k) (d := d) (c := t.1) (w := wp t) (l := ln t) (m := m) (site := p) (told := told) (v := told.own 2) (u := told.own 3) (x := told.own 4) (blk := pick.num 0 != 0)
    simpa using this

end
end Lachesis.MoeGemmSecond
