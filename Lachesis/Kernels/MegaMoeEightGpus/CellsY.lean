import Kernels.MegaMoeEightGpus.CellsX

/-! # What a copy of scales and a load do to the cells -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i δ : Nat} {rc : Rec}

def cpLs : List Nat := [2201, 2207, 2216, 2300, 2306, 2315]
/-- The first column that a copy of scales fills, in a tile of `r` rows. -/
def cpCol (p r : Nat) : Nat := if p = 2216 ∨ p = 2315 then 392 else if p = 2207 ∨ p = 2306 then (if 128 < r16 r then 388 else 384) else 384
theorem cp_shape : (cpLs.all fun p => takeL.any (fun x => Nat.beq x.1 p) && match line p with | (none, .tcCp sh _ o _) => decide (sh = .s32x128b) && Nat.beq o 0 | _ => false) = true := by decide +kernel

/-- What a copy with descriptor `w` reads in the block of side `h`. -/
def SrcOf (t : Thread k) (w h : Nat) (ls : List Loc) : Prop := ∃ ss c dc, (env k t).sides = some ss ∧ ss[h]? = some c ∧ Desc.of w = some dc ∧
  (CpShape.s32x128b.words.mapM fun (r, j) => do let (w, a) ← c.sh ((env k t).window + dc.address false 4 r j); (env k t).bytes w 4 4 a).map List.flatten = some ls
theorem SrcOf.one {w h : Nat} {ls ls' : List Loc} (h1 : SrcOf t w h ls) (h2 : SrcOf t w h ls') : ls = ls' := by
  obtain ⟨ss, c, dc, a1, a2, a3, a4⟩ := h1
  obtain ⟨ss', c', dc', b1, b2, b3, b4⟩ := h2
  obtain rfl := Option.some.inj (a1.symm.trans b1)
  obtain rfl := Option.some.inj (a2.symm.trans b2)
  obtain rfl := Option.some.inj (a3.symm.trans b3)
  exact Option.some.inj (a4.symm.trans b4)
theorem SrcOf.nc (hS : Setup k C) {w h : Nat} {ls : List Loc} (h1 : SrcOf t w h ls) : ∀ l ∈ ls, NoCell k l := by
  obtain ⟨ss, c, dc, a1, a2, a3, a4⟩ := h1
  intro l hl
  obtain ⟨lls, a5, rfl⟩ := Option.map_eq_some_iff.1 a4
  obtain ⟨l1, b1, b2⟩ := List.mem_flatten.1 hl
  obtain ⟨_, -, b3⟩ := mapM_mem a5 _ b1
  obtain ⟨⟨w', a'⟩, b4, b5⟩ := bind_iff.1 b3
  refine bytes_nc ?_ b5 l b2
  obtain ⟨c0, c1, e0, s0, s1, -, -⟩ := hS.sides_eq t
  have hc := List.mem_of_getElem? a2
  rw [← Option.some.inj (e0.symm.trans a1)] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> [rw [s0] at b4; rw [s1] at b4] <;> (obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 b4; cases e; rfl)
/-- The cells of a copy: 32 lanes of block `c` from lane `32 q`, four columns from `col`. -/
def cpCells (k : Job) (c q col : Nat) : List Loc := CpShape.s32x128b.words.map fun (r, j) => k.own (.cell c (32 * q + r) (col + j))
theorem mem_cpCells {c q col : Nat} {l : Loc} : l ∈ cpCells k c q col ↔ ∃ r < 32, ∃ j < 4, l = k.own (.cell c (32 * q + r) (col + j)) := by
  unfold cpCells CpShape.words
  simp only [CpShape.rows, CpShape.cols, List.mem_map, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨_, ⟨r, hr, j, hj, rfl⟩, rfl⟩; exact ⟨r, hr, j, hj, rfl⟩
  · rintro ⟨r, hr, j, hj, rfl⟩; exact ⟨_, ⟨r, hr, j, hj, rfl⟩, rfl⟩

theorem rec_cp8 (h : Setup k C) {ρ : Valuation} {s s' : State} (N : Nx (env k t) ρ s rc s') {a q : Src Nat} (hl : line s.pc = (none, .tcCp .s32x128b a 0 q)) (hv : Valid (env k t) s rc s') {v w : Nat} (h1 : s.val (env k t) a = some v) (h2 : s.val (env k t) q = some w) (hc : v < 500) :
    ∃ (L : Nat → List Loc) (u : Nat → Val), rc = ⟨[(List.range 8).map fun _ => .issue (.tcCp true)], (List.range 8).map fun j => [⟨L j, .read .weak (.feed .src) (u j)⟩, ⟨cpCells k (ld t.1 + j / 4) (j % 4) v, .copy 0⟩]⟩ ∧ ∀ j < 8, SrcOf t w (j / 4) (L j) := by
  obtain ⟨told, pick, h9⟩ := N.step_of hl hv
  simp only [Instr.step] at h9
  replace h9 := bind_iff.1 h9; obtain ⟨v', h3, h9⟩ := h9
  rw [h1] at h3; cases h3
  replace h9 := bind_iff.1 h9; obtain ⟨w', h3, h9⟩ := h9
  rw [h2] at h3; cases h3
  replace h9 := bind_iff.1 h9; obtain ⟨dc, h3, h9⟩ := h9
  replace h9 := bind_iff.1 h9; obtain ⟨_, -, h9⟩ := h9
  replace h9 := bind_iff.1 h9; obtain ⟨ss, h4, h9⟩ := h9
  replace h9 := bind_iff.1 h9; obtain ⟨us, h5, h9⟩ := h9
  have h9 := (Prod.mk.inj (Option.some.inj h9)).1
  obtain ⟨c0, c1, hs0, -, -, k0, k1⟩ := h.sides_eq t
  obtain rfl := Option.some.inj (hs0.symm.trans h4)
  have ev : tmemAt v 0 0 = v := by unfold tmemAt; omega
  obtain ⟨hlen, hget⟩ := Front.mapM_getElem? h5
  have h8 : us.length = 8 := hlen.trans rfl
  have key : ∀ j < 8, ∃ ls, SrcOf t w (j / 4) ls ∧ us[j]? = some [⟨ls, .read .weak (.feed .src) (told.unit j 0)⟩, ⟨cpCells k (ld t.1 + j / 4) (j % 4) v, .copy 0⟩] := fun j hj => by
    obtain ⟨c, hc1, hc2, hc3⟩ : ∃ c, [c0, c1][j / 4]? = some c ∧ (∀ x y, c.tm (k.own (.cell t.1 x y)) = some (k.own (.cell (ld t.1 + j / 4) x y))) ∧ (([c0, c1].flatMap fun c => CpShape.s32x128b.copies.map (c, ·)).zipIdx)[j]? = some ((c, j % 4), j) := by
      interval_cases j <;> first | exact ⟨c0, rfl, k0, rfl⟩ | exact ⟨c1, rfl, k1, rfl⟩
    have h6 := (hget j).trans (List.getElem?_eq_getElem (show j < us.length by omega))
    rw [hc3, Option.bind_some] at h6
    replace h6 := bind_iff.1 h6; obtain ⟨ls, g1, h6⟩ := h6
    replace h6 := bind_iff.1 h6; obtain ⟨xs, g2, h6⟩ := h6
    replace h6 := bind_iff.1 h6; obtain ⟨cs, g3, h6⟩ := h6
    refine ⟨ls, ⟨_, c, dc, h4, hc1, h3, g1⟩, ?_⟩
    have g4 : cs = cpCells k (ld t.1 + j / 4) (j % 4) v := by
      have g5 : ∀ x ∈ CpShape.s32x128b.words, x.1 < 32 ∧ x.2 < 4 := by decide
      rw [ev, List.mapM_map, mapM_all (g := fun x : Nat × Nat => k.own (.cell t.1 (32 * (j % 4) + x.1) (v + x.2))) fun x hx => ?_] at g2
      · cases g2
        rw [List.mapM_map] at g3
        exact Option.some.inj (g3.symm.trans (mapM_all (g := fun x : Nat × Nat => k.own (.cell (ld t.1 + j / 4) (32 * (j % 4) + x.1) (v + x.2))) fun x _ => hc2 _ _))
      · obtain ⟨g6, g7⟩ := g5 x hx
        have hj4 : j % 4 < 4 := Nat.mod_lt _ (by decide)
        have e : tmemAt v (CpShape.s32x128b.lane (j % 4) x.1) x.2 = 2 ^ 16 * (32 * (j % 4) + x.1) + (v + x.2) := by simp only [CpShape.lane, tmemAt]; omega
        have e3 : (2 ^ 16 * (32 * (j % 4) + x.1) + (v + x.2)) / 2 ^ 16 = 32 * (j % 4) + x.1 := by omega
        have e4 : (2 ^ 16 * (32 * (j % 4) + x.1) + (v + x.2)) % 2 ^ 16 = v + x.2 := by omega
        simp only [Function.comp]
        rw [e, Setup.cellAt t (by rw [e3]; omega) (by rw [e4]; omega), e3, e4]
    rw [← g4, List.getElem?_eq_getElem (show j < us.length by omega)]
    exact h6.symm
  choose! L hL1 hL2 using key
  have hus : us = (List.range 8).map fun j => [⟨L j, .read .weak (.feed .src) (told.unit j 0)⟩, ⟨cpCells k (ld t.1 + j / 4) (j % 4) v, .copy 0⟩] := by
    refine List.ext_getElem? fun j => ?_
    by_cases hj : j < 8
    · rw [hL2 j hj, List.getElem?_map, List.getElem?_range hj]; rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  exact ⟨L, fun j => told.unit j 0, by rw [← h9, hus]; rfl, hL1⟩

namespace World
/-- **A copy of scales**: in round `n`, of `r` rows, eight units, one for each block and quarter of the lanes. -/
theorem cp_at (TN : Sums W) (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) (hx : W.pc t i ∈ cpLs) :
    wp t = 6 ∧ rk t = 0 ∧ ∃ (n r w : Nat) (q : Src Nat) (tq : Term) (L : Nat → List Loc) (u : Nat → Val), rnd W t i = n + 1 ∧ W.Posted t.1 n 5 r ∧ 1 ≤ r ∧ r ≤ 192 ∧ r = W.ρ t i 16972 ∧ (∃ kd, W.Posted t.1 n 0 kd ∧ kd ≠ 0) ∧ (∃ a, line (W.pc t i) = (none, .tcCp .s32x128b a 0 q)) ∧ rd (bankAt (W.pc t i)) q = some tq ∧ w = tq.eval (W.ρ t i) ∧
      rc = ⟨[(List.range 8).map fun _ => .issue (.tcCp true)], (List.range 8).map fun j => [⟨L j, .read .weak (.feed .src) (u j)⟩, ⟨cpCells k (ld t.1 + j / 4) (j % 4) (cpCol (W.pc t i) r), .copy 0⟩]⟩ ∧ ∀ j < 8, SrcOf t w (j / 4) (L j) := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  have h0 := List.all_eq_true.1 cp_shape _ hx
  rw [Bool.and_eq_true] at h0
  obtain ⟨⟨p, δ⟩, hx1, hx2⟩ := List.any_eq_true.1 h0.1
  rw [Nat.beq_eq] at hx2
  obtain rfl : p = W.pc t i := hx2
  have h1 := h0.2
  split at h1
  swap
  · cases h1
  rename_i sh a o q hln
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  have h24 : 2182 ≤ W.pc t i ∧ W.pc t i < 2377 := (by decide : ∀ p ∈ cpLs, 2182 ≤ p ∧ p < 2377) _ hx
  obtain ⟨-, -, hw, hrk⟩ := mat_at hi hp hx1
  obtain ⟨n, m1, m2, m3, m4, m5, m6, -⟩ := mat_rows TN hw hrk hi.le hp (by omega)
  obtain ⟨tq, q1, q2⟩ := N.reads hln q (by simp [Instr.srcs])
  have hd := List.all_eq_true.1 prods_ok _ hx1
  simp only [hln] at hd
  obtain ⟨ta, a1, a2⟩ := (Option.any_eq_true _ _).1 hd
  have hva : (W.st t i).val (env k t) a = some (cpCol (W.pc t i) (W.ρ t i 16972)) := by
    rw [rd_ok N.win N.lt32 N.on.2 a1, ← strip_eval]
    congr 1
    have hcase : ∀ p ∈ cpLs, (p = 2207 ∨ p = 2306) ∧ ¬(p = 2216 ∨ p = 2315) ∨ ¬(p = 2207 ∨ p = 2306) := by decide
    have e1 : (Nat.beq (W.pc t i) 2207 || Nat.beq (W.pc t i) 2306) = decide (W.pc t i = 2207 ∨ W.pc t i = 2306) := by rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]
    have e2 : (Nat.beq (W.pc t i) 2216 || Nat.beq (W.pc t i) 2315) = decide (W.pc t i = 2216 ∨ W.pc t i = 2315) := by rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]
    rw [e1, e2] at a2
    unfold cpCol
    rcases hcase _ hx with ⟨c1, c2⟩ | c1
    · simp only [c1, decide_true, ite_true] at a2
      rw [sameT_eq a2, ite_eq_right c2, ite_eq_left c1]
      simp only [Term.eval, op_sel, op_gt, op_and, op_add]
      rw [Nat.mod_eq_of_lt (show W.ρ t i 16972 + 15 < 2 ^ 32 by omega), and16 _ (by omega)]
      have : r16 (W.ρ t i 16972) ≤ 192 := by unfold r16; omega
      by_cases h : 128 < r16 (W.ρ t i 16972)
      · rw [ite_eq_left h, ite_eq_left (show _ % _ < _ % _ % _ by omega)]; rfl
      · rw [ite_eq_right h, ite_eq_right (show ¬ _ % _ < _ % _ % _ by omega)]; rfl
    · simp only [c1, decide_false, Bool.false_eq_true, ite_false] at a2
      rw [sameT_eq a2]
      by_cases c2 : W.pc t i = 2216 ∨ W.pc t i = 2315
      · simp only [c2, decide_true, Bool.cond_true, ite_true]; rfl
      · simp only [c1, c2, decide_false, Bool.cond_false, ite_false]; rfl
  obtain ⟨L, u, h2, h3⟩ := rec_cp8 W.set N hln hv hva q2 (by unfold cpCol; split_ifs <;> decide)
  exact ⟨hw, hrk, n, _, _, q, tq, L, u, m1, m2, m3, m4, rfl, ⟨_, m5, m6⟩, ⟨a, hln⟩, q1, rfl, h2, h3⟩

/-- **A load**: its lane's four cells, in the accumulator of its round, of its own block. -/
theorem tmLoad_at (TN : Sums W) (hr : (W.runs t)[i]? = some rc) (hp : W.Past t i) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) (hx : W.pc t i ∈ tcL) :
    8 ≤ wp t ∧ ∃ (n r : Nat) (r1 : List (List (Ev Loc))) (ls : List Loc) (u : Nat → Val), rnd W t i = n + 1 ∧ W.Posted t.1 n 5 r ∧ 1 ≤ r ∧ r ≤ 192 ∧ (∃ kd, W.Posted t.1 n 0 kd ∧ kd ≠ 0) ∧ rc = ⟨[.issue .tcLd] :: r1, [ls.zipIdx.map fun (l, j) => ⟨[l], .read .weak (.feed .tmem) (u j)⟩]⟩ ∧ ∀ l ∈ ls, AccOf k t.1 n (r16 r) l := by
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  have h0 := List.all_eq_true.1 lds_at _ hx
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h0
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h0
  have h6 := List.all_eq_true.1 (List.all_eq_true.1 h5 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp ⟨by omega, by omega⟩, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h6
  obtain ⟨n, m1, m2, m3, m4, m5⟩ := load_rows TN h6 hi hp (by omega)
  have hw16 := W.wp_lt t
  have a2 := load_half h6 hi.le (by omega) m1
  have hok := List.all_eq_true.1 lds_ok _ hx
  unfold ldOk at hok
  split at hok
  swap
  · cases hok
  rename_i sh ds a o hh hln
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hok
  rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at hok
  obtain ⟨⟨⟨⟨rfl, hd⟩, rfl⟩, rfl⟩, hok⟩ := hok
  obtain ⟨tm, b1, b2⟩ := (Option.any_eq_true _ _).1 hok
  obtain ⟨K, hK, b2⟩ := List.any_eq_true.1 b2
  rw [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at b2
  obtain ⟨hK2, b2⟩ := b2
  obtain ⟨b, -, b2⟩ := List.any_eq_true.1 b2
  obtain ⟨m, -, b2⟩ := List.any_eq_true.1 b2
  have hK := List.mem_range.1 hK
  have base : W.ρ t i 284 = wp t := (fit hi.le hp (by omega)).1.base 284 rfl
  have hv1 : tm.eval (W.ρ t i) = 2097152 * (wp t % 4) + ((if b then 1048576 else 0) + (192 * (n % 2) + rowK (wp t) (8 * K) (W.ρ t i 27820))) := by
    rw [← strip_eval, sameT_eq b2, strip_eval, ldT_eval base h6 hw16 rfl m4 (by omega), show W.ρ t i 144545 % 2 = n % 2 by omega]
  obtain ⟨v, ls, u, r1, c1, c2, c3, -⟩ := N.rec_tcLd hln hv
  rw [rd_ok N.win N.lt32 N.on.2 b1, hv1] at c1
  have c1 := (Option.some.inj c1).symm
  refine ⟨h6, n, _, r1.own, ls, u, m1, m2, m3, m4, m5, c3, fun l hl => ?_⟩
  unfold Env.tcCells at c2
  obtain ⟨x, hx1, hx2⟩ := mapM_mem c2 l hl
  obtain ⟨j, hj, hx1⟩ := List.mem_flatMap.1 hx1
  rw [List.mem_range] at hj
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx1
  obtain rfl : q = 0 := by simpa using hq
  simp only [Bool.false_eq_true, ite_false] at hx2
  replace hx2 := (Option.ite_none_right_eq_some.1 hx2).2
  have hlane : (env k t).lane.val = ln t := Setup.lane t
  have hlt := ln_lt t
  have hrow : rowK (wp t) (8 * K) (W.ρ t i 27820) + (if ds.length = 4 then 8 else 16) ≤ r16 (W.ρ t i 27820) := by unfold rowK r16; split <;> split <;> omega
  have hr240 : r16 (W.ρ t i 27820) ≤ 192 := by unfold r16; omega
  have hn2 : n % 2 < 2 := Nat.mod_lt _ (by decide)
  have hw4 : wp t % 4 < 4 := Nat.mod_lt _ (by decide)
  obtain ⟨B, hB, hBv⟩ : ∃ B, (B = 0 ∨ B = 16) ∧ (if b then 1048576 else 0) = 65536 * B := by cases b <;> [exact ⟨0, .inl rfl, rfl⟩; exact ⟨16, .inr rfl, rfl⟩]
  rw [hBv] at c1
  rw [hlane] at hx2
  generalize rowK (wp t) (8 * K) (W.ρ t i 27820) = o at *
  generalize r16 (W.ρ t i 27820) = R at *
  generalize ln t = l0 at *
  generalize hw' : wp t % 4 = w4 at *
  have e1 : ∃ rr cc, TcShape.off .s16x256b l0 j = (rr, cc) ∧ rr < 16 ∧ cc < (if ds.length = 4 then 8 else 16) := by
    refine ⟨_, _, rfl, ?_, ?_⟩ <;> [skip; split] <;> omega
  obtain ⟨rr, cc, e1, e2, e3⟩ := e1
  have e : tmemAt (tmemAt v 0 0) rr (1 * cc + 0 + 0) = 2 ^ 16 * (32 * w4 + B + rr) + (192 * (n % 2) + (o + cc)) := by unfold tmemAt; split at hrow <;> split at e3 <;> omega
  simp only [e1, reduceCtorEq, false_and, ite_false, Bool.false_eq_true] at hx2
  rw [e] at hx2
  have e3 : o + cc < R := by split at hrow <;> split at e3 <;> omega
  have g1 : (2 ^ 16 * (32 * w4 + B + rr) + (192 * (n % 2) + (o + cc))) / 2 ^ 16 = 32 * w4 + B + rr := by omega
  have g2 : (2 ^ 16 * (32 * w4 + B + rr) + (192 * (n % 2) + (o + cc))) % 2 ^ 16 = 192 * (n % 2) + (o + cc) := by omega
  rw [Setup.cellAt t (by rw [g1]; omega) (by rw [g2]; omega), g1, g2] at hx2
  exact ⟨32 * w4 + B + rr, by omega, o + cc, by omega, (Option.some.inj hx2).symm⟩
end World
end Lachesis.MegaMoeEightGpus
