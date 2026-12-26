import Kernels.MegaMoe.FillE
import Kernels.MegaMoe.Slices2

/-! # The tokens' tiles -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem put34 : ∀ x ∈ putCp, (x.2 = 3 → x.1 = 1518) ∧ (x.2 = 4 → x.1 = 1522) := by decide
theorem both1518 : ∃ ra rb, (∃ d s mb, line 1518 = (none, .cpBulk .cluster (.sp .global) d s (.tile [[.reg ra, .reg rb]]) mb none false) ∧ mapv 1518 s = some 122272) ∧ (rd (bankAt 1518) (.reg ra)).any (fun t => sameT (strip t) (.binary (.shl 32) (.var 123809) (.lit 7))) = true ∧ (rd (bankAt 1518) (.reg rb)).any (fun t => sameT (strip t) firstT) = true :=
  ⟨1157, 1113, ⟨_, _, _, rfl, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
theorem both1522 : ∃ ra rb, (∃ d s mb, line 1522 = (none, .cpBulk .cluster (.sp .global) d s (.tile [[.reg ra, .reg rb]]) mb none false) ∧ mapv 1522 s = some 123040) ∧ (rd (bankAt 1522) (.reg ra)).any (fun t => sameT (strip t) (.binary (.shl 32) (restT 11140) (.lit 8))) = true ∧ (rd (bankAt 1522) (.reg rb)).any (fun t => sameT (strip t) (.var 123809)) = true :=
  ⟨1111, 1125, ⟨_, _, _, rfl, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem any_val {t : Thread k} {i r : Nat} {T : Term} (hi : i < (W.runs t).length) (h : (rd (bankAt (W.pc t i)) (.reg r)).any (fun t => sameT (strip t) T) = true) : (W.st t i).val (env k d t) (.reg r) = some (T.eval (W.ρ t i)) := by
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  rw [rd_ok N0.win N0.lt32 N0.on.2 h1, ← strip_eval, sameT_eq h2]

namespace World
/-- What the tokens' loader holds of its task at its copies. -/
theorem tok_task (TN : Totals W N) {t : Thread k} {i g : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : 1501 ≤ W.pc t i ∧ W.pc t i < 1534) (hg : stp W t i = g + 1) {c' kd b' : Nat} (hc : ld c' = ld t.1) (hk : Posted W c' (g / 16) 0 kd) (h0 : kd ≠ 0) (hb : Posted W c' (g / 16) 4 b') :
    W.ρ t i 123809 = g % 16 ∧ W.ρ t i 11140 = b' ∧ b' < 88 ∧ W.ρ t i 11132 = kd ∧ W.ρ t i (ans 1383 0) = rowsAt W t.1 (g / 16) ∧ rowsAt W t.1 (g / 16) ≤ 240 := by
  obtain ⟨n, n1, n2, n3, -⟩ := step_in hi hp (a := 1501) (b := 1534) (v := 123809) (x := 1) (by decide) hpc.1 hpc.2
  obtain rfl : n = g / 16 := by omega
  obtain ⟨n', r1, r2, r3, r4, -⟩ := token_rows TN hi hp (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega)
  obtain rfl : n' = g / 16 := by omega
  obtain ⟨m0, u0, iu0, a1, a2⟩ := la_word (p := 1379) (x := 0) (by simp) hi hp (by omega)
  obtain ⟨m4, u4, iu4, a3, a4⟩ := la_word (p := 1380) (x := 4) (by simp) hi hp (by omega)
  obtain rfl : m0 = g / 16 := by omega
  obtain rfl : m4 = g / 16 := by omega
  have e0 : W.ρ t i 11132 = kd := (post_pair hk ⟨u0, iu0, a2⟩ hc).symm
  have e4 : W.ρ t i 11140 = b' := (post_pair hb ⟨u4, iu4, a4⟩ hc).symm
  have := (word_low TN a4).2.2 rfl
  have e5 := rowsAt_eq r3 r4 r2
  have e4' : W.ρ t i (ans 1380 0) = b' := e4
  exact ⟨by omega, e4, by omega, e0, e5.symm, by omega⟩

section
variable {c c' g kd b' : Nat} {w i0 : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit}

/-- **A tile of rows**: byte `z` of row `m` in the stage is that of the row's place in the pool, or among the numbers between the products. -/
theorem token_from (TN : Totals W N) (F : Fills W c 3 g w t i i0 b) (hc : ld c' = ld c) (hk : Posted W c' (g / 16) 0 kd) (h0 : kd ≠ 0) (hb : Posted W c' (g / 16) 4 b') {u m z : Nat} (hm : m < (rowsAt W c (g / 16) + 15) / 16 * 8) (hz : z < 128) (hu : (W.H.fp w)[u]? = some (sm c (37888 + 15360 * (g % 5) + swung m z))) :
    W.Brings w u (bufA k + ((if kd = 1 then 192314112 else 246465792) + 2048 * (240 * b' + c % 2 * ((rowsAt W c (g / 16) + 15) / 16 * 8) + m) + (128 * (g % 16) + z))) := by
  have hi := ev_lt F.issue
  have hp := past_of F.issue
  have hpc : W.pc t i = 1518 := (put34 _ F.line).1 rfl
  obtain ⟨v1, v2, hb88, v3, v4, h240⟩ := tok_task TN hi hp (by omega) F.step (by rw [hc, F.cta]) hk h0 hb
  rw [F.cta] at v4 h240
  generalize hr : rowsAt W c (g / 16) = r at *
  have hrk : rk t = c % 2 := by unfold rk; rw [F.cta]
  have h0r : W.ρ t i 0 = c % 2 := by rw [← hrk]; exact (fit hi.le hp (by omega)).1.base 0 rfl
  have ho : 37888 + 15360 * (g % 5) + swung m z < 205568 := by have := swung_lt (R := m) hz; omega
  obtain ⟨dst, src, bs, mb0, vs, cs, M, ps, pp, c1, c2, c3, c4, c5, c6, c7, c8⟩ := copied TN F hu ho
  obtain ⟨ra, rb, ⟨d0, s0, mb1, l1, l2⟩, l3, l4⟩ := both1518
  rw [hpc, l1] at c1
  cases c1
  have f1 := any_val (W := W) (t := t) hi (by rw [hpc]; exact l3)
  have f2 := any_val (W := W) (t := t) hi (by rw [hpc]; exact l4)
  have hrest : (restT 11140).eval (W.ρ t i) = b' := by rw [rest_eval (by omega), v2]; exact Nat.mod_eq_of_lt hb88
  have hr1 : W.ρ t i 11164 = r := v4
  have hr2 : c % 2 < 2 := Nat.mod_lt _ (by decide)
  have f2 : (W.st t i).val (env k d t) (.reg rb) = some (240 * b' + c % 2 * ((r + 15) / 16 * 8)) := by
    rw [f2]
    simp only [firstT, Term.eval, hrest, hr1, v2, h0r, op_mad, op_sel, op_and, op_add, op_ne, op_shr _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide), half_rows _ (show r < 241 by omega)]
    rcases (show c % 2 = 0 ∨ c % 2 = 1 by omega) with h | h <;> rw [h] <;> simp <;> omega
  have f1 : (W.st t i).val (env k d t) (.reg ra) = some (128 * (g % 16)) := by
    rw [f1]; simp only [Term.eval, v1, op_shl _ _ _ (show 7 ≤ 32 by decide) (show 7 < 2 ^ 32 by decide)]; congr 1; omega
  obtain ⟨cs, rfl, e1⟩ := coords c3 f1 (by omega)
  obtain ⟨cs, rfl, e2⟩ := coords e1 f2 (by rcases (show c % 2 = 0 ∨ c % 2 = 1 by omega) with h | h <;> rw [h] <;> omega)
  cases e2
  -- the map
  obtain ⟨x1, -, x3⟩ := loader_map TN hi hp (by omega)
  rw [v3] at x1 x3
  rw [v4] at x3
  obtain ⟨box, hbox, hM⟩ : ∃ box, ((r + 15) / 16 * 8 ≤ box ∧ box ≤ 120) ∧ M = poolMap 128 (bufA k + (if kd = 1 then 192314112 else 246465792)) box := by
    rcases x3 with x3 | ⟨q, q1, q2, x3⟩
    · have hv := src_val hi (by rw [hpc]; exact l2) x3 (by split <;> decide) c2
      subst hv
      refine ⟨120, ⟨by omega, le_rfl⟩, ?_⟩
      rcases x1 with rfl | rfl
      · exact (map_is c4).1 rfl
      · exact (map_is c4).2.1 rfl
    · have hv := src_val hi (by rw [hpc]; exact l2) x3 (by rcases x1 with rfl | rfl <;> omega) c2
      subst hv
      refine ⟨8 * (q + 1), ⟨by omega, by omega⟩, ?_⟩
      rcases x1 with rfl | rfl
      · exact ((map_is c4).2.2.2.2.2.2.2.2 q q1).1 (by omega)
      · exact ((map_is c4).2.2.2.2.2.2.2.2 q q1).2 (by omega)
  subst hM
  have hc1 : c % 2 * ((r + 15) / 16 * 8) ≤ 120 := by rcases (show c % 2 = 0 ∨ c % 2 = 1 by omega) with h | h <;> rw [h] <;> omega
  generalize hB : (if kd = 1 then 192314112 else 246465792) = B at *
  obtain ⟨x0, y1, y0, y2, b0, b1, b2, b3⟩ := tile_mem2 (tights _ _ _ c4) (a0 := ⟨2048, 1, 128, 1⟩) (a1 := ⟨21120, 2048, box, 1⟩) rfl rfl rfl rfl c5 c6 (by change 128 * (g % 16) + 128 ≤ 2048; omega) (by change 240 * b' + c % 2 * ((r + 15) / 16 * 8) + box ≤ 21120; omega)
  have b1 : b0 < 1 := b1
  obtain rfl : b0 = 0 := by omega
  have y1 : x0 < 128 := y1
  have hst : stOff 3 (g % 5) = 37888 + 15360 * (g % 5) := rfl
  have hyx : y0 = m ∧ x0 = z := by
    have hfl : adr c (stOff 3 (g % 5)) % 1024 = 0 := st_flat (by rw [hst]; omega)
    have hb : swz (poolMap 128 (bufA k + B) box) (adr c (stOff 3 (g % 5)) + ((y0 * 128 + x0) * 1 + 0)) = swz (poolMap 128 (bufA k + B) box) (adr c (stOff 3 (g % 5)) + (128 * m + z)) := by
      rw [swz_swung ⟨rfl, rfl⟩ hfl hz, ← b2, c7, hst, adr_def, adr_def]; omega
    have := swz_back ⟨by change 128 / 16 * 16 ≤ 128; decide, by change 0 < 128 / 16; decide⟩ hb
    omega
  obtain ⟨rfl, rfl⟩ := hyx
  obtain ⟨qe, i1, ls, v, l, d1, d2, d3, d4⟩ := c8 _ b3
  refine ⟨_, qe, i1, _, ls, v, l, F.ev, d1, d2, d3, ?_⟩
  rw [← d4]
  congr 1
  change _ = bufA k + B + ((128 * (g % 16) + x0) * 1 + (240 * b' + c % 2 * ((r + 15) / 16 * 8) + y0) * 2048) + 0
  omega

/-- **A tile of their scales**: byte `z` of word `x` in the stage. -/
theorem tscale_from (TN : Totals W N) (F : Fills W c 4 g w t i i0 b) (hc : ld c' = ld c) (hk : Posted W c' (g / 16) 0 kd) (h0 : kd ≠ 0) (hb : Posted W c' (g / 16) 4 b') {u x z : Nat} (hx : x < 256) (hz : z < 4) (hu : (W.H.fp w)[u]? = some (sm c (196608 + 1024 * (g % 5) + 4 * x + z))) :
    W.Brings w u (bufA k + ((if kd = 1 then 235567872 else 289719552) + 4 * (168960 * (g % 16) + (256 * b' + x)) + z)) := by
  have hi := ev_lt F.issue
  have hp := past_of F.issue
  have hpc : W.pc t i = 1522 := (put34 _ F.line).2 rfl
  obtain ⟨v1, v2, hb88, v3, -, -⟩ := tok_task TN hi hp (by omega) F.step (by rw [hc, F.cta]) hk h0 hb
  have ho : 196608 + 1024 * (g % 5) + 4 * x + z < 205568 := by omega
  obtain ⟨dst, src, bs, mb0, vs, cs, M, ps, pp, c1, c2, c3, c4, c5, c6, c7, c8⟩ := copied TN F hu ho
  obtain ⟨ra, rb, ⟨d0, s0, mb1, l1, l2⟩, l3, l4⟩ := both1522
  rw [hpc, l1] at c1
  cases c1
  have f1 := any_val (W := W) (t := t) hi (by rw [hpc]; exact l3)
  have f2 := any_val (W := W) (t := t) hi (by rw [hpc]; exact l4)
  have hrest : (restT 11140).eval (W.ρ t i) = b' := by rw [rest_eval (by omega), v2]; exact Nat.mod_eq_of_lt hb88
  have f1 : (W.st t i).val (env k d t) (.reg ra) = some (256 * b') := by
    rw [f1]; simp only [Term.eval, hrest, v2, op_shl _ _ _ (show 8 ≤ 32 by decide) (show 8 < 2 ^ 32 by decide)]; congr 1; omega
  have f2 : (W.st t i).val (env k d t) (.reg rb) = some (g % 16) := by rw [f2]; simp only [Term.eval, v1]
  obtain ⟨cs, rfl, e1⟩ := coords c3 f1 (by omega)
  obtain ⟨cs, rfl, e2⟩ := coords e1 f2 (by omega)
  cases e2
  obtain ⟨x1, x2, -⟩ := loader_map TN hi hp (by omega)
  rw [v3] at x1 x2
  have hv := src_val hi (by rw [hpc]; exact l2) x2 (by split <;> decide) c2
  subst hv
  have hM : M = scaleMap (bufA k + (if kd = 1 then 235567872 else 289719552)) 168960 16 256 := by
    rcases x1 with rfl | rfl
    · exact (map_is c4).2.2.1 rfl
    · exact (map_is c4).2.2.2.1 rfl
  subst hM
  generalize hB : (if kd = 1 then 235567872 else 289719552) = B at *
  obtain ⟨x0, y1, y0, y2, b0, b1, b2, b3⟩ := tile_mem2 (tights _ _ _ c4) (a0 := ⟨168960, 4, 256, 1⟩) (a1 := ⟨16, 4 * 168960, 1, 1⟩) rfl rfl rfl rfl c5 c6 (by change 256 * b' + 256 ≤ 168960; omega) (by change g % 16 + 1 ≤ 16; omega)
  have b1 : b0 < 4 := b1
  have y1 : x0 < 256 := y1
  have y2 : y0 < 1 := y2
  obtain rfl : y0 = 0 := by omega
  have hst : stOff 4 (g % 5) = 196608 + 1024 * (g % 5) := rfl
  have hyx : x0 = x ∧ b0 = z := by
    rw [swz_flat ⟨rfl, rfl⟩, c7, hst, adr_def, adr_def] at b2
    have b2 : c % 2 * 2 ^ 24 + 1024 + (196608 + 1024 * (g % 5) + 4 * x + z) = c % 2 * 2 ^ 24 + 1024 + (196608 + 1024 * (g % 5)) + ((0 * 256 + x0) * 4 + b0) := b2
    omega
  obtain ⟨rfl, rfl⟩ := hyx
  obtain ⟨qe, i1, ls, v, l, d1, d2, d3, d4⟩ := c8 _ b3
  refine ⟨_, qe, i1, _, ls, v, l, F.ev, d1, d2, d3, ?_⟩
  rw [← d4]
  congr 1
  change _ = bufA k + B + ((256 * b' + x0) * 4 + (g % 16 + 0) * (4 * 168960)) + b0
  omega
end
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.token_from
#print axioms Lachesis.MegaMoe.World.tscale_from
