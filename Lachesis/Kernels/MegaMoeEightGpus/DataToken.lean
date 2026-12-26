import Kernels.MegaMoeEightGpus.DataFillW
import Kernels.MegaMoeEightGpus.PoolK

/-! # The rows' tiles, byte by byte -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem put34 : ∀ x ∈ putCp, (x.2 = 3 → x.1 = 1413) ∧ (x.2 = 4 → x.1 = 1417) := by decide

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- **A task's tile is in its field**, with its 1 to 192 rows. -/
theorem tile_in (S : Sums W) {c' n b s h : Nat} {own second : Bool} (T : W.Tasked c' n (kindOf own second) b s) (hh : W.Posted c' n 5 h) : (1 ≤ h ∧ h ≤ 192) ∧ 192 * b + 192 ≤ linesOf own := by
  refine ⟨task_height S (by cases own <;> cases second <;> decide) T.1 T.2.1 hh, ?_⟩
  have hs := tasked_low T
  cases own
  · obtain ⟨e, p1⟩ := word_each T.1 (x' := 1) (by decide)
    obtain ⟨m, p2⟩ := word_each T.1 (x' := 2) (by decide)
    obtain ⟨g1, g2, g3, -⟩ := post_words S T.1 (by cases second <;> simp [kindOf]) p1 p2 T.2.1 hh
    have h1 : Arith.off (rowsFor k C) (e + 1) = _ := Arith.off_succ _
    have h2 : Arith.off (rowsFor k C) (e + 1) ≤ Arith.off (rowsFor k C) 48 := Arith.off_mono (by omega)
    have h3 := Arith.off_le (N := rowsFor k C) (rows_small W.set)
    unfold blocksTo at g3
    simp only [linesOf, Bool.false_eq_true, ite_false]; omega
  · unfold Kinds at hs
    simp only [linesOf, ite_true]
    cases second <;> simp only [kindOf, ite_true, Bool.false_eq_true, ite_false] at hs <;> omega

/-- **What the tokens' loader holds of its task at its copies.** -/
theorem la_holds (S : Sums W) {t : Thread k} {i n c g j q : Nat} {w i0 : W.E} {a : Access Loc W.E .unit} (F : Fills W c j g w t i i0 a) (hpc : W.pc t i = 1413 ∨ W.pc t i = 1417) (hg : g = begins W c n + q) (hq : q < lenAt W c n) {c' b s h : Nat} (hc : ld c' = ld c) {own second : Bool} (T : W.Tasked c' n (kindOf own second) b s) (hh : W.Posted c' n 5 h) :
    W.ρ t i 119969 = q ∧ W.ρ t i 9884 = kindOf own second ∧ W.ρ t i 9892 = b ∧ W.ρ t i 10404 = h ∧ 1 ≤ h ∧ h ≤ 192 ∧ 192 * b + 192 ≤ linesOf own ∧ q < wideOf second / 128 := by
  have hi := ev_lt F.issue
  have hp := past_of F.issue
  have hst := F.step
  have hct := F.cta
  obtain ⟨n1, m1, m2, m3, -⟩ := step_in hi hp (a := 1396) (b := 1429) (v := 119969) (x := 1) (by decide) (by omega) (by omega)
  rw [hct] at m2 m3
  have hn : n1 = n := by
    have up : ∀ m, begins W c (m + 1) = begins W c m + lenAt W c m := fun _ => rfl
    have e1 : turnOf W c g = n := round_is (len_pos W c) (show begins W c n ≤ g by omega) (show g < begins W c (n + 1) by rw [up]; omega)
    have e2 : turnOf W c g = n1 := round_is (len_pos W c) (show begins W c n1 ≤ g by omega) (show g < begins W c (n1 + 1) by rw [up]; omega)
    exact e2.symm.trans e1
  subst hn
  obtain ⟨n2, a1, a2, a3, a4, a5, a7⟩ := la_words hi hp (by omega)
  obtain rfl : n2 = n1 := by omega
  rw [hct] at a2 a4 a5 a7
  have e0 := post_pair S T.1 a2 hc
  have e4 := post_pair S T.2.1 a4 hc
  have e5 := post_pair S hh a5 hc
  have hr := task_height S a3 a2 a4 a5
  have h7 := posted_kind (e0 ▸ a2 : W.Posted c n2 0 (kindOf own second)) a7
  have hk0 : kindOf own second ≠ 0 := by unfold kindOf; cases own <;> cases second <;> decide
  have e7 := len_is a7 (by omega)
  refine ⟨by omega, e0.symm, e4.symm, e5.symm, by omega, by omega, ?_, ?_⟩
  · exact (tile_in S T hh).2
  · cases own <;> cases second <;> simp only [kindOf, wideOf, Bool.false_eq_true, ite_true, ite_false] at h7 ⊢ <;> omega

/-- The tile's number, and the first row of the block's half. -/
theorem tileT_eval {ρ : Valuation} {kd b : Nat} (h0 : ρ 9884 = kd) (h1 : ρ 9892 = b) (hb : b < 640) : tileT.eval ρ = b := by
  simp only [tileT, Term.eval, tile640_eval h1 hb, h1, op_sel, ite_self]
theorem firstT_eval {ρ : Valuation} {kd b r h : Nat} (h0 : ρ 9884 = kd) (h1 : ρ 9892 = b) (h2 : ρ 10404 = h) (h3 : ρ 0 = r) (hb : b < 640) (hh : h ≤ 192) (hr : r < 2) : firstT.eval ρ = 192 * b + r * ((h + 15) / 16 * 8) := by
  have e := tileT_eval h0 h1 hb
  simp only [firstT, Term.eval] at e ⊢
  rw [e]
  simp only [h2, h3, op_mad, op_sel, op_and, op_add, op_ne, op_mov, op_shr _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide), half_rows _ (show h < 193 by omega)]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> simp <;> omega

section
variable {c c' g n q s b h : Nat} {own second : Bool} {w i0 : W.E} {t : Thread k} {i : Nat} {a : Access Loc W.E .unit}

/-- **A tile of rows**: byte `z` of row `m` in the stage is that of the row's place in its field. -/
theorem token_from (S : Sums W) (TA : ToldAll W) (F : Fills W c 3 g w t i i0 a) (hg : g = begins W c n + q) (hq : q < lenAt W c n) (hc : ld c' = ld c) (T : W.Tasked c' n (kindOf own second) b s) (hh : W.Posted c' n 5 h) {u m z : Nat} (hm : m < (h + 15) / 16 * 8) (hz : z < 128)
    (hu : (W.H.fp w)[u]? = some (sm k c (47104 + 12288 * (g % 6) + swung m z))) :
    W.Carries w i0 u (C.buffer k.r k.r + ((fieldOf own).off second + wideOf second * (192 * b + c % 2 * ((h + 15) / 16 * 8) + m) + (128 * q + z))) := by
  have hi := ev_lt F.issue
  have hp := past_of F.issue
  have hpc : W.pc t i = 1413 := (put34 _ F.line).1 rfl
  obtain ⟨v1, v0, v4, v5, hr1, hr2, hb, hq2⟩ := la_holds S F (.inl hpc) hg hq hc T hh
  have hrk : rk t = c % 2 := by unfold rk; rw [F.cta]
  have h0r : W.ρ t i 0 = c % 2 := by rw [← hrk]; exact (fit hi.le hp (by omega)).1.base 0 rfl
  have hb640 : b < 640 := by unfold linesOf at hb; split at hb <;> omega
  have hc2 : c % 2 < 2 := Nat.mod_lt _ (by decide)
  have hwide : wideOf second = 7168 ∨ wideOf second = 3072 := by cases second <;> simp [wideOf]
  obtain ⟨dst, src, bs, mb0, vs, cs, M, ps, pp, c1, c2, c3, c4, c5, c6, c7, c8⟩ := filled TA F hu
  obtain ⟨l1, l2, l3, l4⟩ := line1413
  rw [hpc, l1] at c1
  cases c1
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  have f1 := rd_ok N0.win N0.lt32 N0.on.2 (show rd (bankAt (W.st t i).pc) (.reg 1078) = _ by rw [show (W.st t i).pc = 1413 from hpc]; exact l3)
  have f2 := rd_ok N0.win N0.lt32 N0.on.2 (show rd (bankAt (W.st t i).pc) (.reg 1034) = _ by rw [show (W.st t i).pc = 1413 from hpc]; exact l4)
  have f3 := rd_ok N0.win N0.lt32 N0.on.2 (show rd (bankAt (W.st t i).pc) (.reg 1038) = _ by rw [show (W.st t i).pc = 1413 from hpc]; exact l2)
  rw [firstT_eval v0 v4 v5 h0r hb640 hr2 hc2] at f2
  simp only [Term.eval, v1, op_shl _ _ _ (show 7 ≤ 32 by decide) (show 7 < 2 ^ 32 by decide)] at f1
  rw [show q * 2 ^ 7 % 2 ^ 32 = 128 * q by omega] at f1
  have hhalf : c % 2 * ((h + 15) / 16 * 8) ≤ 96 := by rcases (show c % 2 = 0 ∨ c % 2 = 1 by omega) with h | h <;> rw [h] <;> omega
  obtain ⟨cs, rfl, e1⟩ := coords c3 f1 (by omega)
  obtain ⟨cs, rfl, e2⟩ := coords e1 f2 (by omega)
  cases e2
  -- the map
  obtain ⟨-, -, -, x3⟩ := loader_map S hi hp (by omega)
  rw [v0, v5] at x3
  obtain ⟨box, hbox, hM⟩ : ∃ box, c % 2 * ((h + 15) / 16 * 8) + box ≤ 192 ∧ M = lineMap (C.buffer k.r k.r + (fieldOf own).off second) (wideOf second) (linesOf own) 128 box := by
    rcases x3 with ⟨x3, -⟩ | ⟨q', q1, q2, x3⟩
    · have hv : mapA (kindOf own second) = 2 ^ 18 * mapNo own second := by cases own <;> cases second <;> rfl
      rw [mapAtT_eval x3 (by cases own <;> cases second <;> decide), hv] at f3
      rw [f3] at c2; cases c2
      exact ⟨96, by omega, (map_is own second).1 c4⟩
    · rw [mapAtT_eval x3 (by have : kindOf own second ≤ 4 := by cases own <;> cases second <;> decide
                             omega)] at f3
      rw [f3] at c2; cases c2
      refine ⟨8 * (q' + 1), ?_, (map_is own second).2.2.2.2 q' q1 c4⟩
      rcases (show c % 2 = 0 ∨ c % 2 = 1 by omega) with h | h <;> rw [h] <;> omega
  subst hM
  have hsh : adr c (stOff 3 (g % 6)) % 1024 = 0 := by rw [adr_def]; change (_ + (47104 + 12288 * (g % 6))) % 1024 = 0; omega
  have h6 := line_tile c5 c6 hsh hz (by rw [c7, adr_add]; rfl) (by omega) (by omega)
  have := c8 _ h6
  rwa [Nat.add_assoc, ← Nat.add_assoc ((fieldOf own).off second)] at this

/-- **A tile of their scales**: byte `z` of the word for row `m` in the stage. -/
theorem tscale_from (S : Sums W) (TA : ToldAll W) (F : Fills W c 4 g w t i i0 a) (hg : g = begins W c n + q) (hq : q < lenAt W c n) (hc : ld c' = ld c) (T : W.Tasked c' n (kindOf own second) b s) {u m z : Nat} (hm : m < 192) (hz : z < 4)
    (hu : (W.H.fp w)[u]? = some (sm k c (219136 + 1024 * (g % 6) + 4 * MegaMoeEightGpus.turn m + z))) :
    W.Carries w i0 u (C.buffer k.r k.r + (fieldOf own).scaleAt ((fieldOf own).scaleOff second) (192 * b + m) (4 * q + z)) := by
  have hi := ev_lt F.issue
  have hp := past_of F.issue
  have hpc : W.pc t i = 1417 := (put34 _ F.line).2 rfl
  obtain ⟨h, hh⟩ := word_each T.1 (x' := 5) (by decide)
  obtain ⟨v1, v0, v4, v5, hr1, hr2, hb, hq2⟩ := la_holds S F (.inr hpc) hg hq hc T hh
  have hb640 : b < 640 := by unfold linesOf at hb; split at hb <;> omega
  obtain ⟨dst, src, bs, mb0, vs, cs, M, ps, pp, c1, c2, c3, c4, c5, c6, c7, c8⟩ := filled TA F hu
  obtain ⟨l1, l2, l3, l4⟩ := line1417
  rw [hpc, l1] at c1
  cases c1
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  have f1 := rd_ok N0.win N0.lt32 N0.on.2 (show rd (bankAt (W.st t i).pc) (.reg 1032) = _ by rw [show (W.st t i).pc = 1417 from hpc]; exact l3)
  have f2 := rd_ok N0.win N0.lt32 N0.on.2 (show rd (bankAt (W.st t i).pc) (.reg 1050) = _ by rw [show (W.st t i).pc = 1417 from hpc]; exact l4)
  have f3 := rd_ok N0.win N0.lt32 N0.on.2 (show rd (bankAt (W.st t i).pc) (.reg 1042) = _ by rw [show (W.st t i).pc = 1417 from hpc]; exact l2)
  have ht := tileT_eval v0 v4 hb640
  have f1 : (W.st t i).val (env k t) (.reg 1032) = some (256 * b) := by
    rw [f1]
    show some (AluOp.apply (.shl 32) [tileT.eval (W.ρ t i), 8]) = _
    rw [ht, op_shl _ _ _ (show 8 ≤ 32 by decide) (show 8 < 2 ^ 32 by decide)]; congr 1; omega
  have f2 : (W.st t i).val (env k t) (.reg 1050) = some q := by rw [f2]; exact congrArg some v1
  have hwide : wideOf second = 7168 ∨ wideOf second = 3072 := by cases second <;> simp [wideOf]
  obtain ⟨cs, rfl, e1⟩ := coords c3 f1 (by omega)
  obtain ⟨cs, rfl, e2⟩ := coords e1 f2 (by omega)
  cases e2
  obtain ⟨-, x2, -⟩ := loader_map S hi hp (by omega)
  rw [v0] at x2
  have hv : mapS (kindOf own second) = 2 ^ 18 * (mapNo own second + 1) := by cases own <;> cases second <;> rfl
  rw [mapAtT_eval x2 (by cases own <;> cases second <;> decide), hv] at f3
  rw [f3] at c2; cases c2
  have hM := (map_is own second).2.1 c4
  subst hM
  have hcol : 256 * b + 256 ≤ (fieldOf own).column := by
    cases own <;> simp only [linesOf, Bool.false_eq_true, ite_true, ite_false] at hb
    · show 256 * b + 256 ≤ 983040; omega
    · show 256 * b + 256 ≤ 138240; omega
  have hpp : pp.2 = adr c (stOff 4 (g % 6)) + (4 * MegaMoeEightGpus.turn m + z) := by
    rw [c7, adr_add]; congr 1; change 219136 + 1024 * (g % 6) + 4 * MegaMoeEightGpus.turn m + z = 219136 + 1024 * (g % 6) + (4 * MegaMoeEightGpus.turn m + z); omega
  obtain ⟨-, h6⟩ := scale_tile c5 (.inr rfl) c6 hz hpp hq2 hcol
  have := c8 _ h6
  have e3 : (fieldOf own).scaleAt ((fieldOf own).scaleOff second) (192 * b + m) (4 * q + z) = (fieldOf own).scaleOff second + (4 * ((fieldOf own).column * q + (256 * b + MegaMoeEightGpus.turn m)) + z) := by
    unfold Field.scaleAt
    rw [show (192 * b + m) / 192 = b by omega, show (192 * b + m) % 192 = m by omega, show (4 * q + z) / 4 = q by omega, show (4 * q + z) % 4 = z by omega]
  rw [e3, ← Nat.add_assoc]; exact this
end
end World
end Lachesis.MegaMoeEightGpus
