import Kernels.MegaMoe.OwnFull

/-! # When a lane adds its row to the count, the row is in the pool -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

theorem lane_tests : line 557 = (some (424, true), .bra 574) ∧ look (bankAt 557) 424 = some (.binary (.setp .ne 32 false) (.unary .mov (.var 2)) (.lit 0)) ∧ line 829 = (some (631, true), .bra 846) ∧ look (bankAt 829) 631 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 1)) ∧
    domOk 557 [(558, 574)] = true ∧ domOk 829 [(830, 846)] = true := by decide +kernel
theorem add_st_lines : ∀ p ∈ pullSt, (∃ sm sp n x xs, line p = (none, .st sm sp n x xs)) ∧ (425 ≤ p ∧ p < 556 ∨ 687 ≤ p ∧ p < 828) := by
  have h : (pullSt.all fun p => (match line p with | (none, .st ..) => true | _ => false) && (Nat.ble 425 p && Nat.blt p 556 || Nat.ble 687 p && Nat.blt p 828)) = true := by decide +kernel
  intro p hp
  have := List.all_eq_true.1 h p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
  refine ⟨?_, this.2⟩
  have h1 := this.1
  split at h1
  · rename_i hl; exact ⟨_, _, _, _, _, hl⟩
  · cases h1

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World

/-- Lane 0 adds a single row, lanes 0 and 1 add two. -/
theorem add_lane {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) : (W.pc t i = 573 → ln t = 0) ∧ (W.pc t i = 845 → ln t = 0 ∨ ln t = 1) := by
  have T := W.way t
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := lane_tests
  have h32 := ln_lt t
  constructor <;> intro h
  · obtain ⟨j, j1, j2, j3⟩ := T.since_dom a5 hi.le (by change within _ (W.pc t i) = true; rw [h]; decide) (T.pc_lt hi)
    have hr := j3 (j + 1) (by omega) (by omega)
    have h1 := (took_br (show j < _ by omega) j2 a1 a2).2 (by
      intro h2; have h2 : (W.st t (j + 1)).pc = 574 := h2; rw [h2] at hr; revert hr; decide)
    simp only [Term.eval, op_mov, op_ne] at h1
    rw [show W.ρ t j 2 = ln t from ln_num (by omega)] at h1
    by_contra h2
    rw [ite_eq_left (by omega)] at h1; cases h1
  · obtain ⟨j, j1, j2, j3⟩ := T.since_dom a6 hi.le (by change within _ (W.pc t i) = true; rw [h]; decide) (T.pc_lt hi)
    have hr := j3 (j + 1) (by omega) (by omega)
    have h1 := (took_br (show j < _ by omega) j2 a3 a4).2 (by
      intro h2; have h2 : (W.st t (j + 1)).pc = 846 := h2; rw [h2] at hr; revert hr; decide)
    simp only [Term.eval, op_mov, op_gt] at h1
    rw [show W.ρ t j 2 = ln t from ln_num (by omega)] at h1
    by_contra h2
    rw [ite_eq_left (by omega)] at h1; cases h1

/-- **A lane's place in the pool is one number for the whole of a turn.** -/
theorem plc_same {t : Thread k} {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs t).length) (h : 424 ≤ W.pc t i ∧ W.pc t i < 575 ∧ 424 ≤ W.pc t j ∧ W.pc t j < 575 ∨ 686 ≤ W.pc t i ∧ W.pc t i < 847 ∧ 686 ≤ W.pc t j ∧ W.pc t j < 847) (hn : trn W t i = trn W t j) : plc W t i = plc W t j := by
  have T := W.way t
  have start : ∀ {H E x : Nat}, domOk H [(H + 1, E)] = true → x < (W.runs t).length → H ≤ W.pc t x → W.pc t x < E → E ≤ 847 → H ≠ 846 → ∃ a ≤ x, W.pc t a = H ∧ trn W t a = trn W t x ∧ ∀ m, a < m → m ≤ x → H < W.pc t m ∧ W.pc t m < E := fun {H E x} hd hx h1 h2 h3 h4 => by
    rcases Nat.lt_or_eq_of_le h1 with h1 | h1
    · obtain ⟨a, a1, a2, a3, a4⟩ := dom_visit hd hx.le h1 h2 h3 h4
      exact ⟨a, a1.le, a2, a3, a4⟩
    · exact ⟨x, le_rfl, h1.symm, rfl, fun m m1 m2 => by omega⟩
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · obtain ⟨a, a1, a2, a3, a4⟩ := start singleDom hi h1 h2 (by decide) (by decide)
    obtain ⟨b, b1, b2, b3, b4⟩ := start singleDom hj h3 h4 (by decide) (by decide)
    have z : ∀ {x}, x < (W.runs t).length → W.pc t x = 424 → cnt (W.st t) 424 x = 0 := fun {x} h1 h2 => by
      have := T.pot s424 (i := x) h1.le (a := 0) (T.pc_lt h1) (by rw [show (W.st t x).pc = 424 from h2]; decide)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
    obtain rfl := T.visit_eq a2 b2 ((z (by omega) a2).trans (z (by omega) b2).symm)
    have e1 : W.ρ t i 105125 = W.ρ t a 105125 := T.same (H := 395) (by decide +kernel) (by decide) a1 hi.le fun m m1 m2 hm => by
      have := a4 m m1 m2; have hm : W.pc t m = 395 := hm; omega
    have e2 : W.ρ t j 105125 = W.ρ t a 105125 := T.same (H := 395) (by decide +kernel) (by decide) b1 hj.le fun m m1 m2 hm => by
      have := b4 m m1 m2; have hm : W.pc t m = 395 := hm; omega
    unfold plc; rw [ite_eq_left h2, ite_eq_left h4, e1, e2]
  · obtain ⟨a, a1, a2, a3, a4⟩ := start pairDom hi h1 h2 (by decide) (by decide)
    obtain ⟨b, b1, b2, b3, b4⟩ := start pairDom hj h3 h4 (by decide) (by decide)
    have z : ∀ {x}, x < (W.runs t).length → W.pc t x = 686 → (cnt (W.st t) 686 x : Int) = trn W t x := fun {x} h1 h2 => by
      have := T.pot p686 (i := x) h1.le (a := 0) (T.pc_lt h1) (by rw [show (W.st t x).pc = 686 from h2]; decide)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; unfold trn; omega
    obtain rfl := T.visit_eq a2 b2 (by have := z (by omega) a2; have := z (by omega) b2; omega)
    have e1 : W.ρ t i 110241 = W.ρ t a 110241 := T.same (H := 678) (by decide +kernel) (by decide) a1 hi.le fun m m1 m2 hm => by
      have := a4 m m1 m2; have hm : W.pc t m = 678 := hm; omega
    have e2 : W.ρ t j 110241 = W.ρ t a 110241 := T.same (H := 678) (by decide +kernel) (by decide) b1 hj.le fun m m1 m2 hm => by
      have := b4 m m1 m2; have hm : W.pc t m = 678 := hm; omega
    unfold plc; rw [ite_eq_right (by omega), ite_eq_right (by omega), e1, e2]

/-- **When a lane adds its row to the count, the row is in the pool.** -/
theorem row_added {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i j : Nat} {a : W.E} {y : Ev Loc} (ha : W.H.ev a = .own t (t, i) j y) (hpc : W.pc t i = 573 ∨ W.pc t i = 845) :
    ∃ (u : Thread k) (iu : Nat) (e0 w r : W.E) (fp : List Loc), Mate u t ∧ W.pc u iu ∈ [537, 804, 823] ∧ trn W u iu = trn W t i ∧ W.H.ev e0 = .own u (u, iu) 0 (.issue .bulkGroup) ∧ W.H.ev w = .unit e0 ⟨fp, .copy r⟩ ∧ W.H.BaseCause w a ∧
        ∀ x < 2048, ∃ l ∈ fp, k.allocLoc 1 (bufA k + (192314112 + 2048 * plc W t i) + x) = some l := by
  have hi := ev_lt ha
  have ca := add_plain ha hpc
  obtain ⟨n0, n1⟩ := add_lane (W := W) (t := t) hi
  obtain ⟨K, p, B, E, δ, hx, hδ, h1, h2, hln⟩ : ∃ K p B E δ, (K, p, B, E) ∈ loneL ∧ (p, δ) ∈ pullOut ∧ B < W.pc t i ∧ W.pc t i < E ∧ ln t = (if δ = 0 then 0 else 1) := by
    rcases hpc with h | h
    · exact ⟨526, 537, 539, 575, 0, by decide, by decide, by omega, by omega, n0 h⟩
    · rcases n1 h with h' | h'
      · exact ⟨793, 804, 806, 847, 0, by decide, by decide, by omega, by omega, h'⟩
      · exact ⟨812, 823, 826, 847, 2048, by decide, by decide, by omega, by omega, h'⟩
  obtain ⟨u, J, b1, b2, b3, b4, b5, b6⟩ := lone_done hx ha ca le_rfl h1 h2
  have hxu : (W.pc u J, δ) ∈ pullOut := by rw [b2]; exact hδ
  have hu3 : W.pc u J ∈ [537, 804, 823] := by
    simp only [pullOut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxu ⊢; omega
  have hv := done_valid TN b3 b5
  obtain ⟨dst, src, n, hl, h⟩ := pullOut_line hxu
  obtain ⟨u0', j', w1, w2, w3, v1⟩ := out_told hxu b3 b4 hl rfl
  obtain ⟨vO, hvO⟩ : ∃ v, v = bufA k + (192314112 + 2048 * plc W u0' j') := ⟨_, rfl⟩
  rw [← hvO] at v1
  obtain ⟨ls, ld, u0, a4, a5, a7⟩ := (W.nx (List.getElem?_eq_getElem b3)).rec_bytes_grp hl hv (out_size hxu b3 hl) (by decide) v1 (val b3 b4 rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu3; omega) _ _ h (fun _ => rfl))
  obtain ⟨e0, h0⟩ := b5 ((own_of (List.getElem?_eq_getElem b3)).2 (by rw [a7]; rfl) : ownAt W.runs u J 0 0 = some (.issue .bulkGroup))
  obtain ⟨-, -, -, ls', ld', r, w, u0'', vd, g1, g2, g3, g4, g5, ⟨u2, j2, x1, x2, x3, x4⟩, g7⟩ := out_events TN hxu h0
  obtain ⟨f, f1, -, f3⟩ := pulled_copy' TN ha hpc b1 hu3 b6 h0 g2
  obtain rfl : u2 = t := (x1.trans b1).eq (x2.trans hln.symm)
  have hplc : plc W u2 j2 = plc W u2 i := by
    have hbody := x3.body
    have hb : W.pc u J < 575 ∧ W.pc u2 i = 573 ∨ 686 ≤ W.pc u J ∧ W.pc u2 i = 845 := by
      rcases hpc with h | h
      · refine .inl ⟨?_, h⟩
        by_contra hc
        exact one_kind b1.symm hi b3 (past_of ha) b4 (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu3; omega) b6.symm
      · refine .inr ⟨?_, h⟩
        by_contra hc
        exact one_kind b1 b3 hi b4 (past_of ha) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu3; omega) (by omega) b6
    have hbody2 : (424 ≤ W.pc u2 j2 ∧ W.pc u2 j2 < 575 ∧ W.pc u J < 575) ∨ (686 ≤ W.pc u2 j2 ∧ W.pc u2 j2 < 847 ∧ 686 ≤ W.pc u J) := hbody.elim (fun h => .inl ⟨h.1, h.2.1, h.2.2.2⟩) fun h => .inr ⟨h.1, h.2.1, h.2.2.1⟩
    clear hbody
    exact plc_same x3.lt hi (by rcases hb with hb | hb <;> rcases hbody2 with h | h <;> omega) (x3.turn.trans b6)
  refine ⟨u, J, e0, w, r, ld', b1, hu3, b6, h0, g2, f1.reach.path f3, fun x hx => ?_⟩
  obtain ⟨hlen, hget⟩ := Front.mapM_getElem? g7
  rw [List.length_range] at hlen
  have h3 := hget x
  rw [List.getElem?_range hx, Option.bind_some, List.getElem?_eq_getElem (by omega : x < ld'.length)] at h3
  refine ⟨ld'[x]'(by omega), List.getElem_mem _, ?_⟩
  rw [← hplc, ← x4]
  exact (locGl W.set).1 h3

/-- **The turn's plain stores are before the add.** -/
theorem stores_added {t u : Thread k} {i j iu ju : Nat} {a e : W.E} {y ye : Ev Loc} (ha : W.H.ev a = .own t (t, i) j y) (hpc : W.pc t i = 573 ∨ W.pc t i = 845) (hm : Mate u t) (hu : W.pc u iu ∈ pullSt) (hn : trn W u iu = trn W t i) (he : W.H.ev e = .own u (u, iu) ju ye) : W.H.BasePath e a := by
  have hi := ev_lt ha
  have hiu := ev_lt he
  obtain ⟨⟨sm, sp, n, x, xs, hl⟩, hb⟩ := add_st_lines _ hu
  obtain ⟨J, j1, j2, j3, j4, j5⟩ := end_heard hm ha (add_plain ha hpc) le_rfl (by rcases hpc with h | h <;> rw [h] <;> decide)
  refine j5 he (plain_red he ⟨_, hl, .inr ⟨_, _, _, _, _, rfl⟩⟩) ?_
  have U := W.way u
  obtain ⟨c1, c2, -⟩ := endB_cnt (W := W) (t := u) hiu.le (U.pc_lt hiu)
  obtain ⟨d1, d2, -⟩ := endB_cnt (W := W) (t := u) j1.le (U.pc_lt j1)
  by_contra hc
  have hBJ : W.pc u J = 556 ∧ W.pc u iu < 556 ∨ W.pc u J = 828 ∧ 687 ≤ W.pc u iu ∧ W.pc u iu < 828 := by
    rcases hpc with h | h <;> rw [h] at j3
    · refine .inl ⟨j3, ?_⟩
      by_contra h'
      exact one_kind hm.symm hi hiu (past_of ha) (past_of he) (by omega) (by omega) hn.symm
    · refine .inr ⟨j3, ?_⟩
      by_contra h'
      exact one_kind hm hiu hi (past_of he) (past_of ha) (by omega) (by omega) hn
  have hne : J ≠ iu := fun h => by rw [h] at hBJ; omega
  have key : ∀ {B : Nat}, W.pc u J = B → cnt (W.st u) B J + 1 ≤ cnt (W.st u) B iu := fun {B} h => by
    have := U.cnt_mono (K := B) (show J + 1 ≤ iu by omega)
    simp only [cnt, show (W.st u J).pc = B from h, ite_true] at this; exact this
  rcases hBJ with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · have := key h1; have := c1 (by omega); omega
  · have := key h1; have := c2 (by omega); have := d2 (by omega); omega
end World
end Lachesis.MegaMoe
