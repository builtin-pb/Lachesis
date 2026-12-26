import Kernels.MegaMoe.LoadV
import Kernels.MegaMoe.LackR1
import Kernels.MegaMoe.CellsA
import Kernels.MegaMoe.Epi

/-! # Behind the end of the tasks all uses of the stages are over

Who of the epilogue is past its barrier with the matrix work has done all rounds, and so have the matrix unit and the relay: the waits of each step have heard the fills, and the epilogue's wait for each round's results has heard the commit behind what was taken. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

theorem put_turn : ∀ x ∈ putCp, ∃ y ∈ inL, 1 ≤ y.2.2.2 ∧ y.1 ≤ x.1 ∧ x.1 < y.2.1 := by decide
theorem take_turn : ∀ x ∈ takeL, ∃ y ∈ inL, 1 ≤ y.2.2.2 ∧ y.1 ≤ x.1 ∧ x.1 < y.2.1 := by decide
theorem put_tabs : ∀ x ∈ putCp, (if x.2 = 2 then 6 else if x.2 = 0 ∨ x.2 = 3 ∨ x.2 = 4 then 4 else 5) = 4 ∧ tab World.laL.lK x.1 = some 0 ∧ tab World.laL.lA x.1 = some 0 ∨ (if x.2 = 2 then 6 else if x.2 = 0 ∨ x.2 = 3 ∨ x.2 = 4 then 4 else 5) = 5 ∧ tab World.lbL.lK x.1 = some 0 ∧ tab World.lbL.lA x.1 = some 0 := by decide +kernel
theorem take_tabs : ∀ x ∈ takeL, tab World.mmL.lK x.1 = some 0 ∧ tab World.mmL.lA x.1 = some 0 := by decide +kernel
theorem nine_roles : ((barLs 9).all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || (!Nat.ble 8 w || Nat.beq p 5403) && (!Nat.beq w 6 || Nat.beq p 2346)) = true := by decide +kernel
theorem ep_wait : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2919, 0), (2919, 2941, 1), (2941, 5395, 0)]) [(2918, 1), (2940, -1)] q = true := acE

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}
namespace World

/-- **Who works in a step has been told a task in its round and in each before.** -/
theorem told_tasks {t : Thread k} (hc : Con t) {i g : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hx : ∃ y ∈ inL, 1 ≤ y.2.2.2 ∧ y.1 ≤ W.pc t i ∧ W.pc t i < y.2.1) (hk : tab (lp t).lK (W.pc t i) = some 0) (ha : tab (lp t).lA (W.pc t i) = some 0) (hg : stp W t i = g + 1) {n : Nat} (hn : n ≤ g / 16) : ∃ y, y ≠ 0 ∧ Posted W t.1 n 0 y := by
  obtain ⟨⟨a, b, v, x⟩, h1, h2, h3, h4⟩ := hx
  obtain ⟨m, h5, h6, h7, -⟩ := step_in hi hp h1 h3 h4
  have h2 : 1 ≤ x := h2
  refine heard_task hc hi.le hp ?_
  have e1 := (W.way t).pot (lp1 t).hK hi.le ((W.way t).pc_lt hi) hk
  have e2 := (W.way t).pot (lp2 t).hA hi.le ((W.way t).pc_lt hi) ha
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1 e2
  unfold rnd at h5; omega

theorem fill_tasks {c j g : Nat} {e i0 : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit} (F : Fills W c j g e t i i0 b) {n : Nat} (hn : n ≤ g / 16) : ∃ y, y ≠ 0 ∧ Posted W c n 0 y := by
  have hi := ev_lt F.issue
  have hp := past_of F.issue
  have hw := (full_role (puts_full _ F.line).1 hi hp rfl).2.2.1
  have key : Con t ∧ tab (lp t).lK (W.pc t i) = some 0 ∧ tab (lp t).lA (W.pc t i) = some 0 := by
    rcases put_tabs _ F.line with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have h4 : wp t = 4 := hw.trans h1
      have : lp t = laL := by unfold lp; rw [h4]; rfl
      rw [this]; exact ⟨⟨by omega, by omega⟩, h2, h3⟩
    · have h4 : wp t = 5 := hw.trans h1
      have : lp t = lbL := by unfold lp; rw [h4]; rfl
      rw [this]; exact ⟨⟨by omega, by omega⟩, h2, h3⟩
  rw [← F.cta]
  exact told_tasks key.1 hi hp (put_turn _ F.line) key.2.1 key.2.2 F.step hn

theorem take_tasks {c g : Nat} {e i0 : W.E} {t : Thread k} {i δ : Nat} {b : Access Loc W.E .unit} {a : AsyncOp} (T : Takes W c g e t i δ i0 b a) {n : Nat} (hn : n ≤ g / 16) : ∃ y, y ≠ 0 ∧ Posted W t.1 n 0 y := by
  have h1 := T.who.1
  have : lp t = mmL := by unfold lp; rw [h1, T.who.2.1]; rfl
  obtain ⟨h2, h3⟩ := take_tabs _ T.line
  exact told_tasks ⟨by omega, by omega⟩ (ev_lt T.issue) (past_of T.issue) (take_turn _ T.line) (by rw [this]; exact h2) (by rw [this]; exact h3) T.step hn

/-- **A thread of the epilogue behind its barrier with the matrix work** has waited for the results of all rounds. -/
theorem epi_all {t : Thread k} (hw : 8 ≤ wp t) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 0 < cntL (barLs 9) (W.st t) i) : ∃ n, Posted W t.1 n 0 0 ∧ n ≤ cnt (W.st t) 2940 i := by
  obtain ⟨j, h1, h2, -⟩ := cntL_nth h
  have h2 : W.pc t j ∈ barLs 9 := h2
  have hjl : j < (W.runs t).length := by omega
  have h3 : W.pc t j = 5403 := by
    have h4 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 nine_roles _ h2) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
    rw [role hjl (hp.mono h1.le) ((by decide : ∀ p ∈ barLs 9, 24 ≤ p) _ h2), Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ble_dec, decide_eq_false_iff_not, Nat.beq_eq] at h4
    exact h4.1.resolve_left fun h => h hw
  have f4 : Nat.beq (wp t) 4 = false := by rw [beq_dec]; exact decide_eq_false (by omega)
  have f5 : Nat.beq (wp t) 5 = false := by rw [beq_dec]; exact decide_eq_false (by omega)
  have f6 : Nat.beq (wp t) 6 = false := by rw [beq_dec]; exact decide_eq_false (by omega)
  have hx : exitOf (wp t) (rk t) = (2920, 2923, 5395, [(5395, 5873), (5923, 5924)]) := by simp only [exitOf, f4, f5, f6, Bool.cond_false]
  have hK : (lp t).K = 2918 := by simp only [lp, lpOf, f4, f5, f6, Bool.cond_false]; rfl
  obtain ⟨n, m, -, k2, k3, k4, k5, -⟩ := heard_end (t := t) ⟨by omega, by omega⟩ hjl.le (hp.mono h1.le) (by unfold exitS; rw [hx, h3]; rfl)
  refine ⟨n, k2, ?_⟩
  have k4 : W.pc t m = 2923 := by rw [k4]; unfold exitB; rw [hx]
  have hml : m < (W.runs t).length := by omega
  have e1 := (W.way t).pot ep_wait hml.le ((W.way t).pc_lt hml) (a := 1) (by rw [show (W.st t m).pc = 2923 from k4]; decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1
  have := (W.way t).cnt_mono (K := 2940) (show m ≤ i by omega)
  unfold rnd at k5; rw [hK] at k5; change cnt (W.st t) 2918 m = n + 1 at k5; omega

/-- And a lane of the matrix unit or of the relay at that barrier has waited for the stages of all steps. -/
theorem mat_all {t : Thread k} (hw : wp t = 6) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ barLs 9) : ∃ n, Posted W t.1 n 0 0 ∧ 16 * n ≤ stp W t i := by
  have h3 : W.pc t i = 2346 := by
    have h4 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 nine_roles _ h) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
    rw [role hi hp ((by decide : ∀ p ∈ barLs 9, 24 ≤ p) _ h), Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h4
    exact Nat.beq_eq.mp (h4.2.resolve_left fun h => by rw [hw] at h; cases h)
  have hr := rk_lt t
  have hS : within (exitS t) (W.pc t i) = true ∧ within preL (exitB t) = true := by
    unfold exitS exitB
    rw [h3, hw]
    rcases (show rk t = 0 ∨ rk t = 1 by omega) with h | h <;> rw [h] <;> decide
  obtain ⟨n, m, -, k2, k3, k4, k5, -⟩ := heard_end (t := t) ⟨by omega, by omega⟩ hi.le hp hS.1
  refine ⟨n, k2, ?_⟩
  have := step_pre (t := t) (i := m) (by omega) (hp.mono k3.le) (by rw [k4]; exact hS.2)
  have h5 := cntL_mono (L := stLs (wp t) (rk t)) (st := W.st t) k3.le
  unfold stp at this ⊢; omega

/-- **What was filled is there for whoever is behind that barrier.** -/
theorem fill_over (TN : Totals W N) {c j g : Nat} {e i0 e' : W.E} {t t' : Thread k} {i i' j' : Nat} {b : Access Loc W.E .unit} {y : Ev Loc} (F : Fills W c j g e t i i0 b) (he : W.H.ev e' = .own t' (t', i') j' y) (hc : t'.1.val = c) (hw : 8 ≤ wp t') (h : 0 < cntL (barLs 9) (W.st t') i') (tc : W.H.tcgen05 e' = false) : W.H.BaseCause e e' := by
  -- a lane of the block's matrix unit or relay
  obtain ⟨u, u1, u2, -⟩ := W.thread c 6 0 (by have := W.set.cta t'; omega) (by decide) (by decide)
  have hu9 : wp u ∈ barW (9 : Fin 16).val := by rw [u2]; decide
  have ht9 : wp t' ∈ barW (9 : Fin 16).val := by
    have := W.wp_lt t'
    change _ ∈ [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hi' := ev_lt he
  obtain ⟨_, -, _, _, _, q, -, -, -, -, a3⟩ := Epi.bar_past (b := 9) (n := 0) hi'.le (past_of he) ht9 h
  obtain ⟨iu, _, a, l1, l2, l3, l4, l5, -, -⟩ := bar_heard a3 (Nat.lt_succ_self _) (u1.trans hc.symm) hu9
  obtain ⟨n, m1, m2⟩ := mat_all u2 l1 l2 l3
  have hgn : g / 16 < n := by
    by_contra hx
    obtain ⟨y, y1, y2⟩ := fill_tasks F (Nat.not_lt.1 hx)
    exact y1 (post_pair y2 m1 (by rw [u1]))
  obtain ⟨jq, qu, o, sc, v, h1, h2, -, -, h5, h6⟩ := stage_there TN ⟨by omega, by omega⟩ l5 (n := g) (by omega)
  rw [u2, u1] at h6
  refine (fill_wait TN F h6 (by simp only [lapW, ite_true]; omega)).path (bar_cross (b := 9) h5 he (u1.trans hc.symm) hu9 ht9 (fun hb => ?_) (Nat.lt_of_le_of_lt (cntL_mono h1.le) (by rw [show cntL (barLs (9 : Fin 16).val) (W.st u) iu = 0 from l4]; exact h)) (by simp [Exec.tcgen05, h5]) tc)
  have hb : W.pc u jq ∈ barLs 9 := hb
  rw [u2] at h2
  exact (by decide : ∀ r < 2, ∀ p ∈ stLs 6 r, p ∉ barLs 9) _ (rk_lt u) _ h2 hb

/-- **And what was taken is over**, in either block. -/
theorem take_over (TN : Totals W N) {c g : Nat} {e i0 e' : W.E} {t t' : Thread k} {i i' j' δ : Nat} {b : Access Loc W.E .unit} {a : AsyncOp} {y : Ev Loc} (T : Takes W c g e t i δ i0 b a) (he : W.H.ev e' = .own t' (t', i') j' y) (hc : ld t'.1 = ld c) (hw : 8 ≤ wp t') (h : 0 < cntL (barLs 9) (W.st t') i') (tc : W.H.tcgen05 e' = false) : W.H.BaseCause e e' := by
  obtain ⟨n, m1, m2⟩ := epi_all hw (ev_lt he).le (past_of he) h
  have hgn : g / 16 < n := by
    by_contra hx
    obtain ⟨y, y1, y2⟩ := take_tasks T (Nat.not_lt.1 hx)
    exact y1 (post_pair y2 m1 (T.who.2.2.trans hc.symm))
  obtain ⟨jq, q, v, h1, h2, h3, h4, -⟩ := epi_there TN he (n := g / 16) (by omega)
  obtain ⟨⟨u, iu, s, is, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩, -⟩ := tfull_told TN h4 h2 h3 le_rfl rfl
  have hy : (W.pc u iu, 2312) ∈ comL := by rw [g3]; decide
  obtain ⟨k1, k2⟩ := commit_ev g9.hit hy g1
  obtain ⟨b1, hb1⟩ := issue_unit k1
  exact ((take_done T k1 k2 hy ⟨g8, g6, g7.trans (hc.trans T.who.2.2.symm)⟩ (by rw [g5]; omega)).reach.path (g11.base (by simp [Exec.IsRestrictedFence, hb1]) (by simp [Exec.IsRestrictedFence, h4]))).path (path h4 he (.inl h1) (by simp [Exec.tcgen05, h4]) tc)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.fill_over
#print axioms Lachesis.MegaMoe.World.take_over
