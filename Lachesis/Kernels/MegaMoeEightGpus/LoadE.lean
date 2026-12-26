import Kernels.MegaMoeEightGpus.LoadV
import Kernels.MegaMoeEightGpus.LackE
import Kernels.MegaMoeEightGpus.StageZ
import Kernels.MegaMoeEightGpus.Epi

/-! # Behind the end of the tasks all uses of the stages are over

Who of the epilogue is past its barrier with the matrix work has done all rounds, and so have the matrix unit and the relay: the waits of each step have heard the fills, and the epilogue's wait for each round's results has heard the commit behind what was taken. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

theorem put_task : ∀ x ∈ putCp, ∀ r < 2, within (byeOf (if x.2 = 2 then 6 else if x.2 = 0 ∨ x.2 = 3 ∨ x.2 = 4 then 4 else 5) r).D x.1 = true := by decide +kernel
theorem take_task : ∀ x ∈ takeL, within (byeOf 6 0).D x.1 = true := by decide +kernel
/-- The lines of the epilogue's and the matrix work's barrier, by role: behind the loop's end. -/
theorem nine_roles : ((barLs 9).all fun p => Nat.ble 24 p && Nat.blt p 6503 && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || (!Nat.ble 8 w || Nat.beq p 5774) && (!Nat.beq w 6 || Nat.beq p 2392)) = true := by decide +kernel
theorem nine_far : ∀ p ∈ barLs 9, p ≠ 3458 ∧ p ∉ stLs 6 0 ∧ p ∉ stLs 6 1 := by decide
theorem byes_pre : ∀ r < 2, within preL (byeOf 6 r).b = true ∧ within (byeOf 6 r).S 2392 = true := by decide +kernel
theorem byes_ep : ((List.range 16).all fun w => (List.range 2).all fun r => !Nat.ble 8 w || within (byeOf w r).S 5774 && Nat.beq (byeOf w r).b 3441 && Nat.beq (lpOf w r).K 3436) = true := by decide +kernel

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- A round of whose task a block has been told: all its words have been posted there. -/
theorem Told7.word {c n : Nat} (h : Told7 W c n) {m : Nat} (hm : m ≤ n) {x : Nat} (hx : x < 8) : ∃ z, W.Posted c m x z := by
  obtain ⟨z, u, iu, a1, a2, a3, a4, a5, a6, T, tm, a7, a8, a9⟩ := h m hm
  have := List.getElem?_eq_getElem (l := T) (i := x) (by rw [row_len a7]; exact hx)
  exact ⟨_, u, iu, a1, a2, a3, a4, a5, a6, T, _, a7, this, rfl⟩
/-- **A task's round is before the round of the end**, told to either block of the pair. -/
theorem task_before (TN : Sums W) {c c' n m y : Nat} (hc : ld c = ld c') (h : Told7 W c m) (h1 : W.Posted c m 0 y) (hy : y ≠ 0) (h0 : W.Posted c' n 0 0) : m < n := by
  by_contra hx
  obtain ⟨z, h2⟩ := h.word (Nat.le_of_not_lt hx) (x := 0) (by decide)
  obtain rfl := post_pair TN h2 h0 hc
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hx) with h3 | rfl
  · exact (job_order TN h2 h1 h3).2 rfl
  · exact hy (posted_one h1 h2)

theorem fill_task {c j g : Nat} {e i0 : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit} (F : Fills W c j g e t i i0 b) : ∃ y, y ≠ 0 ∧ W.Posted c (turnOf W c g) 0 y := by
  obtain ⟨-, a1, n, g', a2, a3, a4⟩ := act_round (puts_act _ F.line).1 (ev_lt F.issue) (past_of F.issue) rfl
  obtain rfl : g' = g := by have := F.step; omega
  have hw := (full_role (puts_full _ F.line).1 (ev_lt F.issue) (past_of F.issue) rfl).2.2.1
  have hD := put_task _ F.line (rk t) (rk_lt t)
  rw [← hw] at hD
  obtain ⟨n', y, b1, b2, b3⟩ := heard_task ⟨a1.1, by omega⟩ (ev_lt F.issue) (past_of F.issue) hD
  obtain rfl : n' = n := by omega
  rw [← F.cta, a4]; exact ⟨y, b2, b3⟩
theorem take_task_ {c g : Nat} {e i0 : W.E} {t : Thread k} {i δ : Nat} {b : Access Loc W.E .unit} {a : AsyncOp} (T : Takes W c g e t i δ i0 b a) : ∃ y, y ≠ 0 ∧ W.Posted t.1 (turnOf W t.1 g) 0 y := by
  obtain ⟨n, g', a2, a3, a4, -⟩ := take_step T.line (ev_lt T.issue) (past_of T.issue) T.who.1 T.who.2.1
  obtain rfl : g' = g := by have := T.step; omega
  have hw := T.who.1
  obtain ⟨n', y, b1, b2, b3⟩ := heard_task ⟨by omega, by omega⟩ (ev_lt T.issue) (past_of T.issue) (by rw [T.who.1, T.who.2.1]; exact take_task _ T.line)
  obtain rfl : n' = n := by omega
  rw [a4]; exact ⟨y, b2, b3⟩

theorem nine_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ barLs 9) : (8 ≤ wp t → W.pc t i = 5774) ∧ (wp t = 6 → W.pc t i = 2392) := by
  have h1 := List.all_eq_true.1 nine_roles _ h
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h1
  have h4 := List.all_eq_true.1 (List.all_eq_true.1 h1.2 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp h1.1, Bool.not_true, Bool.false_or] at h4
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_dec, decide_eq_true_eq] at h4
  exact ⟨fun h => h4.1.resolve_left fun h' => h' h, fun h => h4.2.resolve_left fun h' => h' h⟩

/-- **A thread of the epilogue behind its barrier with the matrix work** has waited for the results of all rounds. -/
theorem epi_all {t : Thread k} (hw : 8 ≤ wp t) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 0 < cntL (barLs 9) (W.st t) i) : ∃ n, W.Posted t.1 n 0 0 ∧ n ≤ cnt (W.st t) 3458 i := by
  obtain ⟨j, h1, h2, -⟩ := cntL_nth h
  have h2 : W.pc t j ∈ barLs 9 := h2
  have hjl : j < (W.runs t).length := by omega
  have h3 := (nine_at hjl (hp.mono h1.le) h2).1 hw
  have hb := List.all_eq_true.1 (List.all_eq_true.1 byes_ep (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [Bool.or_eq_true, Bool.not_eq_true', ble_dec, decide_eq_false_iff_not] at hb
  have hb := hb.resolve_left fun h => h hw
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hb
  obtain ⟨m, n, k3, k4, k5, k2, -⟩ := heard_end (v := t) ⟨by omega, by omega⟩ hjl (hp.mono h1.le) (by rw [h3]; exact hb.1.1)
  refine ⟨n, k2, ?_⟩
  rw [hb.1.2] at k4
  have hml : m < (W.runs t).length := by omega
  have e1 := (W.way t).pot acE hml.le (by rw [show (W.st t m).pc = 3441 from k4]; decide) (a := 1) (by rw [show (W.st t m).pc = 3441 from k4]; decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1
  have := (W.way t).cnt_mono (K := 3458) (show m ≤ i by omega)
  unfold rnd at k5
  rw [show (lp t).K = 3436 from hb.2] at k5
  omega

/-- And a lane of the matrix unit or of the relay at that barrier has waited for the stages of all steps. -/
theorem mat_all {t : Thread k} (hw : wp t = 6) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ barLs 9) : ∃ n, W.Posted t.1 n 0 0 ∧ begins W t.1 n ≤ stp W t i := by
  have h3 := (nine_at hi hp h).2 hw
  obtain ⟨hb, hS⟩ := byes_pre (rk t) (rk_lt t)
  obtain ⟨m, n, k3, k4, k5, k2, -⟩ := heard_end (v := t) ⟨by omega, by omega⟩ hi hp (by rw [h3, hw]; exact hS)
  refine ⟨n, k2, ?_⟩
  obtain ⟨n', a1, a2⟩ := step_pre (t := t) (i := m) (by omega) (hp.mono k3.le) (by rw [k4, hw]; exact hb)
  obtain rfl : n' = n := by omega
  rw [← a2]
  exact cntL_mono k3.le

/-- **What was filled is there for whoever is behind that barrier.** -/
theorem fill_over (TN : Sums W) (TA : ToldAll W) {c j g : Nat} {e i0 e' : W.E} {t t' : Thread k} {i i' j' : Nat} {b : Access Loc W.E .unit} {y : Ev Loc} (F : Fills W c j g e t i i0 b) (he : W.H.ev e' = .own t' (t', i') j' y) (hc : t'.1.val = c) (hw : 8 ≤ wp t') (h : 0 < cntL (barLs 9) (W.st t') i') (tc : W.H.tcgen05 e' = false) : W.H.BaseCause e e' := by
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
  obtain ⟨y, y1, y2⟩ := fill_task F
  have hgn := task_before TN rfl (fill_told F) y2 y1 (u1 ▸ m1)
  have hg : g < stp W u iu := by
    refine lt_of_lt_of_le (round_in (len_pos W c) g).2 (le_trans ?_ m2)
    rw [u1]; exact steps_mono hgn
  obtain ⟨jq, qu, o, sc, v, h1, h2, -, -, h5, h6⟩ := stage_there TN ⟨by omega, by omega⟩ l5 hg
  rw [u2, u1] at h6
  refine (fill_wait TN TA F h6 (by simp only [lapW, ite_true]; omega)).path (bar_cross (b := 9) h5 he (u1.trans hc.symm) hu9 ht9 (fun hb => ?_) (Nat.lt_of_le_of_lt (cntL_mono h1.le) (by rw [show cntL (barLs (9 : Fin 16).val) (W.st u) iu = 0 from l4]; exact h)) (by simp [Exec.tcgen05, h5]) tc)
  have hb := nine_far _ hb
  rw [u2] at h2
  rcases (show rk u = 0 ∨ rk u = 1 by have := rk_lt u; omega) with hr | hr <;> rw [hr] at h2
  · exact hb.2.1 h2
  · exact hb.2.2 h2

/-- **And what was taken is over**, in either block. -/
theorem take_over (TN : Sums W) {c g : Nat} {e i0 e' : W.E} {t t' : Thread k} {i i' j' δ : Nat} {b : Access Loc W.E .unit} {a : AsyncOp} {y : Ev Loc} (T : Takes W c g e t i δ i0 b a) (he : W.H.ev e' = .own t' (t', i') j' y) (hc : ld t'.1 = ld c) (hw : 8 ≤ wp t') (h : 0 < cntL (barLs 9) (W.st t') i') (tc : W.H.tcgen05 e' = false) : W.H.BaseCause e e' := by
  obtain ⟨n, m1, m2⟩ := epi_all hw (ev_lt he).le (past_of he) h
  obtain ⟨y, y1, y2⟩ := take_task_ T
  have hgn := task_before TN (T.who.2.2.trans hc.symm) (take_told T) y2 y1 m1
  generalize hN : turnOf W t.1 g = N at hgn
  obtain ⟨jq, q, v, h1, h2, h3, h4, -⟩ := epi_there TN he (n := N) (by omega)
  obtain ⟨⟨u, iu, s, is, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩, -⟩ := tfull_heard TN h4 h2 h3 le_rfl rfl
  have hy : (W.pc u iu, 2358) ∈ commitL := by rw [g3]; decide
  obtain ⟨k1, k2⟩ := commit_ev g9.hit hy g1
  obtain ⟨b1, hb1⟩ := issue_unit k1
  have hut : u.1.val = t.1.val := by have := T.who.2.1; have := T.who.2.2; unfold rk ld at *; omega
  exact ((take_done T k1 k2 hy ⟨g8, g6, g7.trans (hc.trans T.who.2.2.symm)⟩ (by rw [g5, hut, ← hN]; exact (round_in (len_pos W t.1) g).2)).reach.path (g11.base (by simp [Exec.IsRestrictedFence, hb1]) (by simp [Exec.IsRestrictedFence, h4]))).path (path h4 he (.inl h1) (by simp [Exec.tcgen05, h4]) tc)
end World
end Lachesis.MegaMoeEightGpus
