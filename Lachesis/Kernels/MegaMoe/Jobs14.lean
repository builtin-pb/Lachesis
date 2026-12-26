import Kernels.MegaMoe.Jobs13

/-! # Every task is told, and over behind the farewell

A scheduler leaves when its own queue of the second matrix is past the tasks, and each queue is some pair's own; so all tickets of the second matrix are drawn, and told. The one of the last block was told after both first counters had been seen past all tasks: so those are drawn too. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem end_stays : onceOk len [2700] [(2701, 2731), (5923, 5924)] = true := by decide +kernel
/-- The queue of a counter, among the two of its matrix. -/
theorem draw_queue : ∀ x ∈ draws, ∀ c < 148, ∀ q < 2, (ctr c x.2.1 = 28 + 4 * q → x.2.2.1 ≤ 1310 ∧ (c / 2 + oth x.2.2.1) % 2 = q) ∧ (ctr c x.2.1 = 36 + 4 * q → 1310 < x.2.2.1 ∧ (c / 2 + oth x.2.2.1) % 2 = q) := by decide +kernel
theorem draw_of {p : Nat} (h : p ∈ drawL) : ∃ K s v b, (K, p, s, v, b) ∈ draws := by
  simp only [drawL, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  exacts [⟨_, _, _, _, .head _⟩, ⟨_, _, _, _, .tail _ (.head _)⟩, ⟨_, _, _, _, .tail _ (.tail _ (.head _))⟩, ⟨_, _, _, _, .tail _ (.tail _ (.tail _ (.head _)))⟩]

theorem past_all {S m y c : Nat} (h0 : 0 < S) (h1 : 8 * (S - 1) + 8 ≤ m % 2 ^ 32) (h2 : m % 2 ^ 32 = (y % 2 ^ 32 + 1) % 2 ^ 32) (h3 : y % 2 ^ 32 < c) : 8 * S ≤ c := by omega
theorem queue_in : ∀ q < 2, 28 + 4 * q ∈ ctrL ∧ 36 + 4 * q ∈ ctrL ∧ ctr (2 * q) 2590 = 36 + 4 * q := by decide

namespace World
variable {N : Nat → Nat}

/-- The lane of a ticket below a counter's count. -/
theorem has_ticket (TN : Lanes W N) {o r : Nat} (ho : o ∈ ctrL) (h : r < (W.drawn o).card) : ∃ v i p x e, W.Tix v i p e x ∧ ctr v.1 p = o ∧ x % 2 ^ 32 = r := by
  classical
  obtain ⟨a, ha, hr⟩ := (counted ho).card_surj W.ha h
  obtain ⟨v, i, p, x, X, hc⟩ := mem_drawn.1 ha
  refine ⟨v, i, p, x, a, X, hc, ?_⟩
  rw [tix_num TN X, hc]; unfold rank; convert hr

/-- A ticket that was drawn is below the count. -/
theorem below_count (TN : Lanes W N) {v : Thread k} {i p x : Nat} {e : W.E} (X : W.Tix v i p e x) : x % 2 ^ 32 < (W.drawn (ctr v.1 p)).card := by
  rw [tix_num TN X]; exact rank_lt (mem_drawn.2 ⟨_, _, _, _, X, rfl⟩)

/-- The scheduler of a block comes to one line at its barrier. -/
theorem sched_bar {v : Thread k} (hv : wp v = 7) {I : Nat} (hI : I < (W.runs v).length) (hp : W.Past v I) (h : W.pc v I ∈ barLs 9) : W.pc v I = 2729 := by
  have h2 := List.all_eq_true.1 bye_role _ h
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Bool.or_eq_true, Nat.beq_eq] at h2
  rcases h2.2 with h3 | h3
  · exact h3
  · have h4 := W.role hI hp h2.1.1
    have h5 := List.all_eq_true.1 h3 (rk v) (List.mem_range.2 (rk_lt v))
    rw [show 14 + rk v = 2 * wp v + rk v by omega, h4] at h5; cases h5

/-- **All tasks are drawn**, once all schedulers have left. -/
theorem all_drawn (TN : Lanes W N) (hA : ∀ v : Thread k, 4 ≤ wp v → ∃ I, I < (W.runs v).length ∧ W.Past v I ∧ W.pc v I ∈ barLs 9) (h0 : 0 < sumTo N 32) {q : Nat} (hq : q < 2) :
    4 * sumTo N 32 ≤ (W.drawn (36 + 4 * q)).card ∧ 8 * sumTo N 32 ≤ (W.drawn (28 + 4 * q)).card := by
  have hB := sum_blk TN.small
  have second : ∀ q < 2, 4 * sumTo N 32 ≤ (W.drawn (36 + 4 * q)).card := fun q hq => by
    obtain ⟨t, hc, hw, hl⟩ := W.thread (2 * q) 7 0 (by omega) (by decide) (by decide)
    obtain ⟨I, hI, hp, hb⟩ := hA t (by omega)
    have hr : rk t = 0 := by unfold rk; omega
    obtain ⟨J, J1, J2, J3, J4, -, -, g, T, ⟨g1, g2, g3, g4⟩, h5⟩ := left_end TN hr hI hp (sched_bar hw hI hp hb)
    obtain ⟨w, i0, e, x, a1, a2, a3, a4, a5, -, -⟩ := heard_draw (.tail _ (.tail _ (.head _)) : (2584, 2590, 2592, 137376, 2588) ∈ draws) (g1.trans (J1.trans hI)) (J3.mono g1) g2
    have h6 := below_count TN a1
    rw [g4] at a5
    rw [show ctr w.1 2590 = 36 + 4 * q by rw [a2, hc]; exact (queue_in q hq).2.2, ← a5] at h6
    omega
  refine ⟨second q hq, ?_⟩
  -- the last block's ticket of the second matrix
  obtain ⟨v, i, p, x, e, X, hc, hx⟩ := has_ticket TN (o := 36) (r := 4 * (sumTo N 32 - 1)) (by decide) (by have : 4 * sumTo N 32 ≤ (W.drawn 36).card := second 0 (by decide); omega)
  obtain ⟨K, s, vv, b, hd⟩ := draw_of X.low
  have hs := ((draw_queue _ hd v.1 (W.set.cta v) 0 (by decide)).2 hc).1
  have hwd : wd s = 4 := by unfold wd; rw [ite_eq_right (by exact Nat.not_le_of_lt hs)]
  obtain ⟨w7, r0⟩ := draw_who X.lt X.past (by rw [X.pc]; exact X.low)
  obtain ⟨I, hI, hp, hb⟩ := hA v (by omega)
  obtain ⟨n, -, hj⟩ := low_told TN hd X (by rw [hx, hwd]; omega) hI hp (sched_bar w7 hI hp hb)
  obtain ⟨j, j1, j2, j3, j4⟩ := hj hs
  rw [hx, hwd, Nat.mul_div_cancel_left _ (by decide)] at j4
  obtain ⟨i', e', m, c, -, hpc, he, hm⟩ := two_polls j1 j2 j3 j4 (by omega) (28 + 4 * q) (by omega)
  obtain ⟨u, i2, p2, y, a, Y, hc2, -, -, hy⟩ := poll_from (queue_in q hq).1 hpc he (by omega)
  have h7 := below_count TN Y
  rw [hc2] at h7
  exact past_all h0 hm hy h7

/-- Behind the end's letter the scheduler begins no round. -/
theorem no_more {u : Thread k} {i j : Nat} (hi : i < (W.runs u).length) (hj : j < (W.runs u).length) (hp : W.Past u i) (h : W.pc u i = 2711) (h' : W.pc u j = 2689) : j < i := by
  by_contra hn
  have T := W.way u
  obtain ⟨b, b1, b2, b3, b4, -, -⟩ := arrived W hi.le hp h (by decide) line2692.2.2.2.2.1 (by decide) (by decide) (by decide)
  have h1 := T.inside end_stays (show b + 1 < j by rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hn) with h2 | h2 <;> [omega; (rw [h2, h'] at h; cases h)]) hj.le (T.pc_lt hj) (by rw [show (W.st u (b + 1)).pc = 2700 from b4]; simp) (never (by omega) hj.le (T.pc_lt (by omega)) (T.pc_lt hj))
  rw [show (W.st u j).pc = 2689 from h'] at h1; cases h1

/-- **When a thread is past the farewell, every task is over.** -/
theorem over_all (TN : Lanes W N) {e2 : W.E} {t : Thread k} {i2 j2 : Nat} {y2 : Ev Loc} (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (ht : Aft W t i2) {kd0 b s : Nat} (hk : kd0 = 1 ∧ s < 16 ∨ kd0 = 2 ∧ s < 8) (hb : b < sumTo N 32) :
    ∃ c n, Job W c n kd0 b s ∧ ∀ v : Thread k, Con v → ld v.1 = ld c → ∃ (e1 : W.E) (i j : Nat) (y : Ev Loc), W.H.ev e1 = .own v (v, i) j y ∧ Fore W v i ∧ n + 2 ≤ rnd W v i := by
  have hA := all_gone h2 ht
  obtain ⟨c, n, hld, hJ⟩ : ∃ c n, ld c = c ∧ ∀ c', ld c' = c → Job W c' n kd0 b s := by
    -- a ticket, its lane, its telling
    have go : ∀ {o r K p s1 vv b1 : Nat} {v : Thread k} {i x : Nat} {e : W.E}, (K, p, s1, vv, b1) ∈ draws → W.Tix v i p e x → x % 2 ^ 32 = r → r < wd s1 * sumTo N 32 → kd s1 = kd0 → r / wd s1 = b → slice s1 v.1 r = s → ∃ c n, ld c = c ∧ ∀ c', ld c' = c → Job W c' n kd0 b s := fun {o r K p s1 vv b1 v i x e} hd X hx hr h3 h4 h5 => by
      obtain ⟨w7, w0⟩ := draw_who X.lt X.past (by rw [X.pc]; exact X.low)
      obtain ⟨I, hI, hp, hb⟩ := hA v (by omega)
      obtain ⟨n, hn, -⟩ := low_told TN hd X (by rw [hx]; exact hr) hI hp (sched_bar w7 hI hp hb)
      rw [hx, h3, h4, h5] at hn
      exact ⟨v.1, n, by unfold ld; unfold rk at w0; omega, hn⟩
    rcases hk with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
    · have hq : s / 8 < 2 := by omega
      obtain ⟨v, i, p, x, e, X, hc, hx⟩ := has_ticket TN (o := 28 + 4 * (s / 8)) (r := 8 * b + s % 8) (queue_in _ hq).1 (by have := (all_drawn TN hA (by omega) hq).2; omega)
      obtain ⟨K, s1, vv, b1, hd⟩ := draw_of X.low
      obtain ⟨q1, q2⟩ := (draw_queue _ hd v.1 (W.set.cta v) _ hq).1 hc
      have q1 : s1 ≤ 1310 := q1
      have q2 : (v.1.val / 2 + oth s1) % 2 = s / 8 := q2
      have hwd : wd s1 = 8 := by unfold wd; rw [ite_eq_left q1]
      exact go (o := 0) hd X hx (by rw [hwd]; omega) (by unfold kd; rw [ite_eq_left q1]) (by rw [hwd]; omega) (by rw [slice, hwd, q2]; omega)
    · have hq : s / 4 < 2 := by omega
      obtain ⟨v, i, p, x, e, X, hc, hx⟩ := has_ticket TN (o := 36 + 4 * (s / 4)) (r := 4 * b + s % 4) (queue_in _ hq).2.1 (by have := (all_drawn TN hA (by omega) hq).1; omega)
      obtain ⟨K, s1, vv, b1, hd⟩ := draw_of X.low
      obtain ⟨q1, q2⟩ := (draw_queue _ hd v.1 (W.set.cta v) _ hq).2 hc
      have q1 : ¬s1 ≤ 1310 := Nat.not_le_of_lt q1
      have q2 : (v.1.val / 2 + oth s1) % 2 = s / 4 := q2
      have hwd : wd s1 = 4 := by unfold wd; rw [ite_eq_right q1]
      exact go (o := 0) hd X hx (by rw [hwd]; omega) (by unfold kd; rw [ite_eq_right q1]) (by rw [hwd]; omega) (by rw [slice, hwd, q2]; omega)
  refine ⟨c, n, hJ c hld, fun v hv hc => ?_⟩
  obtain ⟨I, hI, hp, hbI⟩ := hA v hv.1
  obtain ⟨r, m, u, iu, e, j, y, he, hF, hr, hT⟩ := read_end hv hI hp hbI
  refine ⟨e, r, j, y, he, hF, ?_⟩
  -- the task came before the end
  have hk0 : kd0 ≠ 0 := by omega
  obtain ⟨u', iu', -, -, -, -, a1, a2, -⟩ := job_won TN (hJ v.1 (hc.trans hld)).1 hk0
  obtain rfl : u' = u := thr_ext (a1.2.2.2.1.trans hT.2.2.2.1.symm) (a1.2.2.2.2.1.trans hT.2.2.2.2.1.symm) (by have h1 := a1.2.2.1; have h2 := hT.2.2.1; have h3 := a1.2.2.2.1; have h4 := hT.2.2.2.1; rw [h3] at h1; rw [h4] at h2; omega)
  have : n < m := by
    rcases stand TN hT with ⟨h1, -⟩ | ⟨-, J', s', g', T', -, -, -, -, h5, tm, h6, h7⟩
    · have h3 := no_more hT.1 a1.1 hT.2.1 h1 a2
      have h4 := (W.way u').cnt_mono (K := 1270) h3.le
      have h5 := a1.2.2.2.2.2.1
      have h6 := hT.2.2.2.2.2.1
      rcases Nat.lt_or_eq_of_le (show n ≤ m by omega) with h | h
      · exact h
      · subst h
        have := (told_one a1 hT).2
        omega
    · obtain rfl : tm = .var 138404 := by simpa [taskV] using h6.symm
      simp only [Term.eval, h5.2.2.2.1] at h7
      rcases kd_cases s' with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at h7 <;> cases h7
  omega
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.over_all
