import Kernels.MegaMoeEightGpus.PlacesQ
import Kernels.MegaMoeEightGpus.FarewellEnds

/-!
# Every count and every slot of the call is cleared

A lane of a block's first four warps that comes to 1044 has gone through lines 972 to 1043: past the wait for the count (981) it has gone the rounds for its slots, and it has cleared the count. Before the rank signals its leave (1072) all blocks have been at 1049, and so all their lanes at 1044. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem clear_flat : flatOk 972 2 = true ∧ flatOk 975 10 = true ∧ flatOk 986 5 = true ∧ flatOk 992 11 = true ∧ flatOk 1003 6 = true ∧ flatOk 1010 1 = true ∧ flatOk 1012 5 = true ∧ flatOk 1017 20 = true ∧ domOk 786 [(787, 1045)] = true ∧ onceOk 972 [829] [(830, 973)] = true ∧ onceOk 1041 [975] [(976, 1042)] = true := by decide +kernel
theorem clear_forks : (line 974 = (some (722, true), .bra 1042) ∧ look (bankAt 974) 722 = some (.binary (.setp .gt 32 false) clearListT (.lit 383))) ∧ (line 985 = (some (734, true), .bra 1038) ∧ look (bankAt 985) 734 = some (.binary (.setp .ge 32 false) (.unary .mov (.var 2)) clearCntT)) ∧
    (line 991 = (some (739, true), .bra 1010) ∧ look (bankAt 991) 739 = some (.binary (.setp .eq 32 false) (.binary (.and 32) clearRemT (.lit 96)) (.lit 96))) ∧ (line 1009 = (some (752, true), .bra 1003) ∧ look (bankAt 1009) 752 = some (.binary (.setp .ne 32 false) (.binary (.add 32) (.var 112289) (.lit 1)) (.lit 0))) ∧
    (line 1011 = (some (753, true), .bra 1038) ∧ look (bankAt 1011) 753 = some (.binary (.setp .lt 32 false) clearRemT (.lit 96))) ∧ (line 1037 = (some (772, true), .bra 1017) ∧ look (bankAt 1037) 772 = some (.binary (.setp .lt 32 false) (.binary (.add 32) (.var 112800) (.lit 64)) clearCntT)) := by decide +kernel
theorem clear_heads : (∀ j < 6, 0 < j → headOf (1003 + j) = 1003) ∧ headOf 1009 = 1003 ∧ headOf 1011 = 1010 ∧ headOf 1016 = 1010 ∧ ∀ j < 21, 0 < j → headOf (1017 + j) = 1017 := by decide +kernel

namespace World
/-- A lane that has a count to clear comes to 975. -/
theorem at_975 {t : Thread k} {n : Nat} (hn : n < (W.runs t).length) (hp : W.Past t n) (hend : W.pc t n = 1044) (hw : wp t < 4) (hl : 4 ≤ 4 * t.1.val + wp t ∧ listOf t < 384) : ∃ i ≤ n, W.pc t i = 975 := by
  obtain ⟨w1, -, -, -, -, -, -, -, d, d2, -⟩ := clear_flat
  obtain ⟨j, j1, j2, -⟩ := (W.way t).since_dom d hn.le (by rw [show (W.st t n).pc = _ from hend]; decide) (by rw [show (W.st t n).pc = _ from hend]; decide)
  have j3 := (fork_at (by omega) j2 line786a).1 (by
    simp only [Term.eval, op_ne, op_mov, (tid_num (W := W) (t := t) (i := j) (by omega)).2]
    have := W.set.cta t
    rw [ite_eq_left (by omega)]; decide)
  obtain ⟨i, -, i1, i2⟩ := came_by ((W.way t).leaves d2 (show j + 1 < n from lt_of_le_of_ne j1 fun h => by rw [h, hend] at j3; cases j3) hn (by rw [show (W.st t (j + 1)).pc = _ from j3]; exact .head _) (by rw [show (W.st t n).pc = _ from hend]; decide))
  have i2 : W.pc t i = 972 := i2
  obtain ⟨a1, a2⟩ := walk_flat hn hend i1.le i2 w1 (by decide)
  have h := (fork_at (by omega) (a2 2 le_rfl) clear_forks.1).2 (by
    rw [show (Term.binary (.setp .gt 32 false) clearListT (.lit 383)).eval (W.ρ t (i + 2)) = AluOp.apply (.setp .gt 32 false) [clearListT.eval (W.ρ t (i + 2)), 383] from rfl, list_term (wp_num (by omega) (hp.mono a1) (by rw [a2 2 le_rfl]; decide)).1 (tid_num (W := W) (by omega)).2,
      list_num (by unfold listOf at hl; omega), op_gt, ite_eq_right (by unfold listOf at hl; omega)])
  exact ⟨_, (past_line hn hend a1 (a2 2 le_rfl) (by decide)).1, h⟩

/-- **It has cleared the count.** -/
theorem count_cleared {t : Thread k} {n : Nat} (hn : n < (W.runs t).length) (hp : W.Past t n) (hend : W.pc t n = 1044) (hw : wp t < 4) (hl : 4 ≤ 4 * t.1.val + wp t ∧ listOf t < 384) : ∃ i < n, W.pc t i = 1041 := by
  obtain ⟨i, i1, i2⟩ := at_975 hn hp hend hw hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ok⟩ := clear_flat
  have hlt : i < n := lt_of_le_of_ne i1 fun h => by rw [h, hend] at i2; cases i2
  obtain ⟨m, -, m2, m3⟩ := came_by ((W.way t).leaves ok hlt hn (by rw [show (W.st t i).pc = _ from i2]; exact .head _) (by rw [show (W.st t n).pc = _ from hend]; decide))
  exact ⟨m, m2, m3⟩

/-- **And each slot of its list whose number leaves its own by 32**, below the count. -/
theorem slot_cleared (L : W.X.Lone) (V : W.X.Posted (Run.counts C)) {t : Thread k} {n : Nat} (hn : n < (W.runs t).length) (hp : W.Past t n) (hend : W.pc t n = 1044) (hw : wp t < 4) (hl : 4 ≤ 4 * t.1.val + wp t ∧ listOf t < 384)
    {e : Fin 48} {q : Fin 8} {s : Nat} (hlist : listOf t = 8 * e + q) (hs : s < C.sent k.j q k.r e) (h32 : s % 32 = ln t) : ∃ i < n, ∃ v o, (W.pc t i, v, o) ∈ rowLs ∧ W.ρ t i v + o = 17280 * listOf t + s := by
  obtain ⟨-, w2, w3, w4, w5, w6, w7, w8, -⟩ := clear_flat
  obtain ⟨-, f985, f991, f1009, f1011, f1037⟩ := clear_forks
  obtain ⟨h1003, h1009, h1011, h1016, h1017⟩ := clear_heads
  have hc : C.sent k.j q k.r e ≤ 12288 := W.X.sent_le k.j q k.r e
  have hln := ln_lt t
  obtain ⟨c, hcd⟩ : ∃ c, C.sent k.j q k.r e = c := ⟨_, rfl⟩
  rw [hcd] at hs hc
  obtain ⟨A, hA⟩ : ∃ A, 17280 * listOf t = A := ⟨_, rfl⟩
  have hA' : A < 6635520 := by omega
  rw [hA]
  -- the numbers behind 985 are the same at each line
  have cnt_ : ∀ {j p}, j ≤ n → W.pc t j = p → 982 ≤ p → p < 1042 → cntN (W.ρ t j) = c := fun hj h1 h2 h3 => (list_known L V (by omega) (hp.mono hj) (by omega) hlist).trans hcd
  have two : ∀ {j}, j ≤ n → W.ρ t j 2 = ln t := fun hj => ln_num (by omega)
  obtain ⟨T, hT⟩ : ∃ T, (max c (ln t + 32) - ln t - 1) / 32 + 1 = T := ⟨_, rfl⟩
  have left_ : ∀ {j p}, j ≤ n → W.pc t j = p → 982 ≤ p → p < 1042 → leftN (W.ρ t j) = T ∧ remN (W.ρ t j) = max c (ln t + 32) - ln t - 1 := fun hj h1 h2 h3 => by
    unfold leftN remN; rw [cnt_ hj h1 h2 h3, two hj]; exact ⟨hT, rfl⟩
  have from_ : ∀ {j p}, j ≤ n → W.pc t j = p → 982 ≤ p → p < 1042 → HasWord (W.ρ t j) → fromN (W.ρ t j) = A := fun hj h1 h2 h3 hC => by
    have hL : listN (W.ρ t _) = listOf t := (list_eval hC).1.symm.trans (list_here (by omega) (hp.mono hj) (by omega)).2.2.2
    unfold fromN; rw [hL]; omega
  -- to line 991
  obtain ⟨i0, i1, i2⟩ := at_975 hn hp hend hw hl
  obtain ⟨a1, a2⟩ := walk_flat hn hend i1 i2 w2 (by decide)
  have g1 := (fork_at (by omega) (a2 10 le_rfl) f985).2 (by
    simp only [Term.eval, op_mov, op_ge, cnt_eval, cnt_ a1 (a2 10 le_rfl) (by decide) (by decide), two a1]; rw [ite_eq_right (by omega)])
  have n1 := (past_line hn hend a1 (a2 10 le_rfl) (by decide)).1
  obtain ⟨b1, b2⟩ := walk_flat hn hend n1 g1 w3 (by decide)
  have p991 : W.pc t (i0 + 10 + 1 + 5) = 991 := b2 5 le_rfl
  obtain ⟨i5, h5⟩ : ∃ i5, i0 + 10 + 1 + 5 = i5 := ⟨_, rfl⟩
  rw [h5] at b1 p991
  have hC := clears_from (W := W) (t := t) (i := i5) (by omega) (hp.mono b1) (by omega)
  have n2 := (past_line hn hend b1 p991 (by decide)).1
  have rem_ : clearRemT.eval (W.ρ t i5) = max c (ln t + 32) - ln t - 1 := (rem_eval hC).trans (left_ b1 p991 (by decide) (by decide)).2
  have c991 := fork_at (by omega) p991 f991
  simp only [Term.eval, op_eq, op_and, rem_, and96] at c991
  -- the first loop
  have L1 : (∀ r < T % 4, ∃ j ≤ n, W.pc t j = 1003 ∧ W.ρ t j 112288 = A + ln t + 32 * r) ∧ ∃ j ≤ n, W.pc t j = 1010 := by
    by_cases h4 : T % 4 = 0
    · exact ⟨fun r h => by omega, _, n2, c991.1 (by rw [ite_eq_left (by omega)]; decide)⟩
    have g2 := c991.2 (by rw [ite_eq_right (by omega)])
    obtain ⟨c1, c2⟩ := walk_flat hn hend n2 g2 w4 (by decide)
    have p1002 : W.pc t (i5 + 1 + 10) = 1002 := c2 10 (by decide)
    have p1003 : W.pc t (i5 + 1 + 10 + 1) = 1003 := c2 11 le_rfl
    have hC2 := clears_from (W := W) (t := t) (i := i5 + 1 + 10) (by omega) (hp.mono (by omega)) (by omega)
    have e0 : W.ρ t (i5 + 1 + 10 + 1) 112288 = (clearFromT (.unary .mov (.var 2))).eval (W.ρ t (i5 + 1 + 10)) := edge_far W (by omega) p1002 p1003 (edge_eq% 1002 1003) (v := 112288) (by find) (by decide)
    have t2 := two (j := i5 + 1 + 10) (by omega)
    rw [from_eval hC2 (l := .unary .mov (.var 2)) (show (W.ρ t (i5 + 1 + 10) 2 : Nat) < 17280 by omega), from_ (by omega) p1002 (by decide) (by decide) hC2] at e0
    have e0 : W.ρ t (i5 + 1 + 10 + 1) 112288 = A + W.ρ t (i5 + 1 + 10) 2 := e0
    have go : ∀ {j r}, j ≤ n → W.pc t j = 1003 → W.ρ t j 112288 = A + ln t + 32 * r → W.pc t (j + 6) = 1009 ∧ j + 6 + 1 ≤ n ∧ W.ρ t (j + 6) 112288 = A + ln t + 32 * r ∧ W.ρ t (j + 6) 112289 = 2 ^ 32 - T % 4 + r := fun {j r} hj h1 h2 => by
      obtain ⟨hC3, r', q1, q2, q3⟩ := head1003 (W := W) (t := t) (i := j) (by omega) (hp.mono hj) h1
      rw [(left_ hj h1 (by decide) (by decide)).1] at q1 q3
      rw [from_ hj h1 (by decide) (by decide) hC3, two hj] at q2
      obtain rfl : r' = r := by omega
      obtain ⟨m1, m2⟩ := walk_flat hn hend hj h1 w5 (by decide)
      have p9 : W.pc t (j + 6) = 1009 := m2 6 le_rfl
      have hs := (at_head W (q := 1003) (by omega) p9 (by decide) h1009 (by decide)).2
      rw [show j + 6 - (1009 - 1003) = j by omega] at hs
      exact ⟨p9, (past_line hn hend m1 p9 (by decide)).1, (hs 112288 (.inl (by decide))).trans h2, (hs 112289 (.inl (by decide))).trans q3⟩
    have loop : ∀ r < T % 4, ∃ j ≤ n, W.pc t j = 1003 ∧ W.ρ t j 112288 = A + ln t + 32 * r := fun r => by
      induction r with
      | zero => intro _; exact ⟨_, by omega, p1003, by rw [e0, t2]; omega⟩
      | succ r ih =>
        intro hr
        obtain ⟨j, l1, l2, l3⟩ := ih (by omega)
        obtain ⟨p9, n3, v1, v2⟩ := go l1 l2 l3
        have hb := (fork_at (by omega) p9 f1009).1 (by
          simp only [Term.eval, op_ne, op_add, v2]; rw [ite_eq_left (by omega)]; decide)
        have q1 := edge_far W (by omega) p9 hb (edge_eq% 1009 1003) (v := 112288) (by find) (by decide)
        simp only [Term.eval, op_add, v1] at q1
        exact ⟨_, n3, hb, by rw [q1]; omega⟩
    refine ⟨loop, ?_⟩
    obtain ⟨j, l1, l2, l3⟩ := loop (T % 4 - 1) (by omega)
    obtain ⟨p9, n3, -, v2⟩ := go l1 l2 l3
    exact ⟨_, n3, (fork_at (by omega) p9 f1009).2 (by simp only [Term.eval, op_ne, op_add, v2]; rw [ite_eq_right (by omega)])⟩
  obtain ⟨L1, j0, j1, j2⟩ := L1
  have lt_ : ∀ {j}, j ≤ n → W.pc t j ≠ 1044 → j < n := fun h1 h2 => lt_of_le_of_ne h1 fun h => h2 (h ▸ hend)
  by_cases hk : s / 32 < T % 4
  · obtain ⟨j, l1, l2, l3⟩ := L1 _ hk
    obtain ⟨m1, m2⟩ := walk_flat hn hend l1 l2 w5 (by decide)
    have p5 : W.pc t (j + 2) = 1005 := m2 2 (by decide)
    have hs := (at_head W (q := 1003) (by omega) p5 (by decide) (h1003 2 (by decide) (by decide)) (by decide)).2 112288 (.inl (by decide))
    refine ⟨j + 2, by omega, 112288, 0, by rw [p5]; decide, ?_⟩
    rw [hs, show j + 2 - (1005 - 1003) = j by omega, l3]; omega
  -- the second
  have h4T : 4 ≤ T := by omega
  obtain ⟨c1, c2⟩ := walk_flat hn hend j1 j2 w6 (by decide)
  have p11 : W.pc t (j0 + 1) = 1011 := c2 1 le_rfl
  obtain ⟨hC3, k1⟩ := head1010 (W := W) (t := t) (i := j0) (by omega) (hp.mono j1) j2
  have at10 : ∀ {j p}, j ≤ n → W.pc t j = p → headOf p = 1010 → 1010 < p → p < 1042 → HasWord (W.ρ t j) ∧ W.ρ t j 112544 = ln t + 32 * (T % 4) := fun {j p} hj h1 h2 h3 h4 => by
    obtain ⟨m, st⟩ := head_same W (t := t) (i := j) (q := 1010) (by omega) (by rw [h1]; unfold len; omega) (by rw [h1]; exact h2) (by omega) (by decide)
    obtain ⟨g1, g2⟩ := (head1010 (i := j - (W.pc t j - 1010)) (by omega) (hp.mono (by omega)) m).same st
    exact ⟨g1, by rw [g2, two hj, (left_ hj h1 (by omega) h4).1]⟩
  have h11 := at10 c1 p11 h1011 (by decide) (by decide)
  have n4 := (past_line hn hend c1 p11 (by decide)).1
  have g3 := (fork_at (by omega) p11 f1011).2 (by
    simp only [Term.eval, op_lt, (rem_eval h11.1).trans (left_ c1 p11 (by decide) (by decide)).2]; rw [ite_eq_right (by omega)])
  obtain ⟨d1, d2⟩ := walk_flat hn hend n4 g3 w7 (by decide)
  have p16 : W.pc t (j0 + 1 + 1 + 4) = 1016 := d2 4 (by decide)
  have p17 : W.pc t (j0 + 1 + 1 + 4 + 1) = 1017 := d2 5 le_rfl
  obtain ⟨hC4, k2⟩ := at10 (j := j0 + 1 + 1 + 4) (by omega) p16 h1016 (by decide) (by decide)
  have e1 : W.ρ t (j0 + 1 + 1 + 4 + 1) 112801 = (clearFromT (.var 112544)).eval (W.ρ t (j0 + 1 + 1 + 4)) := edge_far W (by omega) p16 p17 (edge_eq% 1016 1017) (v := 112801) (by find) (by decide)
  rw [from_eval hC4 (l := .var 112544) (show (W.ρ t (j0 + 1 + 1 + 4) 112544 : Nat) < 17280 by rw [k2]; omega), from_ (by omega) p16 (by decide) (by decide) hC4] at e1
  have e1 : W.ρ t (j0 + 1 + 1 + 4 + 1) 112801 = A + W.ρ t (j0 + 1 + 1 + 4) 112544 := e1
  have L2 : ∀ r < T / 4, ∃ j ≤ n, W.pc t j = 1017 ∧ W.ρ t j 112801 = A + ln t + 32 * (T % 4) + 128 * r := fun r => by
    induction r with
    | zero => intro _; exact ⟨_, d1, p17, by rw [e1, k2]; omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨j, l1, l2, l3⟩ := ih (by omega)
      obtain ⟨hC5, r', q1, q2, q3⟩ := head1017 (W := W) (t := t) (i := j) (by omega) (hp.mono l1) l2
      rw [(left_ l1 l2 (by decide) (by decide)).1] at q1 q2 q3
      rw [two l1] at q2
      rw [from_ l1 l2 (by decide) (by decide) hC5, two l1] at q3
      obtain rfl : r' = r := by omega
      obtain ⟨m1, m2⟩ := walk_flat hn hend l1 l2 w8 (by decide)
      have p37 : W.pc t (j + 20) = 1037 := m2 20 le_rfl
      have hs := (at_head W (q := 1017) (by omega) p37 (by decide) (h1017 20 (by decide) (by decide)) (by decide)).2
      rw [show j + 20 - (1037 - 1017) = j by omega] at hs
      have hb := (fork_at (by omega) p37 f1037).1 (by
        simp only [Term.eval, op_lt, op_add, cnt_eval, cnt_ m1 p37 (by decide) (by decide), hs 112800 (.inl (by decide)), q2]; rw [ite_eq_left (by omega)]; decide)
      have v1 := edge_far W (by omega) p37 hb (edge_eq% 1037 1017) (v := 112801) (by find) (by decide)
      simp only [Term.eval, op_add, hs 112801 (.inl (by decide)), l3] at v1
      exact ⟨_, (past_line hn hend m1 p37 (by decide)).1, hb, by rw [v1]; omega⟩
  obtain ⟨j, l1, l2, l3⟩ := L2 ((s / 32 - T % 4) / 4) (by omega)
  obtain ⟨m1, m2⟩ := walk_flat hn hend l1 l2 w8 (by decide)
  obtain ⟨b, hb⟩ : ∃ b, (s / 32 - T % 4) % 4 = b := ⟨_, rfl⟩
  have hb4 : b < 4 := by omega
  have pb : W.pc t (j + (2 + 4 * b)) = 1017 + (2 + 4 * b) := m2 _ (by omega)
  have hs := (at_head W (q := 1017) (by omega) pb (by unfold len; omega) (h1017 _ (by omega) (by omega)) (by omega)).2 112801 (.inl (by decide))
  refine ⟨j + (2 + 4 * b), by omega, 112801, 32 * b, ?_, ?_⟩
  · rw [pb]; interval_cases b <;> decide
  · rw [hs, show j + (2 + 4 * b) - (1017 + (2 + 4 * b) - 1017) = j by omega, l3]; omega

section
variable (U : W.X.Each Uses) (B : Begins W)
include U B
/-- **When the rank signals its leave, every lane of the blocks' first four warps has come to 1044.** -/
theorem met_1044 {d : Fin 8} {a : W.E} (h : W.X.ranks.leave k.j W.me d a) {v : Thread k} (hv : wp v < 4) : ∃ n < (W.runs v).length, W.Past v n ∧ W.pc v n = 1044 := by
  have w0 : ∀ {w}, w < 4 → w ∈ barW 0 := fun h => (by decide : ∀ w < 4, w ∈ barW 0) _ h
  obtain ⟨t, i, j, _, h1, h2, h3, h4⟩ := leave_is U B h
  obtain ⟨-, h8, _, hr⟩ := at1072 U B (in_run h1) (past_of h1) h2
  have h1 := sole_rec h1 hr
  have ca : W.H.tcgen05 a = false := by simp [Exec.tcgen05, h1]
  have ht : wp t < 4 ∧ 1055 ≤ W.pc t i ∧ W.pc t i < 1087 := ⟨by rw [(low_warp h8).1]; decide, by omega, by omega⟩
  obtain ⟨z, n, a1, a2, a3, -⟩ := first_poll_held h1 ht ca
  have hg : (0, 1049) ∈ gates := by decide
  obtain ⟨_, _, _, -, h7⟩ := gate_heard U hg B a1 a2 a3
  obtain ⟨u, iu, _, a', g1, g2, g3, g4, g5, -⟩ := h7 v.1.val (W.set.cta v)
  have hw := (gate_who hg g2 g3 g4).1
  have p1 := phase0 g2 (by rw [g4]; decide) (a := 3) (by rw [g4]; rfl)
  have c851 := past851 g2 (by rw [g4]; decide)
  obtain ⟨n', hn⟩ : ∃ n, cntL (barLs 0) (W.st u) iu = n + 1 := ⟨cntL (barLs 0) (W.st u) iu - 1, by omega⟩
  obtain ⟨_, _, _, _, _, q, _, _, hq⟩ := bar_back (b := 0) g5 (w0 (by omega)) hn
  obtain ⟨iz, _, _, k1, k2, k3, k4, -⟩ := bar_heard hq (j := 2 + cnt (W.st u) 851 iu) (by omega) g1.symm (w0 hv)
  refine ⟨iz, k1, k2, ?_⟩
  have b := before851 k1
  have k4 : cntL (barLs 0) (W.st v) iz = _ := k4
  rw [← g1, ← c851] at b
  have k3 : W.pc v iz ∈ [319, 440, 851, 1044, 1054, 1076, 1086] := k3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at k3
  have p := fun {a} => phase0 k1 (a := a)
  have late : ∀ {x : Int}, 1054 ≤ W.pc v iz → W.pc v iz < 1087 → tab firstPhaseT (W.pc v iz) = some x → 3 ≤ x → False := fun h h' hx hx3 => by
    have h5 := p (by unfold tlen; omega) hx
    have h6 := past851 k1 (by omega); rw [← g1, ← c851] at h6; omega
  rcases k3 with h | h | h | h | h | h | h
  · have := p (by rw [h]; decide) (a := 0) (by rw [h]; rfl); omega
  · have := p (by rw [h]; decide) (a := 1) (by rw [h]; rfl); omega
  · have := p (by rw [h]; decide) (a := 2) (by rw [h]; rfl)
    have h6 := (W.way v).pot first_851 k1.le (a := 0) (by rw [show (W.st v iz).pc = _ from h]; decide) (by rw [show (W.st v iz).pc = _ from h]; rfl)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h6
    have h9 := at851 (W := W) (t := v) (i := iz) k1 (by rw [h]; decide)
    rw [← g1] at h9; rw [ite_eq_left h9] at c851; omega
  · exact h
  · exact (late (x := 3) (by omega) (by omega) (by rw [h]; rfl) (by decide)).elim
  · exact (late (x := 4) (by omega) (by omega) (by rw [h]; rfl) (by decide)).elim
  · exact (late (x := 5) (by omega) (by omega) (by rw [h]; rfl) (by decide)).elim

/-- What a lane does at a line that clears is over when the rank signals its leave. -/
theorem before_leave {d : Fin 8} {a z : W.E} (h : W.X.ranks.leave k.j W.me d a) {u : Thread k} {i j : Nat} {b : Access Loc Empty .thread} (hz : W.H.ev z = .own u (u, i) j (.acc b)) (c : W.H.tcgen05 z = false) (hpc : 985 ≤ W.pc u i ∧ W.pc u i < 1042) : W.H.Ahead z a := by
  obtain ⟨t, i', j', _, h1, h2, h3, h4⟩ := leave_is U B h
  obtain ⟨-, h8, _, hr⟩ := at1072 U B (in_run h1) (past_of h1) h2
  have h1 := sole_rec h1 hr
  refine (first_ahead U B hz h1 ⟨(list_here (in_run hz) (past_of hz) (by omega)).1, .inl (by omega), ?_, fun h => ?_⟩ ⟨by rw [(low_warp h8).1]; decide, by omega, by omega⟩ c (by simp [Exec.tcgen05, h1])).1
  · exact (by decide : ∀ q ∈ List.range' 985 57, (tab firstPhaseT q).isSome) _ (List.mem_range'_1.2 (by omega))
  · exact (by decide : ∀ q ∈ barLs 0, ¬(985 ≤ q ∧ q < 1042)) _ h hpc

/-- **When the rank signals its leave every count is cleared, and that is over.** -/
theorem counts_cleared {e : Fin 48} {q d : Fin 8} {a : W.E} (h : W.X.ranks.leave k.j W.me d a) :
    (∃ z, (W.X.letters (Run.counts C)).clear (W.me, e, q) k.j z) ∧ ∀ z, (W.X.letters (Run.counts C)).clear (W.me, e, q) k.j z → W.H.Ahead z a := by
  have ho : At.count e q = 17152 + 64 * e + 8 * q := rfl
  have he := e.isLt; have hq := q.isLt
  constructor
  · obtain ⟨t, h1, h2, h3⟩ := W.thread ((8 * e + q + 4) / 4) ((8 * e + q + 4) % 4) 0 (by omega) (by omega) (by decide)
    have hl : listOf t = 8 * e + q := by unfold listOf; omega
    obtain ⟨n, g1, g2, g3⟩ := met_1044 U B h (v := t) (by omega)
    obtain ⟨i, i1, i2⟩ := count_cleared g1 g2 g3 (by omega) ⟨by omega, by omega⟩
    obtain ⟨z, hz⟩ := there1 (by omega) (g2.mono i1) (at1041 (by omega) (g2.mono i1.le) i2)
    refine ⟨z, act_of hz (by simp [Exec.tcgen05, hz]), _, _, _, _, hz, (fp_word W.set.gpu hz).trans ?_⟩
    rw [hl, show 17152 + 8 * (8 * e.val + q) = At.count e q by omega]; rfl
  · intro z hz
    obtain ⟨t, i, j, b, h1, h2, -, h4⟩ := count_clear_is hz
    exact before_leave U B h h1 h4 (by omega)

/-- **And every slot that the call has used.** -/
theorem slots_cleared (L : W.X.Lone) (V : W.X.Posted (Run.counts C)) {e : Fin 48} {q d : Fin 8} {s : Fin 17280} (hs : s.val < C.sent k.j q k.r e) {a : W.E} (h : W.X.ranks.leave k.j W.me d a) :
    (∃ z, (W.X.letters (Run.slots C)).clear (W.me, e, q, s) k.j z) ∧ ∀ z, (W.X.letters (Run.slots C)).clear (W.me, e, q, s) k.j z → W.H.Ahead z a := by
  have ho : At.slot e q s = 21140224 + 4 * (138240 * e + 17280 * q + s) := rfl
  have he := e.isLt; have hq := q.isLt
  constructor
  · obtain ⟨t, h1, h2, h3⟩ := W.thread ((8 * e + q + 4) / 4) ((8 * e + q + 4) % 4) (s.val % 32) (by omega) (by omega) (by omega)
    have hl : listOf t = 8 * e + q := by unfold listOf; omega
    obtain ⟨n, g1, g2, g3⟩ := met_1044 U B h (v := t) (by omega)
    obtain ⟨i, i1, v, o, i2, i3⟩ := slot_cleared L V g1 g2 g3 (by omega) ⟨by omega, by omega⟩ hl hs h3.symm
    obtain ⟨s', a1, -, -, -, hr⟩ := at_row (by omega) (g2.mono i1.le) i2
    obtain rfl : s' = s := by omega
    obtain ⟨z, hz⟩ := there1 (by omega) (g2.mono i1) hr
    refine ⟨z, act_of hz (by simp [Exec.tcgen05, hz]), _, _, _, _, hz, (fp_word W.set.gpu hz).trans ?_⟩
    rw [hl, show 21140224 + 4 * (17280 * (8 * e.val + q) + s) = At.slot e q s by omega]; rfl
  · intro z hz
    obtain ⟨t, i, j, b, h1, h2, -, -, -, h4⟩ := slot_clear_is L V hz
    exact before_leave U B h h1 h4 ((by decide : ∀ p ∈ rowLs.map (·.1), 985 ≤ p ∧ p < 1042) _ h2)
end
end World
end Lachesis.MegaMoeEightGpus
