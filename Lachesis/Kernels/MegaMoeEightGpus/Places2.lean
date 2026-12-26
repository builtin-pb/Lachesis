import Kernels.MegaMoeEightGpus.Pull2
import Kernels.MegaMoeEightGpus.Site

/-! # The place that a warp fills in a turn

In turn `n`, warp `w` of block `c` has the pull number `4 c + w + 592 n`; the numbers go through all experts' rows, one after another. Row `x` of expert `e` goes to the place `Arith.spot N e x` of the ring (625–630). So a place is one warp's in one turn. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

local notation "N" => rowsFor k C

/-- The lines of a turn at which a lane's place stands. -/
def Turning (p : Nat) : Prop := 633 ≤ p ∧ p < 778

theorem head_turns : (∀ p ∈ List.range' 591 187, headOf p ∈ turnHeads) ∧ (∀ p ∈ List.range' 6487 5, headOf p ∈ turnHeads) := by decide +kernel
theorem turn_doms : domOk 625 [(626, 778)] = true ∧ domOk 544 [(545, 782), (6487, 6492)] = true := by decide +kernel
theorem turn_count : ∀ q < tlen, potOk (tab [(0, 544, 0), (544, 545, 0), (545, 778, 1), (778, 782, 0), (6487, 6492, 1)]) [(544, 1), (777, -1)] q = true := tab_ok (by decide +kernel)
theorem turn_first : ∀ q < tlen, potOk (tab [(0, 544, 0)]) [(544, 1)] q = true := tab_ok (by decide +kernel)
theorem turn_tab {p : Nat} (h1 : 545 ≤ p) (h2 : p < 778) : tab [(0, 544, 0), (544, 545, 0), (545, 778, 1), (778, 782, 0), (6487, 6492, 1)] p = some 1 := by
  have h := (by decide +kernel : ∀ p ∈ List.range' 545 233, tab [(0, 544, 0), (544, 545, 0), (545, 778, 1), (778, 782, 0), (6487, 6492, 1)] p = some 1)
  exact h p (by simp; omega)
theorem line625a : line 625 = (none, .alu (.div 32 false) 474 [.reg 440, .reg 403]) := by decide +kernel
theorem line625b : rd (bankAt 625) (.reg 440) = some (.binary (.sub 32) (.var 105889) (.var 106402)) := by decide +kernel
theorem line625c : rd (bankAt 625) (.reg 403) = some (.var 106912) := by decide +kernel
theorem pull_roles : ((List.range 238).all fun j => Nat.beq (roleAt (544 + j) / 2 ^ 8) 0) = true := by decide +kernel

theorem cum_one {M : Nat → Nat} {e e' x x' : Nat} (h : x < M e) (h' : x' < M e') (he : cum M e + x = cum M e' + x') : e = e' ∧ x = x' := Arith.piece_one h h' he

/-- A pull number is one warp's in one turn. -/
theorem num_one {c w n c' w' n' : Nat} (hw : w < 4) (hw' : w' < 4) (hc : c < 148) (hc' : c' < 148) (h : 4 * c + w + 592 * n = 4 * c' + w' + 592 * n') : c = c' ∧ w = w' ∧ n = n' := by omega
theorem place_val {o x r : Nat} (h1 : 16 ≤ r) (h2 : r ≤ 192) (h3 : o + x / r ≤ 559) (hx : x < 2 ^ 31) :
    min (((x / r + o) % 2 ^ 32 * 192 + AluOp.apply (.sub 32) [x, x / r * r % 2 ^ 32]) % 2 ^ 32 % 2 ^ 32) (840959 % 2 ^ 32) = 192 * (o + x / r) + x % r := by
  have h4 := Nat.div_add_mod' x r
  have h5 := Nat.mod_lt x (show 0 < r by omega)
  have h6 : x / r * r % 2 ^ 32 = x / r * r := Nat.mod_eq_of_lt (by omega)
  rw [h6, op_sub _ _ _ (Nat.div_mul_le_self x r), show x - x / r * r = x % r by omega]
  generalize x / r = q at *
  generalize x % r = m at *
  omega

namespace World
/-- **Behind line 591 a warp has the numbers of the expert among whose rows its pull number is.** -/
theorem seated (S : Sums W) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 591 ≤ W.pc t i ∧ W.pc t i < 778 ∨ 6487 ≤ W.pc t i ∧ W.pc t i < 6492) : Seated k C (CountsRead W) (ln t) (W.ρ t i) := by
  obtain ⟨p, hpc⟩ : ∃ p, W.pc t i = p := ⟨_, rfl⟩
  rw [hpc] at h
  have hh : headOf p ∈ turnHeads := by
    rcases h with h | h
    · exact head_turns.1 p (by simp; omega)
    · exact head_turns.2 p (by simp; omega)
  have hl : p < len := by unfold len; omega
  rcases Nat.lt_or_eq_of_le (headOf_le p) with h1 | h1
  · obtain ⟨g1, g2⟩ := at_head W hi hpc hl rfl h1
    have K := scan_ok S (i := i - (p - headOf p)) (by omega) (by rw [g1]; unfold tlen; omega) (by rw [g1]; exact headOf_cut p) (hp.mono (by omega))
    exact (K.seat (by rw [g1]; exact hh)).cong fun v hv => g2 v (.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega))
  · have K := scan_ok S hi (by rw [hpc]; unfold tlen; omega) (by rw [hpc, ← h1]; exact headOf_cut p) hp
    exact K.seat (by rw [hpc, ← h1]; exact hh)

theorem pulls_only {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 544 ≤ W.pc t i ∧ W.pc t i < 782) : wp t < 4 := by
  have h1 := role hi hp (by omega)
  have h2 := List.all_eq_true.1 pull_roles (W.pc t i - 544) (List.mem_range.2 (by omega))
  rw [show 544 + (W.pc t i - 544) = W.pc t i by omega, Nat.beq_eq] at h2
  have h3 : roleAt (W.pc t i) < 2 ^ 8 := by omega
  by_contra hc
  have h4 : 2 ^ 8 ≤ 2 ^ (2 * wp t + rk t) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (h3.trans_le h4)] at h1; cases h1

theorem cnt_still {st : Nat → State} {K i j : Nat} (h : i ≤ j) (hn : ∀ m, i ≤ m → m < j → (st m).pc ≠ K) : cnt st K j = cnt st K i := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih => simp only [cnt, hn j hj (by omega), ite_false, Nat.add_zero]; exact ih fun m h1 h2 => hn m h1 (by omega)
/-- From the head of the turn to a line of it. -/
theorem turn_since {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (h : 545 ≤ W.pc t i ∧ W.pc t i < 782 ∨ 6487 ≤ W.pc t i ∧ W.pc t i < 6492) :
    ∃ j < i, W.pc t j = 544 ∧ W.ρ t i 105889 = W.ρ t j 105889 ∧ cnt (W.st t) 544 i = cnt (W.st t) 544 j + 1 := by
  have T := W.way t
  obtain ⟨j, hj, hK, hs⟩ := T.since_dom turn_doms.2 hi (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) (by change W.pc t i < 6503; omega)
  refine ⟨j, hj, hK, held_own W 544 rfl (by decide) hj.le hi hs (by decide), ?_⟩
  rw [cnt_still (i := j + 1) hj fun m h1 h2 h3 => by have := hs m (by omega) h2.le; rw [h3] at this; exact absurd this (by decide)]
  simp only [cnt, show (W.st t j).pc = 544 from hK, ite_true]

/-- **The pull number**: the block's and the warp's, and 592 more each turn. -/
theorem num_at (S : Sums W) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 544) : W.ρ t i 105889 = 4 * t.1.val + wp t + 592 * cnt (W.st t) 544 i := by
  have T := W.way t
  refine head_inv W (R := fun i => W.Past t i → W.ρ t i 105889 = 4 * t.1.val + wp t + 592 * cnt (W.st t) 544 i) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr ih hp => ?_) hi hpc hp
  have hpj := hp.mono (Nat.le_succ j)
  rw [scan_preds.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hc : cnt (W.st t) 544 (j + 1) = cnt (W.st t) 544 j := by
    simp only [cnt]; rw [ite_eq_right (show ¬(W.st t j).pc = 544 by rcases hpr with h | h <;> rw [show (W.st t j).pc = _ from h] <;> decide)]; rfl
  rw [hc]
  rcases hpr with h | h
  · have e1 := edge_far W hj h hq (edge_eq% 543 544) (v := 105889) (by find) (by decide)
    obtain ⟨w1, w2⟩ := who_num hj.le hpj (by rw [h]; decide)
    simp only [Term.eval, op_mov, op_add, w1, w2, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide)] at e1
    rw [first_num (W.wp_lt t) (W.set.cta t)] at e1
    have h0 := T.pot turn_first hj.le (a := 0) (by rw [show (W.st t j).pc = 543 from h]; decide) (by rw [show (W.st t j).pc = 543 from h]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h0
    rw [e1]; omega
  · obtain ⟨m, hm, g1, g2, g3⟩ := turn_since hj.le (by rw [h]; decide)
    have e1 := edge_far W hj h hq (edge_eq% 781 544) (v := 105889) (by find) (by decide)
    simp only [Term.eval, op_add] at e1
    have g4 := ih m hm.le g1 (hpj.mono hm.le)
    have g5 := (scan_ok S (t := t) (i := m) (by omega) (by rw [g1]; decide) (by rw [g1]; decide +kernel) (hpj.mono hm.le)).come (by rw [g1]; simp)
    have := g5.num
    rw [e1, g2, g3, g4]; omega
/-- In a turn its count is of the turns that are over. -/
theorem num_is (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 545 ≤ W.pc t i ∧ W.pc t i < 778) : W.ρ t i 105889 = 4 * t.1.val + wp t + 592 * cnt (W.st t) 777 i := by
  have T := W.way t
  obtain ⟨m, hm, g1, g2, g3⟩ := turn_since hi.le (.inl (by omega))
  have h1 := T.pot turn_count hi.le (a := 1) (by change W.pc t i < 6503; omega) (turn_tab h.1 h.2)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
  rw [g2, num_at S (by omega) (hp.mono hm.le) g1]; omega

/-- **Where a warp's place is**: `x` is the row among its expert's. -/
theorem turn_place (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 626 ≤ W.pc t i ∧ W.pc t i < 778) :
    ∃ x < N (W.ρ t i 106400), W.ρ t i 106400 < 48 ∧ W.ρ t i 105889 = cum N (W.ρ t i 106400) + x ∧ W.ρ t i 5100 = x / Arith.per (N (W.ρ t i 106400)) ∧ W.place t i = Arith.spot N (W.ρ t i 106400) x := by
  have T := W.way t
  obtain ⟨⟨⟨a1, a2, a3, a4⟩, a5, a6⟩, a7, -⟩ := seated S hi.le hp (.inl (by omega))
  obtain ⟨x, hx⟩ : ∃ x, W.ρ t i 105889 = cum N (W.ρ t i 106400) + x := ⟨W.ρ t i 105889 - W.ρ t i 106402, by omega⟩
  have hc := cum_succ N (W.ρ t i 106400)
  have hxN : x < N (W.ρ t i 106400) := by omega
  -- the quotient
  obtain ⟨m, hm, hpm, hs⟩ := T.since_dom turn_doms.1 hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) (by change W.pc t i < 6503; omega)
  have hpm : W.pc t m = 625 := hpm
  have hml : m < (W.runs t).length := by omega
  have q1 : W.ρ t i 5100 = W.ρ t (m + 1) 5100 := T.hold_ans (K := 625) (k := 0) (i := m + 1) (by decide) (by decide) hm hi.le fun q h3 h4 h5 => by
    have := hs q (by omega) h4.le; rw [h5] at this; exact absurd this (by decide)
  have kk : ∀ v ∈ [(105889, 544), (106400, 570), (106402, 570), (106912, 591)], W.ρ t i v.1 = W.ρ t m v.1 := fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact held_own W _ rfl (by decide) hm.le hi.le hs (by decide)
  obtain ⟨n', vs, g1, g2, g3⟩ := alu_gives hml (hp.mono hm.le) (by rw [hpm]; exact line625a)
  have Nx := W.nx (List.getElem?_eq_getElem hml)
  have v1 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 440) (by rw [show (W.st t m).pc = 625 from hpm]; exact line625b)
  have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 403) (by rw [show (W.st t m).pc = 625 from hpm]; exact line625c)
  simp only [List.mapM_cons, List.mapM_nil, v1, v2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at g2
  subst g2
  have k1 := kk (105889, 544) (by simp); have k3 := kk (106402, 570) (by simp); have k4 := kk (106912, 591) (by simp)
  simp only at k1 k3 k4
  have hN := W.rows_le a1
  have hper := Arith.per_is (N (W.ρ t i 106400))
  have e1 : AluOp.apply (.sub 32) [W.ρ t i 105889, W.ρ t i 106402] = x := by rw [op_sub _ _ _ a5, hx, a3, Nat.add_sub_cancel_left]; exact Nat.mod_eq_of_lt (by omega)
  simp only [Term.eval, ← k1, ← k3, ← k4, e1, a7] at g3
  have g6 := div_is g3 (by omega)
  have g7 := T.gave (i := m) hml (k := 0) (r := 474) (by rw [show (W.st t m).pc = 625 from hpm, line625a]; rfl) (by decide)
  rw [show (W.st t m).pc = 625 from hpm, g1] at g7
  have q2 : W.ρ t i 5100 = x / Arith.per (N (W.ρ t i 106400)) := by
    rw [q1, show (5100 : Nat) = ans 625 0 from rfl, g7, Option.getD_some, g6, Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show Arith.per _ < 2 ^ 32 by omega)]
  refine ⟨x, hxN, a1, hx, q2, ?_⟩
  obtain ⟨r1, r2⟩ := Arith.row_in hxN
  have r3 : Arith.off N (W.ρ t i 106400 + 1) = _ := Arith.off_succ _
  have r4 := W.off_low (show W.ρ t i 106400 + 1 ≤ 48 from a1)
  show placeT.eval (W.ρ t i) = _
  simp only [placeT, Term.eval, q2, e1, a4, a7, op_min, op_mad, op_add, op_mul]
  exact place_val hper.1 hper.2.1 (by omega) (by omega)

theorem place_row (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : Turning (W.pc t i)) : ∃ e < 48, ∃ x < rowsFor k C e, W.place t i = Arith.spot (rowsFor k C) e x := by
  obtain ⟨x, h1, h2, -, -, h3⟩ := turn_place S hi hp ⟨by have := h.1; omega, h.2⟩
  exact ⟨_, h2, x, h1, h3⟩
theorem place_lt (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : Turning (W.pc t i)) : W.place t i < 107328 := by
  obtain ⟨e, h1, x, h2, h3⟩ := place_row S hi hp h
  rw [h3]; exact Arith.spot_small (rows_small W.set) h1 h2
/-- **A place is one warp's in one turn.** -/
theorem place_once (S : Sums W) {t u : Thread k} {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hq : W.Past u j) (h1 : Turning (W.pc t i)) (h2 : Turning (W.pc u j)) (h : W.place t i = W.place u j) : Mate t u ∧ cnt (W.st t) 777 i = cnt (W.st u) 777 j := by
  unfold Turning at h1 h2
  obtain ⟨x, a1, a2, a3, -, a4⟩ := turn_place S hi hp (by omega)
  obtain ⟨y, b1, b2, b3, -, b4⟩ := turn_place S hj hq (by omega)
  obtain ⟨c1, c2⟩ := Arith.spot_inj a1 b1 (by rw [← a4, h, b4])
  rw [num_is S hi hp (by omega)] at a3
  rw [num_is S hj hq (by omega), ← c1, ← c2, ← a3] at b3
  obtain ⟨d1, d2, d3⟩ := num_one (pulls_only hi hp (by omega)) (pulls_only hj hq (by omega)) (W.set.cta t) (W.set.cta u) b3.symm
  exact ⟨⟨Fin.ext d1, d2⟩, d3⟩
/-- The lanes of a warp have one place in a turn. -/
theorem place_same (S : Sums W) {t u : Thread k} {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hq : W.Past u j) (h1 : Turning (W.pc t i)) (h2 : Turning (W.pc u j)) (hm : Mate t u) (hn : cnt (W.st t) 777 i = cnt (W.st u) 777 j) : W.place t i = W.place u j := by
  unfold Turning at h1 h2
  obtain ⟨x, a1, a2, a3, -, a4⟩ := turn_place S hi hp (by omega)
  obtain ⟨y, b1, b2, b3, -, b4⟩ := turn_place S hj hq (by omega)
  rw [num_is S hi hp (by omega), hm.1, hm.2, hn, ← num_is S hj hq (by omega), b3] at a3
  obtain ⟨c1, c2⟩ := cum_one b1 a1 a3
  rw [a4, b4, c1, c2]
end World
end Lachesis.MegaMoeEightGpus
