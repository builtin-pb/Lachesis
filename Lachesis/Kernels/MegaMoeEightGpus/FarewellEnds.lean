import Kernels.MegaMoeEightGpus.FarewellAll
import Kernels.MegaMoeEightGpus.CountR

/-! # What one kernel shows of itself for the ranks' words: the clears, the reads of the results, and its end -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem ep_19' : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 5788, 0), (5788, 6483, 1), (6492, 6502, 0)]) [(5787, 1)] q = true := tab_ok (by decide +kernel)
/-- Barrier 9 on the way of the scheduler's second warp, which has not come to it before 3247. -/
theorem sch_9 : ∀ r ∈ [14], ∀ q < tlen, potR (tab [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1106, 0), (1107, 1211, 0), (2626, 3248, 0)]) [(1286, 1), (2392, 1), (3247, 1), (5774, 1), (6485, 1)] r q = true := tabR_ok (by decide +kernel)
theorem end_roles : (∀ w < 8, ∀ r < 2, (roleAt 5857).testBit (2 * w + r) = false) ∧ (∀ p ∈ [491, 512], ∀ w < 16, 4 ≤ w → ∀ r < 2, (roleAt p).testBit (2 * w + r) = false) ∧ (∀ p ∈ [2721, 2743], ∀ w < 16, ∀ r < 2, 2 * w + r ≠ 14 → (roleAt p).testBit (2 * w + r) = false) ∧
    (∀ r < 2, (roleAt 1088).testBit (2 * 0 + r) = false) ∧ (∀ r < 2, (roleAt 6502).testBit (2 * 0 + r) = false) := by decide +kernel
/-- The lines of block 0's first thread that do not pass 1082. -/
def noEnd : List (Nat × Nat) := [(0, 1083), (6487, 6492)]
theorem noEnd_ok : (noEnd.all fun (a, b) => (List.range (b - a)).all fun j => Nat.beq (a + j) 285 || Nat.beq (a + j) 1055 || Nat.beq (a + j) 1077 || Nat.beq (a + j) 1082 || (Warp.succs (a + j) (line (a + j)).1 (line (a + j)).2).all (within noEnd)) = true ∧
    Warp.succs 285 (line 285).1 (line 285).2 = [1088, 286] ∧ Warp.succs 1055 (line 1055).1 (line 1055).2 = [6486, 1056] ∧ Warp.succs 1077 (line 1077).1 (line 1077).2 = [1084, 1078] ∧
    ((List.range len).all fun p => match (line p).2 with | .exit => Nat.beq p 6486 || Nat.beq p 6502 | _ => true) = true := by decide +kernel
theorem clear_way : (∀ p ∈ [852, 854, 856, 857], Warp.succs p (line p).1 (line p).2 = [p + 1]) ∧ Warp.succs 851 (line 851).1 (line 851).2 = [852] ∧
    line 853 = (some (644, true), .bra 860) ∧ look (bankAt 853) 644 = some (.binary (.setp .eq 32 false) (.var 284) (.lit 1)) ∧ line 855 = (some (645, true), .bra 875) ∧ look (bankAt 855) 645 = some (.binary (.setp .ne 32 false) (.var 284) (.lit 0)) := by
  constructor <;> decide +kernel

namespace World
section
variable (U : W.X.Each Uses) (B : Begins W)
include U B

/-- **Before a load at 5857 the first block has taken what it owes the rank**, by the meeting of all blocks at 5784. -/
theorem surely (Kn : Experts W) {s : Fin 8} {r : W.E} (h : W.X.ranks.fetch k.j W.me s r) : ∃ a, W.X.ranks.owes k.j W.me s a ∧ W.H.Ahead a r := by
  have hs := s.isLt
  have ho : At.back s = 128 + 8 * s := rfl
  obtain ⟨t, i, j, b, h4, h5, ⟨P, hP, -, h6⟩ | ⟨m, hm, h6⟩ | ⟨h6, -⟩⟩ := looks_is (q := k.r) (o := At.back s) Kn h.1 h.2.looks
  · unfold At.sum at h6; omega
  · omega
  have hi := in_run h4
  have hw : 8 ≤ wp t := by
    by_contra hw
    have := role hi (past_of h4) (by rw [h6]; decide)
    rw [h6, end_roles.1 _ (by omega) _ (rk_lt t)] at this; cases this
  have ha : Aft W t i := .inr ⟨hw, by
    have := (W.way t).pot ep_19' hi.le (a := 1) (by rw [show (W.st t i).pc = _ from h6]; decide) (by rw [show (W.st t i).pc = _ from h6]; rfl)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega⟩
  obtain ⟨z, m, a1, a2, a3, -⟩ := aft_poll h4 ha h5
  have hg : (4, 5783) ∈ gates := by decide
  obtain ⟨_, _, _, -, h7⟩ := gate_heard U hg B a1 a2 a3
  obtain ⟨u, iu, n, a, g1, g2, g3, g4, g5, -⟩ := h7 0 (by decide)
  have hb := (ep_bars g2 (by rw [g4]; decide)).1
  rw [g4] at hb
  obtain ⟨o, h8⟩ := owes_there g5 g1 (by rw [(gate_who hg g2 g3 g4).1]; decide) (n := 0) hb s
  refine ⟨o, h8, ?_⟩
  obtain ⟨v, iv, jv, _, f1, f2, f3, f4 | f4⟩ := back_is W.set.gpu s.isLt h8.1 h8.2.1
  swap
  · exact absurd f4.2.1 (by decide)
  obtain ⟨-, -, -, _, hr⟩ := at3273 (in_run f1) (past_of f1) f4.1
  have f5 := sole_rec f1 hr
  refine (grid_ahead U B f5 h4 ?_ ha (by simp [Exec.tcgen05, f5]) h5).1
  unfold Fore
  rw [ite_eq_right (by omega), ite_eq_right (by omega), f4.1]
  refine ⟨?_, by decide⟩
  have := (W.way v).pot ep_6 (in_run f1).le (a := 0) (by rw [show (W.st v iv).pc = _ from f4.1]; decide) (by rw [show (W.st v iv).pc = _ from f4.1]; rfl)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega

/-- **Before an expert's sum is cleared, the block that clears has waited at it, and all waits at it are over.** -/
theorem lone_polled (Kn : Experts W) {e : Fin 48} {z : W.E} (h : W.X.ranks.clear k.j W.me e z) : (∃ p, W.X.ranks.poll k.j W.me e p ∧ W.H.Prior p z) ∧ ∀ p, W.X.ranks.poll k.j W.me e p ∨ W.X.ranks.look k.j W.me (.total W.me e) p → W.H.ComesTo p z := by
  obtain ⟨t, i, j, _, h1, h2, h3, h4⟩ := clear_is h
  obtain ⟨-, -, hr⟩ := at858 (in_run h1) (past_of h1) h2
  have h1 := sole_rec h1 hr
  have cz : W.H.tcgen05 z = false := by simp [Exec.tcgen05, h1]
  have h6 : cntL (barLs 1) (W.st t) i = 2 := (phase1 (in_run h1) (by rw [h2]; decide)).trans (by rw [h2]; rfl)
  refine ⟨(polled_first h1 (by rw [h4]; decide) (n := 1) h6 cz e).imp fun p h => ⟨h.1, h.2.2⟩, fun p hp => ?_⟩
  obtain ⟨g1, g2, P, hP, u, iu, ju, b, g3, g4, g5⟩ := poll_is Kn hp
  have hi := in_run g3
  have hro := role hi (past_of g3) (by rw [g4]; exact (by decide : ∀ P ∈ pollsT, 24 ≤ P.p ∧ P.p < 6503) P hP)
  have w16 := W.wp_lt u
  have hf : Fore W u iu := by
    unfold Fore
    by_cases hlow : P.p < 600
    · have hm : P.p ∈ [491, 512] := (by decide : ∀ P ∈ pollsT, P.p < 600 → P.p ∈ [491, 512]) P hP hlow
      have hw : wp u < 4 := by
        by_contra hw
        rw [g4, end_roles.2.1 _ hm _ w16 (by omega) _ (rk_lt u)] at hro; cases hro
      rw [ite_eq_left hw, g4]
      have := phase1 hi (by rw [g4]; exact (by decide : ∀ p ∈ [491, 512], 286 ≤ p ∧ p < 1088) _ hm)
      rw [g4, ite_eq_left ((by decide : ∀ p ∈ [491, 512], p < 531) _ hm)] at this
      exact ⟨this, (by decide : ∀ p ∈ [491, 512], p ∉ barLs 1) _ hm⟩
    · have hm : P.p ∈ [2721, 2743] := (by decide : ∀ P ∈ pollsT, ¬P.p < 600 → P.p ∈ [2721, 2743]) P hP hlow
      have hw : 2 * wp u + rk u = 14 := by
        by_contra hw
        rw [g4, end_roles.2.2.1 _ hm _ w16 _ (rk_lt u) hw] at hro; cases hro
      have := rk_lt u
      rw [ite_eq_right (by omega), ite_eq_left (by omega), g4]
      refine ⟨?_, (by decide : ∀ p ∈ [2721, 2743], p ∉ barLs 9) _ hm⟩
      have := potR_at (sch_9 (2 * wp u + rk u) (by rw [hw]; exact .head _)) hi.le (past_of g3) (a := 0) (by rw [g4]; exact (by decide : ∀ p ∈ [2721, 2743], p < tlen) _ hm)
        (by rw [g4]; exact (by decide +kernel : ∀ p ∈ [2721, 2743], tab [(0, 27, 0), (117, 122, 0), (138, 143, 0), (277, 286, 0), (1088, 1090, 0), (1102, 1106, 0), (1107, 1211, 0), (2626, 3248, 0)] p = some 0) _ hm)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
      rw [cntL9]; omega
  refine (grid_ahead U B g3 h1 hf (.inl ⟨by omega, h6⟩) g5 cz).1.comes (Run.same_address W.set.gpu (n := 8) (by decide) g1 h.1 g2 (fp_word W.set.gpu h1 |>.trans ?_))
  congr 1; rw [h3]; rfl

/-- **When the first block signals its leave all sums are cleared, and the clears are over**, by the meeting of all blocks at 1050. -/
theorem cleared {d : Fin 8} {a : W.E} (h : W.X.ranks.leave k.j W.me d a) (e : Fin 48) : (∃ z, W.X.ranks.clear k.j W.me e z) ∧ ∀ z, W.X.ranks.clear k.j W.me e z → W.H.Ahead z a := by
  obtain ⟨t, i, j, _, h1, h2, h3, h4⟩ := leave_is U B h
  obtain ⟨-, h8, _, hr⟩ := at1072 U B (in_run h1) (past_of h1) h2
  have h1 := sole_rec h1 hr
  have ca : W.H.tcgen05 a = false := by simp [Exec.tcgen05, h1]
  have ht : wp t < 4 ∧ 1055 ≤ W.pc t i ∧ W.pc t i < 1087 := ⟨by rw [(low_warp h8).1]; decide, by omega, by omega⟩
  constructor
  · obtain ⟨z, n, a1, a2, a3, -⟩ := first_poll_held h1 ht ca
    have hg : (0, 1049) ∈ gates := by decide
    have he := e.isLt
    obtain ⟨_, _, _, -, h7⟩ := gate_heard U hg B a1 a2 a3
    obtain ⟨u, iu, _, _, g1, g2, g3, g4, -⟩ := h7 (e.val + 1) (by omega)
    obtain ⟨hw, -⟩ := gate_who hg g2 g3 g4
    have c := past851 g2 (by rw [g4]; decide)
    rw [ite_eq_left (by omega)] at c
    obtain ⟨m, b1, b2, -⟩ := (W.way u).last_visit (K := 851) (i := iu) (n := 0) c
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := clear_way
    have step : ∀ {m q : Nat} {l : List Nat}, m < iu → W.pc u m = q → Warp.succs q (line q).1 (line q).2 = l → W.pc u (m + 1) ∈ l := fun {m q l} hm h1 h2 => by
      rcases (W.way u).goes (i := m) (by omega) with h | ⟨h, -⟩
      · exact ((W.way u).goes_len (i := m + 1) (by omega) h).elim
      · rwa [show (W.st u m).pc = q from h1, h2] at h
    have b3 : W.pc u (m + 1) = 852 := List.mem_singleton.1 (step b1 b2 w2)
    obtain ⟨n, c1, c2, c3⟩ := (W.way u).must_pass (S := [(852, 859)]) (K := 858) (a := m + 1) (i := iu) b1 (by change within _ (W.pc u (m + 1)) = true; rw [b3]; decide) (fun n n1 n2 n3 n4 => by
      change within _ (W.pc u n) = true at n3
      change W.pc u n ≠ 858 at n4
      change within _ (W.pc u (n + 1)) = true
      have hn : n < (W.runs u).length := by omega
      have key : ∀ q < 859, 852 ≤ q → q = 858 ∨ q = 853 ∨ q = 855 ∨ q ∈ [852, 854, 856, 857] ∧ within [(852, 859)] (q + 1) = true := by decide
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at n3
      have h0 := (wp_num hn.le (g3.mono n2.le) (by omega)).1
      rcases key _ n3.2 n3.1 with q | q | q | ⟨q, q'⟩
      · exact absurd q n4
      · have := (took_br hn q w3 w4).1
        rw [show W.pc u (n + 1) = 853 + 1 from by_contra fun h => this h (by simp only [Term.eval, op_eq, h0, hw]; decide)]; decide
      · have := (took_br hn q w5 w6).1
        rw [show W.pc u (n + 1) = 855 + 1 from by_contra fun h => this h (by simp only [Term.eval, op_ne, h0, hw]; decide)]; decide
      · rw [List.mem_singleton.1 (step n2 rfl (w1 _ q))]; exact q') (by change within _ (W.pc u iu) = false; rw [g4]; decide)
    have c3 : W.pc u n = 858 := c3
    obtain ⟨-, -, hr⟩ := at858 (by omega) (g3.mono c2.le) c3
    obtain ⟨z, hz⟩ := there1 (by omega) (g3.mono c2) hr
    obtain ⟨h9, h10⟩ := clear_at hz c3
    exact ⟨z, by convert h10 using 2; omega⟩
  · intro z hz
    obtain ⟨u, iu, ju, _, g1, g2, g3, g4⟩ := clear_is hz
    obtain ⟨-, -, hr⟩ := at858 (in_run g1) (past_of g1) g2
    have g1 := sole_rec g1 hr
    refine (first_ahead U B g1 h1 ?_ ht (by simp [Exec.tcgen05, g1]) ca).1
    unfold UpTo1044; rw [g2]; exact ⟨by omega, .inl (by decide), by decide, by decide⟩
omit U B

/-- **Block 0's first thread is past 1082 in a launch that has ended.** -/
theorem last_1082 (ov : Over W) : ∃ (u : Thread k) (i : Nat), i < (W.runs u).length ∧ W.Past u (i + 1) ∧ W.pc u i = 1082 := by
  obtain ⟨u, hc, hw, hl⟩ := W.thread 0 0 0 (by decide) (by decide) (by decide)
  obtain ⟨z, n, q, hz⟩ := ov u
  have hn := in_run hz
  have hp := past_of hz
  have T := W.way u
  obtain ⟨tab_, w1, w2, w3, w4⟩ := noEnd_ok
  -- it is at an exit
  have h6 : W.pc u n = 6486 ∨ W.pc u n = 6502 := by
    have hr := List.getElem?_eq_getElem hn
    have hv := valid_of_ev hz (by simp) hr
    obtain ⟨_, _, _, e1, h2, h3⟩ := own_pos hz
    cases e1
    rw [hr] at h2; cases h2
    obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
    have hc := (W.nx hr).fetch
    have h6 : (line (W.pc u n)).2 = .exit := by
      unfold Valid at hv
      rw [hc] at hv
      obtain ⟨_, _, v⟩ := hv
      by_contra he
      have := step_common (fun a mb cm e => W.X.no_cancel u (line (W.pc u n)).1 a mb cm (e ▸ List.mem_of_getElem? hc)) he v st (List.mem_of_getElem? h4) _ (List.mem_of_getElem? h5)
      simp at this
    have h7 := List.all_eq_true.1 w4 (W.pc u n) (List.mem_range.2 (T.pc_lt hn))
    rw [h6] at h7
    simpa only [Bool.or_eq_true, Nat.beq_eq] using h7
  have hs := T.skip_le hn.le (show (W.st u n).pc < tlen by change W.pc u n < _; unfold tlen; omega)
  obtain ⟨m, a1, a2, a3⟩ := T.must_pass (S := noEnd) (K := 1082) hs (by rw [T.at_skip (by omega)]; decide) (fun m m1 m2 m3 m4 => by
    change within _ (W.pc u m) = true at m3
    change W.pc u m ≠ 1082 at m4
    change within _ (W.pc u (m + 1)) = true
    have hm : m < (W.runs u).length := by omega
    have h2 := (T.goes hm).resolve_left fun h => T.goes_len (i := m + 1) (by omega) h
    have h2 : W.pc u (m + 1) ∈ Warp.succs (W.pc u m) (line (W.pc u m)).1 (line (W.pc u m)).2 := h2.1
    obtain ⟨⟨a, b⟩, h3, h4⟩ := List.any_eq_true.1 m3
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h4
    have h5 := List.all_eq_true.1 (List.all_eq_true.1 tab_ _ h3) (W.pc u m - a) (List.mem_range.2 (by omega))
    rw [show a + (W.pc u m - a) = W.pc u m by omega] at h5
    simp only [Bool.or_eq_true, Nat.beq_eq] at h5
    have two : ∀ {a b : Nat}, W.pc u (m + 1) ∈ [a, b] → W.pc u (m + 1) = a ∨ W.pc u (m + 1) = b := fun h => by simpa using h
    rcases h5 with (((h5 | h5) | h5) | h5) | h5
    · rw [h5, w1] at h2
      rcases two h2 with h | h
      · have := role (i := m + 1) (by omega) (hp.mono (by omega)) (by rw [h]; decide)
        rw [h, hw, end_roles.2.2.2.1 _ (rk_lt u)] at this; cases this
      · rw [h]; decide
    · rw [h5, w2] at h2
      obtain ⟨l1, l2, -⟩ := sig_who
      rcases two h2 with h | h
      · exact absurd (by rw [none_first hm.le, ite_eq_left hc]) ((took_br hm h5 l1 l2).1 (by rw [h]; decide))
      · rw [h]; decide
    · rw [h5, w3] at h2
      obtain ⟨-, -, -, -, l1, l2, -⟩ := sig_who
      rcases two h2 with h | h
      · refine absurd ?_ ((took_br hm h5 l1 l2).1 (by rw [h]; decide))
        simp only [Term.eval, op_ne, op_mov, (tid_num hm.le).1, show u.2.val = 0 by unfold wp at hw; unfold ln at hl; omega]; decide
      · rw [h]; decide
    · exact absurd h5 m4
    · exact List.all_eq_true.1 h5 _ h2) (by change within _ (W.pc u n) = false; rcases h6 with h | h <;> rw [h] <;> decide)
  exact ⟨u, m, by omega, hp.mono a2, a3⟩

include U B
/-- **A launch that has ended has waited for all ranks to leave.** -/
theorem ended (ov : Over W) : ∃ w, W.X.ranks.wait k.j W.me w := by
  obtain ⟨u, i, hi, hp, hpc⟩ := last_1082 ov
  obtain ⟨-, -, c, u0, u1, hr, ⟨b, q, rfl⟩, he⟩ := at1082 U B hi (hp.mono (Nat.le_succ i)) hpc
  obtain ⟨w, h1⟩ := hp i (Nat.lt_succ_self i) ((own_of (runs := W.X.all) (List.getElem?_eq_getElem hi)).2 (by rw [hr]; rfl) : ownAt W.X.all u i 1 0 = some (.acc ⟨bytesOf k k.r (At.signal (C.turn k.j)) 4, .read (.strong .acquire .sys) (.wait (.exits b q true)) u1⟩))
  have ans : (Cond.exits b q true).eval u1 = some true := by simpa [Op.answers] using W.ha.blocks_answers h1 rfl
  obtain ⟨m, rfl⟩ : ∃ m, u1 = .num m := by cases u1 <;> first | exact ⟨_, rfl⟩ | cases ans
  have hf : W.H.fp w = wordAt k.r (At.signal (C.turn k.j)) 4 := fp_word W.set.gpu h1
  have hm : m < 2 ^ 32 := by
    have hrv : W.H.rv w = .num m := by simp [Exec.rv, Exec.acc?, h1, Op.rv?, Option.bind]
    have := W.ha.rv_num_lt (by simp [Exec.Reads, Exec.acc?, h1, Op.reads]) hrv
    rwa [hf, width_sum (k := 8) fun l hl => Run.space_word l hl, word_length] at this
  rw [he m hm] at ans
  obtain rfl := of_decide_eq_true (Option.some.inj ans)
  exact ⟨w, act_of h1 (by simp [Exec.tcgen05, h1]), _, _, _, _, _, h1, by simp, hf⟩
end
end World
end Lachesis.MegaMoeEightGpus
