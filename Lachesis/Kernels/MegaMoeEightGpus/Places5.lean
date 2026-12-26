import Kernels.MegaMoeEightGpus.Places4
import Kernels.MegaMoeEightGpus.Polls
import Kernels.MegaMoeEightGpus.Waits

/-! # Every row is counted before a block is past the farewell

Whoever is past the farewell comes after a loader's wait for each tile, and that has heard the add of each of the tile's rows (`Places4`). A warp that polls in a turn, for a rank's count (588) or for its row's word (623), adds its row to a tile only after the poll: so its poll is over then too. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

local notation "Nr" => rowsFor k C

theorem loader_ways : onceOk 1335 [1221] [(1222, 1336), (6486, 6487)] = true ∧ onceOk 1342 [1338] [(1339, 1343)] = true := by decide +kernel
theorem line1335 : line 1335 = (some (1011, true), .bra 1345) ∧ look (bankAt 1335) 1011 = some (.binary (.setp .eq 32 false) (.var 9884) (.lit 4)) := by decide +kernel
theorem count722 : ∀ q < tlen, potOk (tab [(0, 723, 0), (723, 778, 1), (778, 792, 0), (6487, 6492, 0)]) [(722, 1), (777, -1)] q = true := tab_ok (by decide +kernel)
theorem scan_mid : ∀ p ∈ List.range' 572 18, headOf p = 570 := by decide +kernel

/-- **From the lines `F` to a line that does not follow them but by line `K`.** -/
theorem Way.leaves {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation} (T : Way e rs z st ρ) {K : Nat} {F : List Nat} {S : List (Nat × Nat)} (ok : onceOk K F S = true) {i j : Nat} (hij : i < j) (hj : j < rs.length) (hp : (st i).pc ∈ F) (hq : within S (st j).pc = false) : cnt st K i < cnt st K j := by
  unfold onceOk at ok
  rw [Bool.and_eq_true] at ok
  have hF : ∀ q ∈ Warp.succs (st i).pc (line (st i).pc).1 (line (st i).pc).2, within S q = true := by
    have := List.all_eq_true.1 ok.1 _ hp
    simp only [Bool.and_eq_true] at this
    exact List.all_eq_true.1 this.2
  have hS : ∀ p, within S p = true → p ≠ K → ∀ q ∈ Warp.succs p (line p).1 (line p).2, within S q = true := fun p h hne => by
    obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
    have := List.all_eq_true.1 (List.all_eq_true.1 ok.2 _ h1) (p - a) (List.mem_range.2 (by omega))
    rw [show a + (p - a) = p by omega, Bool.or_eq_true, beq_dec, decide_eq_true_eq] at this
    exact List.all_eq_true.1 (this.resolve_left hne)
  have key : ∀ n, i + 1 + n ≤ j → within S (st (i + 1 + n)).pc = true ∨ cnt st K i < cnt st K (i + 1 + n) := by
    intro n
    induction n with
    | zero =>
      intro hn
      rcases T.goes (i := i) (by omega) with h | ⟨h, -⟩
      · exact (T.goes_len (i := i + 1) (by omega) h).elim
      · exact .inl (hF _ h)
    | succ n ih =>
      intro hn
      rcases ih (by omega) with h | h
      · by_cases hK : (st (i + 1 + n)).pc = K
        · right
          have h1 := T.cnt_mono (K := K) (show i ≤ i + 1 + n by omega)
          change _ < cnt st K (i + 1 + n + 1)
          simp only [cnt]; rw [ite_eq_left hK]; omega
        · rcases T.goes (i := i + 1 + n) (by omega) with h2 | ⟨h2, -⟩
          · exact (T.goes_len (i := i + 1 + n + 1) (by omega) h2).elim
          · exact .inl (hS _ h hK _ h2)
      · exact .inr (h.trans_le (T.cnt_mono (by omega)))
  have h1 := key (j - (i + 1)) (by omega)
  rw [show i + 1 + (j - (i + 1)) = j by omega] at h1
  exact h1.resolve_left fun h => by rw [hq] at h; cases h
theorem cnt_up {st : Nat → State} {K i j : Nat} (h : i ≤ j) : cnt st K i ≤ cnt st K j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)
/-- A line passed between two visits. -/
theorem came_by {st : Nat → State} {K i : Nat} : ∀ {j}, cnt st K i < cnt st K j → ∃ m, i ≤ m ∧ m < j ∧ (st m).pc = K
  | 0, h => by simp [cnt] at h
  | j + 1, h => by
    by_cases hK : (st j).pc = K
    · by_cases hj : i ≤ j
      · exact ⟨j, hj, Nat.lt_succ_self j, hK⟩
      · have := cnt_up (st := st) (K := K) (show j + 1 ≤ i by omega); omega
    · simp only [cnt, hK, ite_false, Nat.add_zero] at h
      obtain ⟨m, h1, h2, h3⟩ := came_by h; exact ⟨m, h1, by omega, h3⟩

namespace World
/-- A loader that has gone on past its wait has made it. -/
theorem wait_there {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = 1342) (hm : W.ρ t i 9892 < 640) : ∃ (q : W.E) (c : Cond) (v : Val), W.H.ev q = .own t (t, i) 1 (.acc ⟨tileW k (W.ρ t i 9892), .read (.strong .acquire .gpu) (.wait c) v⟩) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hr := List.getElem?_eq_getElem hi
  have hv1 := wait_val hi (hp.mono (Nat.le_succ i)) hpc hm
  have hs := (W.set.buf_low W.set.gpu)
  have hv := poll_valid hi (hp.mono (Nat.le_succ i)) (by omega) ((congrArg line hpc).trans line1342) ⟨_, hv1, k.r, W.set.gpu, Nat.le_add_right _ _, by unfold At.size; omega, by omega, by decide⟩
  have hby := W.set.bytes_buf t (q := k.r) (o := 37632 + 4 * W.ρ t i 9892) (w := 4) W.set.gpu (by unfold At.size; omega) (by decide) (by decide) (by omega)
  obtain ⟨told, pick, h⟩ := N.step_of ((congrArg line hpc).trans line1342) hv
  simp only [Instr.step] at h
  obtain ⟨v', g1, h⟩ := Option.bind_eq_some_iff.1 h
  rw [hv1] at g1; cases g1
  obtain ⟨l, g2, h⟩ := Option.bind_eq_some_iff.1 h
  rw [hby] at g2; cases g2
  obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨h5, -⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨e, he⟩ := hp i (Nat.lt_succ_self i) ((own_of hr).2 (by rw [← h5]; rfl) : ownAt W.runs t i 1 0 = some (.acc ⟨tileW k (W.ρ t i 9892), .read (.strong .acquire .gpu) (.wait c) (told.own 1)⟩))
  exact ⟨e, c, _, he⟩
/-- **A loader that has gone on from a round of the experts' first products has waited in it for the tile's rows.** -/
theorem loader_waited {t : Thread k} (hw : wp t = 4) {i n : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hn : n + 2 ≤ W.rnd t i) (hk : W.Posted t.1 n 0 1) : ∃ m < i, W.pc t m = 1342 ∧ W.rnd t m = n + 1 := by
  have T := W.way t
  have hK : (lp t).K = 1221 := by unfold lp lpOf; rw [hw]; rfl
  unfold rnd at hn ⊢
  rw [hK] at hn ⊢
  obtain ⟨j2, a1, a2, a3⟩ := T.nth (K := 1221) (n := n + 1) (i := i) (by omega)
  obtain ⟨j1, b1, b2, b3⟩ := T.nth (K := 1221) (n := n) (i := j2) (by omega)
  have a2 : W.pc t j2 = 1221 := a2
  have b2 : W.pc t j1 = 1221 := b2
  have hj2 : j2 < (W.runs t).length := by omega
  obtain ⟨m, c1, c2, c3⟩ := came_by (T.leaves loader_ways.1 b1 hj2 (by rw [show (W.st t j1).pc = 1221 from b2]; simp) (by rw [show (W.st t j2).pc = 1221 from a2]; decide))
  have c3 : W.pc t m = 1335 := c3
  have hne : m ≠ j1 := by rintro rfl; omega
  have hcn : ∀ q, j1 < q → q ≤ j2 → cnt (W.st t) 1221 q = n + 1 := fun q h1 h2 => by
    have h3 := T.cnt_mono (K := 1221) (show j1 + 1 ≤ q from h1)
    have h4 := T.cnt_mono (K := 1221) h2
    simp only [cnt] at h3
    rw [ite_eq_left (show (W.st t j1).pc = 1221 from b2)] at h3; omega
  -- the kind is 1
  have hml : m < (W.runs t).length := by omega
  obtain ⟨n', d1, d2, -⟩ := la_told hml (hp.mono (by omega)) (by omega)
  unfold rnd at d1
  rw [hK, hcn m (by omega) c2.le] at d1
  obtain rfl : n = n' := by omega
  have d3 : W.ρ t m 9884 = 1 := word_one d2 hk
  have e1 : W.pc t (m + 1) = 1336 := by
    by_contra h
    have := (took_br hml c3 line1335.1 line1335.2).1 h
    simp only [Term.eval, d3] at this; exact this (by decide)
  have step : ∀ {j p}, j < (W.runs t).length → W.pc t j = p → Warp.succs p (line p).1 (line p).2 = [p + 1] → j + 1 < (W.runs t).length → W.pc t (j + 1) = p + 1 := fun {j p} h1 h2 h3 h4 => by
    rcases T.goes h1 with h | ⟨h, -⟩
    · exact (T.goes_len h4 h).elim
    · rw [show (W.st t j).pc = p from h2, h3] at h; exact List.mem_singleton.1 h
  have e2 : W.pc t (m + 2) = 1337 := step (j := m + 1) (by omega) e1 (by decide +kernel) (by omega)
  have hm2 : m + 2 < j2 := by
    rcases Nat.lt_trichotomy (m + 2) j2 with h | h | h
    · exact h
    · rw [h] at e2; omega
    · have : j2 = m + 1 := by omega
      rw [this] at a2; omega
  have e3 : W.ρ t (m + 2) 9884 = 1 := by
    rw [keep_ans W (j := m + 1) (by omega) (by decide) (by rw [e1]; decide), keep_ans W hml (by decide) (by rw [c3]; decide)]; exact d3
  have e4 : W.pc t (m + 3) = 1338 := by
    by_contra h
    have := (took_br (j := m + 2) (by omega) e2 line1337.1 line1337.2.1).1 h
    simp only [Term.eval, e3] at this; exact this (by decide)
  have hm3 : m + 3 < j2 := by
    rcases Nat.lt_or_eq_of_le (show m + 3 ≤ j2 from hm2) with h | h
    · exact h
    · rw [h] at e4; omega
  obtain ⟨m', f1, f2, f3⟩ := came_by (T.leaves loader_ways.2 hm3 hj2 (by rw [show (W.st t (m + 3)).pc = 1338 from e4]; simp) (by rw [show (W.st t j2).pc = 1221 from a2]; decide))
  exact ⟨m', by omega, f3, hcn m' (by omega) f2.le⟩

/-- **When a thread is past the farewell, the add of any row of the experts' is over.** -/
theorem add_over (S : Sums W) (O : Opened W) {e2 : W.E} {t : Thread k} {i2 j2 : Nat} {y2 : Ev Loc} (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (ht : W.Aft t i2) (c2 : W.H.tcgen05 e2 = false) {e x : Nat} (he : e < 48) (hx : x < Nr e) :
    ∃ (u : Thread k) (iu : Nat) (a : W.E) (y : Access Loc Empty .thread), W.pc u iu = 776 ∧ W.place u iu = Arith.spot Nr e x ∧ W.H.ev a = .own u (u, iu) 0 (.acc y) ∧ W.H.tcgen05 a = false ∧ W.H.HeldBy a e2 := by
  obtain ⟨r1, r2⟩ := Arith.row_in hx
  have hb : Arith.off Nr e + x / Arith.per (Nr e) < blocksTo k C 48 := by
    have h1 : Arith.off Nr (e + 1) = _ := Arith.off_succ _
    have h2 : Arith.off Nr (e + 1) ≤ Arith.off Nr 48 := Arith.off_mono (by omega)
    unfold blocksTo; omega
  obtain ⟨c, n, ⟨k0, k4, -⟩, kall⟩ := jobs_over (uses_all W) S O h2 ht (kd := 1) (s := 0) (.inl ⟨rfl, hb, by decide⟩)
  obtain ⟨us, is, k0'⟩ := id k0
  have hc : c < 148 := by have h1 := W.set.cta us; have h2 : us.1.val = ld c := k0'.2.2.2.1; unfold ld at h2; omega
  obtain ⟨v, v1, v2, -⟩ := W.thread c 4 0 hc (by decide) (by decide)
  obtain ⟨e', iv, jv, yv, l1, -, l2⟩ := kall v ⟨by omega, by omega⟩ (by rw [v1])
  have hiv : iv < (W.runs v).length := by obtain ⟨_, _, _, e, hr, -⟩ := own_pos l1; cases e; exact (List.getElem?_eq_some_iff.1 hr).1
  have hpv := past_of l1
  obtain ⟨m, m1, m2, m3⟩ := loader_waited v2 hiv hpv l2 (by rw [v1]; exact k0)
  have hml : m < (W.runs v).length := by omega
  obtain ⟨-, a4, a5⟩ := loader_kind hml (hpv.mono m1.le) m2 m3
  have hb' : W.ρ v m 9892 = Arith.off Nr e + x / Arith.per (Nr e) := word_one a4 (by rw [v1]; exact k4)
  have h640 : W.ρ v m 9892 < 640 := by have := W.off_low (le_refl 48); unfold blocksTo at hb; omega
  obtain ⟨q, cq, uq, hq⟩ := wait_there hml (hpv.mono (show m + 1 ≤ iv from m1)) m2 h640
  obtain ⟨e1, he1, m', hm', hbm, hrm⟩ := task_rows S (by rw [v1]; exact k0) a4 a5
  rw [hb'] at hbm
  obtain ⟨rfl, rfl⟩ := Arith.block_one r1 hm' hbm
  obtain ⟨u, iu, a, y, d1, d2, d3, d4, d5, d6⟩ := rows_heard_in S O hq m2 m3 a4 a5 (hrm ▸ r2)
  obtain ⟨g1, g2⟩ := grid_ahead (uses_all W) O.begins hq h2 (tile_fore hml (hpv.mono m1.le) m2) ht (by simp [Exec.tcgen05, hq]) c2
  refine ⟨u, iu, a, y, d1, ?_, d3, d4, d5.trans g1.1, d6.prior (g2 ⟨_, _, _, _, rfl⟩)⟩
  rw [d2, hb']; rfl

/-- **An add to a tile's word is over before anything past the farewell.** -/
theorem adds_over (S : Sums W) (O : Opened W) {e1 e2 : W.E} {u t : Thread k} {i1 i2 j1 j2 : Nat} {y1 y2 : Ev Loc} (h1 : W.H.ev e1 = .own u (u, i1) j1 y1) (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (hpc : W.pc u i1 = 776) (ht : W.Aft t i2) (c2 : W.H.tcgen05 e2 = false) : W.H.BasePath e1 e2 := by
  have h0 : W.AddAt (W.place u i1 / 192) e1 u i1 := ⟨hpc, rfl, _, _, h1⟩
  obtain ⟨l1, p1, e, he, x, hx, g1, -⟩ := tile_add S h0
  obtain ⟨v, iv, a, y, d1, d2, d3, -, d5⟩ := add_over S O h2 ht c2 he hx
  have l2 : iv < (W.runs v).length := by obtain ⟨_, _, _, e, hr, -⟩ := own_pos d3; cases e; exact (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨c1, c3⟩ := place_once S l1 l2 p1 (past_of d3) ⟨by rw [hpc]; decide, by rw [hpc]; decide⟩ ⟨by rw [d1]; decide, by rw [d1]; decide⟩ (g1.trans d2.symm)
  obtain ⟨rfl, rfl⟩ := lone_one c1 (p := 776) (K := 765) (by decide) l1 l2 p1 (past_of d3) hpc d1 c3
  rw [add_one S h0 (m' := _) ⟨d1, rfl, _, _, d3⟩]; exact d5.1

/-- In a turn, behind the search among the experts, the pull number is a row of one of them. -/
theorem row_at (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 572 ≤ W.pc t i ∧ W.pc t i < 778) : ∃ e < 48, ∃ x < Nr e, W.ρ t i 105889 = cum Nr e + x := by
  have T := W.way t
  obtain ⟨p, hpc⟩ : ∃ p, W.pc t i = p := ⟨_, rfl⟩
  rw [hpc] at h
  have fin : ∀ {ρ : Valuation}, Here k C ρ → ∃ e < 48, ∃ x < Nr e, ρ 105889 = cum Nr e + x := fun {ρ} H => by
    obtain ⟨⟨a1, a2, a3, -⟩, a4, a5⟩ := H
    have := cum_succ Nr (ρ 106400)
    exact ⟨_, a1, ρ 105889 - cum Nr (ρ 106400), by omega, by omega⟩
  by_cases h1 : 591 ≤ p
  · exact fin (seated S hi.le hp (.inl (by omega))).toHere
  by_cases h2 : p = 590
  · exact fin ((scan_ok S hi.le (by rw [hpc, h2]; decide) (by rw [hpc, h2]; decide +kernel) hp).read (hpc.trans h2)).1
  · have hh := scan_mid p (by rw [List.mem_range'_1]; omega)
    have hpl : p < len := by unfold len; omega
    obtain ⟨g1, g2⟩ := at_head W hi.le hpc hpl hh (by omega)
    have K := (scan_ok S (t := t) (i := i - (p - 570)) (by omega) (by rw [g1]; decide) (by rw [g1]; decide +kernel) (hp.mono (by omega))).done g1
    refine fin ((K.resolve_right fun ⟨h3, _⟩ => ?_).cong fun v hv => g2 v (.inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega)))
    have hx := T.passed1 (i := i) (p := p) (q := 571) (r := 423) (u := 782) hi.le hpc hpl (by omega) (by omega) test571.1 test571.2 (by
      show (Term.binary (.setp .gt 32 false) (.var 106400) (.lit 47)).avoids (ans 571 0) (ans p 8) = true
      simp only [Term.avoids, Bool.and_true, Bool.or_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; unfold ans; omega)
    simp only [Term.eval, op_gt] at hx
    rw [g2 106400 (.inl (by decide)), h3] at hx
    exact absurd hx (by decide)
/-- **What a warp does in a turn before its lanes meet at 722 is over before anything past the farewell**: its polls for a rank's count and for its row's word. -/
theorem polls_over (S : Sums W) (O : Opened W) {e1 e2 : W.E} {u t : Thread k} {i1 i2 j1 j2 : Nat} {y1 y2 : Ev Loc} (h1 : W.H.ev e1 = .own u (u, i1) j1 y1) (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (hp : 572 ≤ W.pc u i1 ∧ W.pc u i1 < 722) (ht : W.Aft t i2) (c1 : W.H.tcgen05 e1 = false) (c2 : W.H.tcgen05 e2 = false) : W.H.Ahead e1 e2 := by
  have l1 : i1 < (W.runs u).length := by obtain ⟨_, _, _, e, hr, -⟩ := own_pos h1; cases e; exact (List.getElem?_eq_some_iff.1 hr).1
  have p1 := past_of h1
  obtain ⟨e, he, x, hx, g1⟩ := row_at S l1 p1 ⟨hp.1, by omega⟩
  obtain ⟨v, iv, a, y, d1, d2, d3, d4, d5⟩ := add_over S O h2 ht c2 he hx
  have l2 : iv < (W.runs v).length := by obtain ⟨_, _, _, e, hr, -⟩ := own_pos d3; cases e; exact (List.getElem?_eq_some_iff.1 hr).1
  have p2 := past_of d3
  obtain ⟨x', b1, -, b3, -, b5⟩ := turn_place S l2 p2 (by omega)
  obtain ⟨c3, c4⟩ := Arith.spot_inj b1 hx (b5.symm.trans d2)
  rw [num_is S l1 p1 (by omega)] at g1
  rw [num_is S l2 p2 (by omega), c3, c4, ← g1] at b3
  obtain ⟨s1, s2, s3⟩ := num_one (pulls_only l2 p2 (by omega)) (pulls_only l1 p1 (by omega)) (W.set.cta v) (W.set.cta u) b3
  have t1 := (W.way u).pot count722 l1.le (a := 0) (show W.pc u i1 < 6503 by omega) (by
    change tab _ (W.pc u i1) = _; simp [tab, ble_dec, blt_dec, show W.pc u i1 < 723 by omega])
  have t2 := (W.way v).pot count722 l2.le (a := 1) (by rw [show (W.st v iv).pc = 776 from d1]; decide) (by rw [show (W.st v iv).pc = 776 from d1]; decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at t1 t2
  exact (warp_ahead ⟨(Fin.ext s1).symm, s2.symm⟩ (L := [722]) (by decide +kernel) h1 d3 c1 d4 (by simp only [List.mem_singleton]; omega) (by rw [cntL_sole, cntL_sole]; omega)).trans d5.ahead
end World
end Lachesis.MegaMoeEightGpus
