import Kernels.MegaMoe.Places7
import Kernels.MegaMoe.Jobs
import Kernels.MegaMoe.PlacesW

/-! # Every poll is over when a block is past the farewell

A lane that polls at line 627 or 663 stands at a row; its warp adds that row to its block's word only after the poll. Whoever is past the farewell comes after a loader's wait for that word, and the wait has heard the add. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

namespace World
theorem write_ordinary {e : W.E} {t : Thread k} {r : Thread k × Nat} {j n : Nat} {fp : List Loc} {sm : Strength Wr} (h : W.H.ev e = .own t r j (.acc ⟨fp, .write sm n⟩)) : W.H.tcgen05 e = false ∧ W.H.proxy e = .generic := ⟨by simp [Exec.tcgen05, h], proxy_own h (by simp)⟩

/-- An add heard along the word is before the wait. -/
theorem hops_base (TN : Lanes W N) {b : Nat} {a q : W.E} (ha : Adds W b a) (hq : Hears W b q) (hx : W.H.acq q = true) (hh : W.H.HeadsAcquire q) (h : Relation.TransGen W.H.Hop a q) : W.H.BasePath a q := by
  obtain ⟨t, i, R, f, u, -, -, -, -, -, h1⟩ := adds_ev TN ha
  obtain ⟨t', i', j', op, h2, -⟩ := id hq
  have hne : a ≠ q := by rintro rfl; exact W.ha.time.1 a (hops_before h)
  exact (Exec.Sync.of_obs (.inl h) (by simp [Exec.rel, Exec.acc?, h1, Op.rel]) hh hx (hears_strong (adds_hears TN ha) hq) hne).base (not_restrictedFence_acc h1) (not_restrictedFence_acc h2)

/-- **Whoever has waited for a block of rows has heard of each of its rows.** -/
theorem rows_heard' (TN : Lanes W (rowsOf C (rows k))) {t : Thread k} {i n b r x j0 : Nat} {q : W.E} {fp : List Loc} {sm : Strength Rd} {c : Cond} {v : Val} (hq : W.H.ev q = .own t (t, i) j0 (.acc ⟨fp, .read sm (.wait c) v⟩)) (hpc : W.pc t i = 1437) (hn : rnd W t i = n + 1) (hb : Posted W t.1 n 4 b) (hr : Posted W t.1 n 5 r) (hx : x < r) :
    b ≤ 87 ∧ BlockOf (rowsOf C (rows k)) b r ∧ ∃ (u : Thread k) (iu : Nat) (a : W.E) (y : Access Loc Empty .thread), (W.pc u iu = 573 ∨ W.pc u iu = 845) ∧ place W u iu = 240 * b + x ∧ W.H.ev a = .own u (u, iu) 0 (.acc y) ∧ W.H.tcgen05 a = false ∧ W.H.Before a q ∧ W.H.BasePath a q := by
  obtain ⟨i', _, rc, e, hrc, -⟩ := own_pos hq
  cases e
  have hi := (List.getElem?_eq_some_iff.1 hrc).1
  have hp := past_of hq
  -- the task
  obtain ⟨n1, u1, iu1, a1, a2⟩ := la_word (p := 1380) (x := 4) (by simp) hi hp (by omega)
  obtain ⟨n0, u0, iu0, b1, b2⟩ := la_word (p := 1379) (x := 0) (by simp) hi hp (by omega)
  obtain rfl : n = n1 := by omega
  obtain rfl : n = n0 := by omega
  obtain ⟨u2, iu2, hb⟩ := hb
  have hbv : W.ρ t i 11140 = b := a2.eq hb
  have hk1 : W.ρ t i 11132 = 1 := by
    have h := (W.way t).passed1 (i := i) (p := 1437) (q := 1432) (r := 1089) (u := 1445) hi.le hpc (by decide) (la_ways.2.2.2.2.trans (by decide)) (by decide) la_tests.2.1 la_tests.2.2 (by decide)
    simp only [Term.eval, op_ne] at h
    have h2 : W.ρ t i 11132 < 2 ^ 32 := by
      obtain ⟨-, -, -, -, -, -, ⟨-, tm, -, h3⟩ | ⟨-, h3⟩⟩ := b2
      · rw [show W.ρ t i 11132 = _ from h3]; exact Nat.mod_lt _ (by decide)
      · rw [show W.ρ t i 11132 = _ from h3]; decide
    by_contra hc; rw [ite_eq_left (by omega)] at h; cases h
  obtain ⟨e, he⟩ := b2.word (x' := 1) (by decide)
  obtain ⟨q0, hq0⟩ := b2.word (x' := 2) (by decide)
  obtain ⟨c1, c2, c3, c4⟩ := post_words ⟨_, _, b2⟩ (by rw [show W.ρ t i (ans 1379 0) = 1 from hk1]; decide) ⟨_, _, he⟩ ⟨_, _, hq0⟩ ⟨_, _, hb⟩ hr
  rw [blocks_sum k C (by omega)] at c3
  have h88 := sum_blk TN.small
  have h87 : b ≤ 87 := by
    have := sumTo_mono (rowsOf C (rows k)) (show e + 1 ≤ 32 by omega)
    rw [sumTo_succ _ (show e ≤ 15 by omega)] at this; omega
  have hBO : BlockOf (rowsOf C (rows k)) b r := ⟨e, by omega, q0, c2, c3, c4⟩
  refine ⟨h87, hBO, ?_⟩
  obtain ⟨rfl, rfl, z, rfl, hz⟩ := la_wait hq hpc hbv h87
  have hH : Hears W b q := ⟨t, i, j0, _, hq, rfl, rfl⟩
  have hacq : W.H.acq q = true := by simp [Exec.acq, Exec.acc?, hq, Op.acq]
  have hhd : W.H.HeadsAcquire q := Exec.heads_own hq rfl fun _ => rfl
  have cq : W.H.tcgen05 q = false := by simp [Exec.tcgen05, hq]
  obtain ⟨a, g1, g2, g3⟩ := all_heard TN h87 hBO (by omega) hH (fun {e} hc {z t' i' j' fp' sm' m'} hz' haft => by
      obtain ⟨cz, pz⟩ := write_ordinary hz'
      have h1 := grid_cross hq hz' (la_before hi hp hpc) haft cq cz
      rcases hc with rfl | ⟨h2, h3⟩
      · exact W.ha.base_cause h1 (proxy_own hq (by simp)) pz
      · obtain ⟨_, _, _, _, _, -, -, -, -, -, h4⟩ := adds_ev TN h2
        exact W.ha.base_cause ((hops_base TN h2 hH hacq hhd h3).trans h1) (proxy_own h4 (by simp)) pz)
    (read_facts hq).2.2 hz hx
  obtain ⟨u, iu, R, f, w, f1, -, -, -, f2, f3⟩ := adds_ev TN g1
  have f4 : spot W a = place W u iu % 240 := by unfold spot; rw [f3]
  exact ⟨u, iu, a, _, f1, by omega, f3, by simp [Exec.tcgen05, f3], hops_before g2, hops_base TN g1 hH hacq hhd g2⟩

/-- Each turn passes line 678 once. -/
theorem turnT : ∀ q < len, potOk (tab [(0, 395, 0), (395, 396, 0), (396, 577, -1), (616, 679, -1), (679, 852, 0), (5924, 5929, -1)]) [(678, 1), (395, -1)] q = true := tab_ok (by decide +kernel)
theorem line678 : line 678 = (none, .barWarp (.imm 4294967295)) ∧ together 678 = true := by decide +kernel
theorem ldc {c : Nat} (h : ld c < 148) : c < 148 := by unfold ld at h; omega

/-- A lane that polls stands at a row of its expert's. -/
theorem at_poll (TN : Lanes W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 627 ∨ W.pc t i = 663) : ∃ e ≤ 15, cum N e ≤ W.ρ t i 105121 ∧ W.ρ t i 105121 < cum N (e + 1) := by
  rcases hpc with h | h
  · obtain ⟨g1, g2⟩ := at_head W hi.le h (by decide) (q := 616) (by decide) (by decide)
    have S := scan_ok TN (i - (627 - 616)) (by omega) (hp.mono (by omega))
    have h15 := S.e (by rw [g1]; decide)
    obtain ⟨d1, d2, -, -⟩ := S.d (by rw [g1]; decide) h15
    have hml : i - (627 - 616) < (W.runs t).length := by omega
    have hd := (W.way t).dom seat_doms.2.2.2 hml.le (show within _ (W.st t (i - (627 - 616))).pc = true by rw [show (W.st t (i - (627 - 616))).pc = 616 from g1]; decide) ((W.way t).pc_lt hml)
    obtain ⟨s1, s2, -⟩ := (seats TN _ hml (hp.mono (by omega))).d (by rw [cnt_on]; omega) h15
    rw [g2 105121 (by decide)]
    exact ⟨_, h15, by omega, by omega⟩
  · obtain ⟨h1, -, -, -, -, h2, h3⟩ := here TN hi hp (by rw [h]; decide)
    exact ⟨_, h1, h2, h3⟩

/-- **When a thread is past the farewell, the add of any row of the experts' is over**: a loader has waited for its block. -/
theorem add_over (TN : Lanes W (rowsOf C (rows k))) {e2 : W.E} {t : Thread k} {i2 j2 : Nat} {y2 : Ev Loc} (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (ht : Aft W t i2) (c2 : W.H.tcgen05 e2 = false) {P p f : Nat} (hs : Seat (rowsOf C (rows k)) P p f) :
    ∃ (ua : Thread k) (ia : Nat) (a : W.E) (y : Access Loc Empty .thread), (W.pc ua ia = 573 ∨ W.pc ua ia = 845) ∧ place W ua ia = p ∧ W.H.ev a = .own ua (ua, ia) 0 (.acc y) ∧ W.H.tcgen05 a = false ∧ W.H.BasePath a e2 := by
  have h88 := sum_blk TN.small
  -- its row's block is some task's, and that is over
  have hblk : p / 240 < blocksTo k C 16 := by
    obtain ⟨e', h15', b1, b2, b3, -⟩ := hs
    have hNe := TN.each e' (by omega)
    have b4 := cum_succ (rowsOf C (rows k)) h15'
    have b5 := quo_blk (n := rowsOf C (rows k) e') (x := P - cum (rowsOf C (rows k)) e') (by omega) hNe
    obtain ⟨g1, g2, -⟩ := per_facts (n := rowsOf C (rows k) e') (by omega) hNe
    have b6 := Nat.mod_lt (P - cum (rowsOf C (rows k)) e') (show 0 < per (rowsOf C (rows k) e') by omega)
    rw [blocks_sum k C le_rfl, b3, (div240 (b6.trans_le g2)).1]
    have b7 := sumTo_mono (rowsOf C (rows k)) (show e' + 1 ≤ 16 by omega)
    rw [sumTo_succ _ h15'] at b7; omega
  obtain ⟨c, n, ⟨k0, k4, -⟩, kall⟩ := jobs_over h2 ht (.inl ⟨rfl, show 0 < 16 by decide⟩) hblk
  obtain ⟨us, is, k0⟩ := id k0
  have hc : c < 148 := ldc (by rw [← k0.2.2.2.1]; exact W.set.cta us)
  obtain ⟨v, v1, v2, v3⟩ := W.thread c 4 0 hc (by decide) (by decide)
  obtain ⟨e', iv, jv, yv, l1, -, l2⟩ := kall v ⟨by omega, by omega⟩ (by rw [v1])
  have hiv : iv < (W.runs v).length := by obtain ⟨_, _, _, e, hr, -⟩ := own_pos l1; cases e; exact (List.getElem?_eq_some_iff.1 hr).1
  have hpv := past_of l1
  obtain ⟨m, m1, m2, m3⟩ := la_waited v2 hiv hpv l2 ⟨us, is, by rw [v1]; exact k0⟩
  have hml : m < (W.runs v).length := by omega
  -- the wait is there
  obtain ⟨n1, u1, iu1, a3, a4⟩ := la_word (p := 1380) (x := 4) (by simp) hml (hpv.mono m1.le) (by omega)
  obtain rfl : n = n1 := by omega
  obtain ⟨u4, iu4, k4'⟩ := id k4
  have hbv : W.ρ v m 11140 = p / 240 := a4.eq (by rw [v1]; exact k4')
  obtain ⟨r, k5⟩ := k0.word (x' := 5) (by decide)
  obtain ⟨q, cq, uq, hq⟩ := la_there hml (hpv.mono (show m + 1 ≤ iv from m1)) m2 hbv (by rw [blocks_sum k C le_rfl] at hblk; have := sumTo_mono (rowsOf C (rows k)) (show 16 ≤ 32 by decide); omega)
  -- and has heard the row's add
  have hBO : BlockOf (rowsOf C (rows k)) (p / 240) r := by
    obtain ⟨ex, hex⟩ := k0.word (x' := 1) (by decide)
    obtain ⟨qx, hqx⟩ := k0.word (x' := 2) (by decide)
    obtain ⟨c1, c2, c3, c4⟩ := post_words ⟨_, _, k0⟩ (by decide) ⟨_, _, hex⟩ ⟨_, _, hqx⟩ k4 ⟨_, _, k5⟩
    rw [blocks_sum k C (by omega)] at c3
    exact ⟨ex, by omega, qx, c2, c3, c4⟩
  obtain ⟨-, -, ua, ia, a, ya, d1, d2, d3, d4, -, d5⟩ := rows_heard' TN hq m2 m3 (by rw [v1]; exact k4) (by rw [v1]; exact ⟨_, _, k5⟩) (hs.row TN.each hBO).1
  rw [show 240 * (p / 240) + p % 240 = p by omega] at d2
  exact ⟨ua, ia, a, ya, d1, d2, d3, d4, d5.trans (grid_cross hq h2 (la_before hml (hpv.mono m1.le) m2) ht (by simp [Exec.tcgen05, hq]) c2)⟩

/-- **A poll for an expert's total, or for a word of the table of rows, is over before anything past the farewell.** -/
theorem polls_over' (TN : Lanes W (rowsOf C (rows k))) {e1 e2 : W.E} {u t : Thread k} {i1 i2 j1 j2 : Nat} {y1 y2 : Ev Loc} (h1 : W.H.ev e1 = .own u (u, i1) j1 y1) (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (hpc : W.pc u i1 = 627 ∨ W.pc u i1 = 663) (ht : Aft W t i2) (c1 : W.H.tcgen05 e1 = false) (c2 : W.H.tcgen05 e2 = false) : W.H.BasePath e1 e2 := by
  obtain ⟨i', _, rc, e, hrc, -⟩ := own_pos h1
  cases e
  have hi := (List.getElem?_eq_some_iff.1 hrc).1
  have hp := past_of h1
  have T := W.way u
  obtain ⟨e, h15, a1, a2⟩ := at_poll TN hi hp hpc
  obtain ⟨p, f, hs⟩ : ∃ p f, Seat (rowsOf C (rows k)) (W.ρ u i1 105121) p f := ⟨_, _, e, h15, a1, a2, rfl, rfl⟩
  have hw : wp u < 4 := by
    have g1 := role hi hp (by omega)
    have g2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 pool_roles (W.pc u i1) (by rcases hpc with h | h <;> rw [h] <;> simp)) (wp u) (List.mem_range.2 (W.wp_lt u))) (rk u) (List.mem_range.2 (rk_lt u))
    rw [g1] at g2; simpa [blt_dec] using g2
  -- the turn
  have hon : 0 < cnt (W.st u) 395 (i1 + 1) := by
    have := T.dom seat_doms.2.1 hi.le (show within _ (W.pc u i1) = true by rcases hpc with h | h <;> rw [h] <;> decide) (T.pc_lt hi); rw [cnt_on]; omega
  obtain ⟨p1, -, -⟩ := (turns TN i1 hi hp).p hon
  obtain ⟨ua, ia, a, ya, d1, d2, d3, d4, d5⟩ := add_over TN h2 ht c2 hs
  have hia : ia < (W.runs ua).length := by obtain ⟨_, _, _, e, hr, -⟩ := own_pos d3; cases e; exact (List.getElem?_eq_some_iff.1 hr).1
  have hpa := past_of d3
  obtain ⟨R, g, A⟩ := add_at TN hia hpa d1
  obtain ⟨rfl, -⟩ := (d2 ▸ A.seat).exp TN.each hs
  -- which its warp made in this turn or the next
  have key : u.1.val = ua.1.val ∧ wp u = wp ua ∧ cnt (W.st u) 395 (i1 + 1) ≤ cnt (W.st ua) 395 (ia + 1) ∧ (W.pc ua ia = 573 → cnt (W.st u) 395 (i1 + 1) < cnt (W.st ua) 395 (ia + 1)) := by
    have z1 := A.turn; have z2 := A.two; have z3 := A.w; have z4 := A.l; have z0 := A.z
    have z5 := W.set.cta u; have z6 := W.set.cta ua
    generalize cnt (W.st ua) 395 (ia + 1) = T1 at *
    generalize cnt (W.st u) 395 (i1 + 1) = T2 at *
    generalize W.ρ u i1 105121 = P at *
    generalize ln ua = l at *
    clear a1 a2 hs d2 A
    have : T2 + 1 = T1 + l := by omega
    exact ⟨by omega, by omega, by omega, fun h => by have := z0 h; omega⟩
  have t1 : (cnt (W.st u) 678 i1 : Int) = cnt (W.st u) 395 i1 - 1 := by
    have := T.pot turnT hi.le (T.pc_lt hi) (a := -1) (by rcases hpc with h | h <;> rw [show (W.st u i1).pc = _ from h] <;> decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  have t2 : (cnt (W.st ua) 678 ia : Int) + (if W.pc ua ia = 573 then 1 else 0) = cnt (W.st ua) 395 ia := by
    rcases d1 with h | h
    · have := (W.way ua).pot turnT hia.le ((W.way ua).pc_lt hia) (a := -1) (by rw [show (W.st ua ia).pc = _ from h]; decide)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; rw [ite_eq_left h]; omega
    · have := (W.way ua).pot turnT hia.le ((W.way ua).pc_lt hia) (a := 0) (by rw [show (W.st ua ia).pc = _ from h]; decide)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; rw [ite_eq_right (by omega)]; omega
  have hlt : cnt (W.st u) 678 i1 < cnt (W.st ua) 678 ia := by
    rw [cnt_on, cnt_on, ite_eq_right (show ¬W.pc u i1 = 395 by omega), ite_eq_right (show ¬W.pc ua ia = 395 by omega)] at key
    obtain ⟨-, -, key, key0⟩ := key
    split at t2
    · have := key0 ‹_›; omega
    · omega
  exact (mate_cross ⟨Fin.ext key.1, key.2.1⟩ line678.2 line678.1 h1 d3 c1 d4 (by omega) hlt).trans d5
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.polls_over'
