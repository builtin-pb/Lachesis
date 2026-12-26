import Kernels.MegaMoe.Stage
import Kernels.MegaMoe.Slices
import Kernels.MegaMoe.PoolP
import Kernels.MegaMoe.OwnRec
import Kernels.MegaMoe.Farewell10

/-! # Who has heard of a row's add

The tokens' loader waits in a task of the first kind for the adds of all its block's rows; the epilogue waits for the loader; and an epilogue in a task of the second kind has waited for a loader that has waited for the marks that the first ones made. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem line1438 : line 1438 = (none, .fence (.proxy (.sp .global))) ∧ (cutOf 1438).isNone := by decide +kernel
theorem late_none5 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1174, 0), (1367, 1555, 0)]) [(5879, 1), (5889, 1), (5899, 1), (5909, 1), (5919, 1)] q = true := tab_ok (by decide +kernel)

namespace World
/-- **A loader behind the choice by kind, in a task of the first, has waited in this round for the block's rows.** -/
theorem la_waited_in {t : Thread k} (hw : wp t = 4) {i n : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hr : 1445 ≤ W.pc t i ∧ W.pc t i < 1555) (hn : rnd W t i = n + 1) (hk : Posted W t.1 n 0 1) : ∃ m, m + 1 < i ∧ W.pc t m = 1437 ∧ W.pc t (m + 1) = 1438 ∧ rnd W t m = n + 1 := by
  have T := W.way t
  have hK : (lp t).K = 1377 := by rw [la_lp hw]; rfl
  unfold rnd at hn ⊢
  rw [hK] at hn ⊢
  obtain ⟨j1, b1, b2, b3⟩ := T.nth (K := 1377) (n := n) (i := i) (by omega)
  have b2 : W.pc t j1 = 1377 := b2
  have out : ∀ {l : List (Nat × Nat)}, (∀ q, 1445 ≤ q → q < 1555 → within l q = false) → within l (W.st t i).pc = false := fun h => h _ hr.1 hr.2
  have s1 : ∀ q, 1445 ≤ q → q < 1555 → within [(1378, 1431), (5873, 5924)] q = false := fun q h1 h2 => by
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, Bool.and_eq_false_iff, ble_dec, blt_dec, decide_eq_false_iff_not]; omega
  have s2 : ∀ q, 1445 ≤ q → q < 1555 → within [(1434, 1438)] q = false := fun q h1 h2 => by
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_false_iff, ble_dec, blt_dec, decide_eq_false_iff_not]; omega
  obtain ⟨m, c1, c2, c3⟩ := came_by (T.leaves la_ways.1 b1 hi (by rw [show (W.st t j1).pc = 1377 from b2]; simp) (out s1))
  have c3 : W.pc t m = 1430 := c3
  have hne : m ≠ j1 := by rintro rfl; omega
  have hcn : ∀ q, j1 < q → q ≤ i → cnt (W.st t) 1377 q = n + 1 := fun q h1 h2 => by
    have h3 := T.cnt_mono (K := 1377) (show j1 + 1 ≤ q from h1)
    have h4 := T.cnt_mono (K := 1377) h2
    simp only [cnt] at h3
    rw [ite_eq_left (show (W.st t j1).pc = 1377 from b2)] at h3; omega
  have hml : m < (W.runs t).length := by omega
  obtain ⟨n', u, iu, d1, d2⟩ := la_word (p := 1379) (x := 0) (by simp) hml (hp.mono (by omega)) (by omega)
  unfold rnd at d1
  rw [hK, hcn m (by omega) c2.le] at d1
  obtain rfl : n = n' := by omega
  obtain ⟨u', iu', hk⟩ := hk
  have d3 : W.ρ t m 11132 = 1 := d2.eq hk
  have step : ∀ {a}, a < i → ∀ {p q}, W.pc t a = p → Warp.succs p (line p).1 (line p).2 = [q] → W.pc t (a + 1) = q := fun {a} ha {p q} h1 h2 => by
    rcases T.goes (i := a) (by omega) with h | ⟨h, -⟩
    · exact (T.goes_len (i := a + 1) (by omega) h).elim
    · rw [show (W.st t a).pc = p from h1, h2] at h
      exact List.mem_singleton.1 h
  have e1 : W.pc t (m + 1) = 1431 := by
    by_contra h
    have := (took_br hml c3 la_tests.1.1 la_tests.1.2).1 h
    simp only [Term.eval, d3] at this; exact this (by decide)
  have hm1 : m + 1 < i := by
    rcases Nat.lt_or_eq_of_le (show m + 1 ≤ i from c2) with h | h
    · exact h
    · rw [h] at e1; omega
  have e2 : W.pc t (m + 2) = 1432 := step hm1 e1 rfl
  have hm2 : m + 2 < i := by
    rcases Nat.lt_or_eq_of_le (show m + 2 ≤ i from hm1) with h | h
    · exact h
    · rw [h] at e2; omega
  have e3 : W.ρ t (m + 2) 11132 = 1 := by
    rw [keep_ans W (j := m + 1) (by omega) (by decide) (by rw [e1]; decide), keep_ans W hml (by decide) (by rw [c3]; decide)]; exact d3
  have e4 : W.pc t (m + 3) = 1433 := by
    by_contra h
    have := (took_br (j := m + 2) (by omega) e2 la_tests.2.1 la_tests.2.2).1 h
    simp only [Term.eval, e3] at this; exact this (by decide)
  have hm3 : m + 3 < i := by
    rcases Nat.lt_or_eq_of_le (show m + 3 ≤ i from hm2) with h | h
    · exact h
    · rw [h] at e4; omega
  obtain ⟨m', f1, f2, f3⟩ := came_by (T.leaves la_ways.2.1 hm3 hi (by rw [show (W.st t (m + 3)).pc = 1433 from e4]; simp) (out s2))
  have f3 : W.pc t m' = 1437 := f3
  have f4 : W.pc t (m' + 1) = 1438 := step f2 f3 rfl
  refine ⟨m', ?_, f3, f4, hcn m' (by omega) f2.le⟩
  rcases Nat.lt_or_eq_of_le (show m' + 1 ≤ i from f2) with h | h
  · exact h
  · rw [h] at f4; omega

/-- The add of a row at place `p`. -/
def AddOf (W : World k d C) (p : Nat) (u : Thread k) (i : Nat) (a : W.E) : Prop := (W.pc u i = 573 ∨ W.pc u i = 845) ∧ place W u i = p ∧ ∃ y : Access Loc Empty .thread, W.H.ev a = .own u (u, i) 0 (.acc y)

/-- **The loader has heard the add of each row of its block**, and since then has fenced the device's memory. -/
theorem loader_heard {t : Thread k} {i j n b : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (c : W.H.tcgen05 e = false) (hw : wp t = 4) (hr : 1445 ≤ W.pc t i ∧ W.pc t i < 1555) (hn : rnd W t i = n + 1) (hk : Posted W t.1 n 0 1) (hb : Posted W t.1 n 4 b)
    {P p f : Nat} (hs : Seat (rowsOf C (rows k)) P p f) (hpb : p / 240 = b) :
    ∃ (u : Thread k) (iu : Nat) (a g : W.E) (m : Nat), W.AddOf p u iu a ∧ W.H.tcgen05 a = false ∧ W.H.ev g = .own t (t, m) 0 (.fence (.proxy (.sp .global))) ∧ W.H.BasePath a g ∧ W.H.BasePath g e := by
  have TN := told_lanes W
  have hi := ev_lt he
  have hp := past_of he
  obtain ⟨m, m1, m2, m3, m4⟩ := la_waited_in hw hi hp hr hn hk
  have hml : m < (W.runs t).length := by omega
  obtain ⟨u0, iu0, k0⟩ := hk
  obtain ⟨u4, iu4, k4⟩ := hb
  obtain ⟨ex, hex⟩ := k0.word (x' := 1) (by decide)
  obtain ⟨qx, hqx⟩ := k0.word (x' := 2) (by decide)
  obtain ⟨r, k5⟩ := k0.word (x' := 5) (by decide)
  obtain ⟨c1, c2, c3, c4⟩ := post_words ⟨_, _, k0⟩ (by decide) ⟨_, _, hex⟩ ⟨_, _, hqx⟩ ⟨_, _, k4⟩ ⟨_, _, k5⟩
  rw [blocks_sum k C (by omega)] at c3
  have hBO : BlockOf (rowsOf C (rows k)) (p / 240) r := ⟨ex, by omega, qx, c2, by rw [hpb]; exact c3, c4⟩
  have h87 : b ≤ 87 := by have := hs.low TN.each (sum_blk TN.small); omega
  obtain ⟨n1, u1, iu1, a3, a4⟩ := la_word (p := 1380) (x := 4) (by simp) hml (hp.mono (by omega)) (by omega)
  obtain rfl : n = n1 := by omega
  obtain ⟨q, cq, uq, hq⟩ := la_there hml (hp.mono (by omega)) m2 (a4.eq k4) h87
  obtain ⟨-, -, ua, ia, a, ya, d1, d2, d3, d4, -, d5⟩ := rows_heard' TN hq m2 m4 ⟨_, _, k4⟩ ⟨_, _, k5⟩ (hs.row TN.each hBO).1
  -- the fence behind the wait
  have hr1 := List.getElem?_eq_getElem (show m + 1 < (W.runs t).length by omega)
  obtain ⟨g, hg⟩ : ∃ g, W.H.ev g = .own t (t, m + 1) 0 (.fence (.proxy (.sp .global))) := by
    have Nx := W.nx hr1
    have hln : line (W.st t (m + 1)).pc = _ := (congrArg line m3).trans line1438.1
    have hv := Nx.takes (Nx.valid_of hln (told := ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩) (pick := .all) rfl)
    obtain ⟨told, pick, h⟩ := Nx.step_of hln hv
    have hrec : (W.runs t)[m + 1] = ⟨[[.fence (.proxy (.sp .global))]], []⟩ := (Prod.mk.inj (Option.some.inj h)).1.symm
    exact hp (m + 1) m1 ((own_of hr1).2 (by rw [hrec]; rfl) : ownAt W.runs t (m + 1) 0 0 = some _)
  have cq' : W.H.tcgen05 q = false := by simp [Exec.tcgen05, hq]
  have cg : W.H.tcgen05 g = false := by simp [Exec.tcgen05, hg]
  exact ⟨ua, ia, a, g, m + 1, ⟨d1, by rw [d2]; omega, _, d3⟩, d4, hg, d5.trans (path hq hg (.inl (Nat.lt_succ_self m)) cq' cg), path hg he (.inl m1) cg c⟩

/-- **An epilogue behind line 2940 has heard its block's loader at the end of the round's steps.** -/
theorem products_heard {t : Thread k} {i j n : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (c : W.H.tcgen05 e = false) (hw : 8 ≤ wp t) (hr : 2941 ≤ W.pc t i ∧ W.pc t i < 5395) (hn : rnd W t i = n + 1) :
    ∃ (v : Thread k) (iv : Nat) (a : W.E), v.1 = t.1 ∧ W.pc v iv = 1547 ∧ wp v = 4 ∧ rnd W v iv = n + 1 ∧ (∃ j' y', W.H.ev a = .own v (v, iv) j' y') ∧ W.H.tcgen05 a = false ∧ W.H.BasePath a e := by
  have TN := told_all_right W
  have hi := ev_lt he
  have hp := past_of he
  have T := W.way t
  have h1 := T.pot acE hi.le (T.pc_lt hi) (a := 0) (by
    have h2 : 2941 ≤ (W.st t i).pc ∧ (W.st t i).pc < 5395 := hr
    simp only [tab, ble_dec, blt_dec, Bool.cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq]; split_ifs <;> first | rfl | omega)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
  have h2 : rnd W t i = cnt (W.st t) 2918 i := by unfold rnd; rw [epi_lp hw]
  obtain ⟨jq, q, v, k1, k2, k3, k4, -⟩ := epi_there TN he (n := n) (by omega)
  obtain ⟨-, u, iu, a, l1, l2, l3, l4, -, l5, l6, l7, l8, l9⟩ := tfull_heard k4 k2 k3 le_rfl rfl
  have ha : ∃ sm w v', W.H.ev a = .own u (u, iu) 0 (.acc ⟨mb t.1 (205744 + 8 * (n % 2)), .rmw sm (.mb 1 0) w v'⟩) := by
    rcases l7.hit.upd with ⟨-, sm, w, v', h3, -⟩ | ⟨v', h3⟩
    · exact ⟨sm, w, v', h3⟩
    · obtain ⟨j', y', h4⟩ := l7.hit.root; rw [h3] at h4; cases h4
  obtain ⟨sm, w, v', ha⟩ := ha
  have ca : W.H.tcgen05 a = false := by simp [Exec.tcgen05, ha]
  have cq : W.H.tcgen05 q = false := by simp [Exec.tcgen05, k4]
  exact ⟨u, iu, a, l5, l3, l6, l4, ⟨_, _, ha⟩, ca, (l9.base (not_restrictedFence_acc ha) (not_restrictedFence_acc k4)).trans (path k4 he (.inl k1) cq c)⟩

/-- **An epilogue in a task of the first kind has heard them too**, behind its wait for the round's products. -/
theorem first_heard {t : Thread k} {i j n b : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (c : W.H.tcgen05 e = false) (hw : 8 ≤ wp t) (hr : 2941 ≤ W.pc t i ∧ W.pc t i < 5395) (hn : rnd W t i = n + 1) (hk : Posted W t.1 n 0 1) (hb : Posted W t.1 n 4 b)
    {P p f : Nat} (hs : Seat (rowsOf C (rows k)) P p f) (hpb : p / 240 = b) : ∃ (u : Thread k) (iu : Nat) (a : W.E), W.AddOf p u iu a ∧ W.H.tcgen05 a = false ∧ W.H.BasePath a e := by
  obtain ⟨v, iv, a', g1, g2, g3, g4, g5⟩ := products_heard he c hw hr hn
  have ha' : W.H.tcgen05 a' = false := g5.2.1
  obtain ⟨j', y', h1⟩ := g5.1
  obtain ⟨u, iu, a, g, m, d1, d2, -, d3, d4⟩ := loader_heard h1 ha' g3 (by omega) g4 (by rw [g1]; exact hk) (by rw [g1]; exact hb) hs hpb
  exact ⟨u, iu, a, d1, d2, d3.trans (d4.trans g5.2.2)⟩

/-- **And one in a task of the second kind**: its loader has waited for a mark of the first kind's epilogue on this block, which had heard them. -/
theorem second_heard {t : Thread k} {i j n b s : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (c : W.H.tcgen05 e = false) (hw : 8 ≤ wp t) (hr : 2941 ≤ W.pc t i ∧ W.pc t i < 5395) (hn : rnd W t i = n + 1) (hj : Job W t.1 n 2 b s)
    {P p f : Nat} (hs : Seat (rowsOf C (rows k)) P p f) (hpb : p / 240 = b) : ∃ (u : Thread k) (iu : Nat) (a : W.E), W.AddOf p u iu a ∧ W.H.tcgen05 a = false ∧ W.H.BasePath a e := by
  have TN := told_all_right W
  obtain ⟨v, iv, a', g1, g2, g3, g4, ⟨j', y', h1⟩, ha', g5⟩ := products_heard he c hw hr hn
  have hiv := ev_lt h1
  have hpv := past_of h1
  have V := W.way v
  -- the loader's second step of the round
  have hstp : stp W v iv = 16 * rnd W v iv := step_out hiv hpv (by rw [g2]; decide)
  obtain ⟨jq, q, o, sc, z, k1, k2, k3, -, k4, -⟩ := stage_there TN (by omega) h1 (n := 16 * n + 1) (by omega)
  have hjl : jq < (W.runs v).length := by omega
  have k2 : W.pc v jq = 1500 := by
    rw [g3] at k2
    have k2 : W.pc v jq ∈ [1500, 5879, 5889, 5899, 5909, 5919] := k2
    have h5 := V.pot late_none5 hiv.le (V.pc_lt hiv) (a := 0) (by rw [show (W.st v iv).pc = 1547 from g2]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h5
    have key : ∀ K, W.pc v jq = K → 0 < cnt (W.st v) K iv := fun K hK => by
      have h6 := V.cnt_mono (K := K) (show jq + 1 ≤ iv from k1)
      have h7 : cnt (W.st v) K (jq + 1) = cnt (W.st v) K jq + 1 := by simp only [cnt]; rw [ite_eq_left hK]
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at k2
    rcases k2 with h | h | h | h | h | h
    · exact h
    all_goals (have := key _ h; omega)
  obtain ⟨n', m1, m2, m3, -⟩ := step_in (a := 1472) (b := 1501) (v := 123809) (x := 0) hjl (hpv.mono k1.le) (by decide) (by omega) (by omega)
  obtain rfl : n' = n := by omega
  have cq : W.H.tcgen05 q = false := by simp [Exec.tcgen05, k4]
  obtain ⟨c', n'', w, iw, ju, x, yx, p1, p2, -, p4, p5, p6, p7, p8⟩ := slice_heard k4 cq (by omega) m1 (by rw [g1]; exact hj) (r := 0) (by decide)
  -- its mark's task is on this block
  obtain ⟨n3, b3, s3, -, -, -, q1, q2, -⟩ := mark_at TN (ev_lt p7) (past_of p7) p6
  obtain rfl : n3 = n'' := by omega
  obtain rfl : b3 = b := post_pair q2.2.1 p1.2.1 p2
  have cx : W.H.tcgen05 x = false := by
    obtain ⟨i', m, rc, h1, h2, h3⟩ := own_pos p7
    cases h1
    have hv := valid_ev TN p7
    rw [(List.getElem?_eq_some_iff.1 h2).2] at hv
    obtain ⟨l, ys, z', rfl⟩ := red_rec (W.nx h2) hv ((congrArg line p6).trans line4918.1)
    obtain ⟨-, _, _, _, _, -, -, h8⟩ := mark_ev p7 (by rintro rfl; match ju, m, h3 with
      | 0, 0, h3 => simp at h3
      | 0, m + 1, h3 => simp at h3
      | ju + 1, _, h3 => simp at h3) p6
    simp [Exec.tcgen05, h8]
  obtain ⟨u, iu, a, d1, d2, d3⟩ := first_heard p7 cx (by omega) (by omega) p5 q2.1 q2.2.1 hs hpb
  exact ⟨u, iu, a, d1, d2, d3.trans (p8.trans ((path k4 h1 (.inl k1) cq ha').trans g5))⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.second_heard
