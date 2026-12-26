import Kernels.MegaMoe.LackR2

/-! # The rounds that a stopped run has done -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem roundT : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1174, 0), (1367, 1378, 0), (1378, 1549, 1), (1549, 1555, 0)]) [(1377, 1), (1548, -1)] q = true := tab_ok (by decide +kernel)
theorem done_dom : domOk 1537 [(1538, 1548)] = true ∧ (match cutOf 1548 with | some _ => predT 1548 | none => [1547]).all (within [(1538, 1548)]) = true ∧ together 1548 = true := by decide +kernel
theorem last_dom : domOk 2312 [(2313, 2319)] = true ∧ ((cutOf 2319).isSome ∧ predT 2319 = [2308, 2316, 2318]) ∧ (∃ r t, line 2308 = (some (r, true), .bra 2319) ∧ look (bankAt 2308) r = some t ∧ usesOnly [16700, 132001, 132002] t = true ∧ t.eval (mmT.σ 14) = 0) := by
  refine ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩, 1776, _, by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
theorem within_one {a b q : Nat} : within [(a, b)] q = true ↔ a ≤ q ∧ q < b := by
  simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]
/-- A line's visit goes back to the last of a line that all ways to it pass. -/
theorem back_dom {t : Thread k} {E B I : Nat} (h1 : domOk E [(E + 1, B)] = true) (h2 : (match cutOf B with | some _ => predT B | none => [B - 1]).all (within [(E + 1, B)]) = true) (hI : I < (W.runs t).length) (hpc : W.pc t I = B) (h0 : 0 < B) :
    ∃ j < I, W.pc t j = E ∧ ∀ m, j < m → m < I → E < W.pc t m ∧ W.pc t m < B := by
  have T := W.way t
  obtain ⟨I, rfl⟩ : ∃ I', I = I' + 1 := by
    cases I with
    | zero => have := T.pc0.symm.trans hpc; omega
    | succ m => exact ⟨m, rfl⟩
  have hpc : (W.st t (I + 1)).pc = B := hpc
  have h3 := List.all_eq_true.1 h2 _ (hpc ▸ (T.came (i := I) (by omega) (T.pc_lt hI)).2)
  obtain ⟨j, j1, j2, j3⟩ := T.since_dom h1 (i := I) (by omega) h3 (T.pc_lt (by omega))
  exact ⟨j, by omega, j2, fun m g1 g2 => within_one.1 (j3 m g1 (by omega))⟩

/-- **A tokens' loader whose lanes have all passed the barrier of round `n`** has arrived there at the round's accumulator. -/
theorem round_done {t : Thread k} {n : Nat} (H : ∀ u, Mate t u → ∃ F ≤ (W.runs u).length, W.Past u F ∧ n < cnt (W.st u) 1548 F) :
    ∃ u i, Mate t u ∧ i < (W.runs u).length ∧ W.Past u (i + 1) ∧ W.pc u i = 1547 ∧ cnt (W.st u) 1377 i = n + 1 := by
  obtain ⟨d1, d2, d3⟩ := done_dom
  obtain ⟨F, hF, hpF, hc⟩ := H t ⟨rfl, rfl⟩
  obtain ⟨I, h1, h2, h3⟩ := (W.way t).nth hc
  obtain ⟨j, h4, h5, h6⟩ := back_dom d1 d2 (show I < (W.runs t).length by omega) h2 (by decide)
  have h7 : cnt (W.st t) 1548 j = n := by
    rw [← h3]; refine (cnt_same h4.le fun m g1 g2 => ?_).symm
    rcases Nat.lt_or_eq_of_le g1 with g3 | g3
    · have := h6 m g3 g2; change W.pc t m ≠ _; omega
    · rw [← g3, show (W.st t j).pc = 1537 from h5]; decide
  have vis : ∀ u i0, Mate t u → W.pc u i0 = 1537 → Tog (W.st t) (W.st u) (W.ρ t) (W.ρ u) j i0 → ∃ I, i0 < I ∧ I < (W.runs u).length ∧ W.Past u I ∧ W.pc u I = 1548 ∧ cnt (W.st u) 1548 I = n := fun u i0 hm hE hT => by
    obtain ⟨F', hF', hpF', hc'⟩ := H u hm
    obtain ⟨I', g1, g2, g3⟩ := (W.way u).nth hc'
    have g4 := hT.cnt 1548 d3
    refine ⟨I', ?_, by omega, hpF'.mono g1.le, g2, g3⟩
    rcases Nat.lt_trichotomy i0 I' with h | h | h
    · exact h
    · subst h; exact absurd (hE.symm.trans g2) (by decide)
    · have := (W.way u).cnt_mono (K := 1548) (show I' + 1 ≤ i0 from h)
      simp only [cnt] at this; rw [ite_eq_left g2] at this; omega
  obtain ⟨u, i0, hm, hT, c1⟩ := elect_goes (E := 1537) (p := 1547) (B := 1548) (List.mem_append_right _ (.head _)) (show j + 1 < (W.runs t).length by omega) (hpF.mono (by omega)) h5 fun u i0 hm h1 h2 h3 h4 => by
    obtain ⟨I, e1, e2, e3, e4, -⟩ := vis u i0 hm h3 h4
    exact ⟨I, e1, e2, e3, by rw [e4]; decide⟩
  obtain ⟨I', d1, d2, d3', d4, d5⟩ := vis u i0 hm (c1 0 (by decide)).2.2 hT
  obtain ⟨e1, e2, e3⟩ := c1 10 (by decide)
  refine ⟨u, i0 + 10, hm, e1, e2, e3, ?_⟩
  have e4 : i0 + 10 < I' := by
    by_contra hn
    have := (c1 (I' - i0) (by omega)).2.2
    rw [show i0 + (I' - i0) = I' by omega, d4] at this; omega
  have e5 := (W.way u).cnt_mono (K := 1548) e4.le
  have e6 := (W.way u).cnt_mono (K := 1548) (show i0 ≤ i0 + 10 by omega)
  have e7 := hT.cnt 1548 d3
  have e8 := (W.way u).pot roundT e1.le ((W.way u).pc_lt e1) (a := 1) (by rw [show (W.st u (i0 + 10)).pc = 1547 from e3]; rfl)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e8
  omega

theorem last_bar {t : Thread k} (hw : wp t = 6 ∧ rk t = 0) {i n : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i ∈ baLs 6 0) (hs : stp W t i = 16 * n + 16) : W.pc t i = 2319 ∧ rnd W t i = n + 1 ∧ ∃ j < i, W.pc t j = 2312 ∧ ∀ m, j < m → m < i → 2312 < W.pc t m ∧ W.pc t m < 2319 := by
  have T := W.way t
  have hw' : 4 ≤ wp t ∧ wp t ≤ 6 := by omega
  have hwalk : walkOf (wp t) (rk t) = mmT := by rw [hw.1, hw.2]; rfl
  have hpc : W.pc t i = 2222 ∨ W.pc t i = 2319 := by simpa [baLs] using hpc
  rcases hpc with h | h
  · exfalso
    obtain ⟨J, ⟨x, h1, -, rfl⟩, h2⟩ := stands (s := .by_ [132001, 132002] twos 1) hw' hi hp (by rw [hwalk, h]; rfl)
    simp only [twos, List.mem_cons, List.not_mem_nil, or_false] at h1
    omega
  obtain ⟨J, ⟨x, h1, -, rfl⟩, h2⟩ := stands (s := .by_ [132001, 132002] twos 2) hw' hi hp (by rw [hwalk, h]; rfl)
  have hx : x = 14 ∧ rnd W t i = n + 1 := by
    simp only [twos, List.mem_cons, List.not_mem_nil, or_false] at h1
    omega
  obtain ⟨d1, d2, r, tm, d3, d4, d5, d6⟩ := last_dom
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := by
    cases i with
    | zero => have := T.pc0.symm.trans h; omega
    | succ m => exact ⟨m, rfl⟩
  have hi' : i < (W.runs t).length := by omega
  have h3 := came_from W hi' h (by decide) d2.1
  rw [d2.2] at h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
  have h3 : W.pc t i = 2316 ∨ W.pc t i = 2318 := by
    refine h3.resolve_left fun h4 => ?_
    have h4 : W.pc t i = 2308 := h4
    have h5 := (took_br hi' h4 d3 d4).1 (by rw [h]; decide)
    obtain ⟨J, ⟨x', h6, h7, rfl⟩, h8⟩ := stands (s := .by_ [132001, 132002] twos 2) hw' hi' (hp.mono (Nat.le_succ i)) (by rw [hwalk, h4]; rfl)
    have e1 : stp W t (i + 1) = stp W t i := by
      show cntL _ _ _ = _
      rw [cntL, ite_eq_right (by rw [show (W.st t i).pc = 2308 from h4, hw.1, hw.2]; decide)]; rfl
    have e2 : rnd W t (i + 1) = rnd W t i := by
      have : (lp t).K = 2066 := by unfold lp; rw [hw.1, hw.2]; rfl
      unfold rnd; rw [this, cnt, ite_eq_right (by rw [show (W.st t i).pc = 2308 from h4]; decide)]; rfl
    obtain rfl : x' = 14 := by omega
    refine h5 (Eq.trans (uses_eval (σ := mmT.σ 14) (fun q hq => ?_) d5) d6)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact count_known (p0 := 2068) (p1 := 2075) (x := 7) (j := 0) (b := 2070) (r := 1592) (H := 2076) (A := mmT) (.tail _ (.tail _ (.head _))) hi'.le (hp.mono (Nat.le_succ i)) (by rw [h4]; decide)
    · exact h7 _ (.head _)
    · exact h7 _ (.tail _ (.head _))
  obtain ⟨j, j1, j2, j3⟩ := T.since_dom d1 hi'.le (by rcases h3 with h3 | h3 <;> rw [show (W.st t i).pc = _ from h3] <;> decide) (T.pc_lt hi')
  exact ⟨h, hx.2, j, by omega, j2, fun m g1 g2 => within_one.1 (j3 m g1 (by omega))⟩

/-- **A matrix unit whose lanes have all passed the barrier of the last step of round `n`** has signalled that the round's work is done. -/
theorem last_done {t : Thread k} (hw : wp t = 6 ∧ rk t = 0) {n : Nat} (H : ∀ u, Mate t u → ∃ F ≤ (W.runs u).length, W.Past u F ∧ 16 * n + 15 < cntL (baLs (wp t) (rk t)) (W.st u) F) :
    ∃ u i, Mate t u ∧ i < (W.runs u).length ∧ W.Past u (i + 1) ∧ W.pc u i = 2318 ∧ rnd W u i = n + 1 := by
  have hw' : 4 ≤ wp t ∧ wp t ≤ 6 := by omega
  -- what a mate's visit of the round's last barrier is
  have vis : ∀ u, Mate t u → ∃ I j, I < (W.runs u).length ∧ W.Past u I ∧ W.pc u I = 2319 ∧ j < I ∧ W.pc u j = 2312 ∧ rnd W u I = n + 1 ∧ (∀ m, j < m → m < I → 2312 < W.pc u m ∧ W.pc u m < 2319) ∧ cntL (baLs (wp t) (rk t)) (W.st u) I = 16 * n + 15 := fun u hm => by
    have hr : rk u = rk t := by unfold rk; rw [hm.1]
    obtain ⟨F, hF, hpF, hc⟩ := H u hm
    have hwu : wp u = 6 ∧ rk u = 0 := by rw [← hm.2, hr]; exact hw
    rw [hm.2, ← hr] at hc
    obtain ⟨I, j', E, p, B, a1, a2, -, -, a5, a6, -, -, a9, -, a11, -⟩ := ba_visit (by omega) hF hc
    obtain ⟨b1, b2, j, b3, b4, b5⟩ := last_bar hwu (show I < (W.runs u).length by omega) (hpF.mono a1.le) (by rw [a6, ← hwu.1, ← hwu.2]; exact a5) (a11 I a2.le le_rfl).1
    exact ⟨I, j, by omega, hpF.mono a1.le, b1, b3, b4, b2, b5, by rw [hm.2, ← hr]; exact a9⟩
  obtain ⟨I, j, a1, a2, a3, a4, a5, a6, a7, a8⟩ := vis t ⟨rfl, rfl⟩
  have flat : ∀ {u : Thread k} {I j : Nat}, Mate t u → j < I → W.pc u j = 2312 → (∀ m, j < m → m < I → 2312 < W.pc u m ∧ W.pc u m < 2319) → cntL (baLs (wp t) (rk t)) (W.st u) I = cntL (baLs (wp t) (rk t)) (W.st u) j := fun {u I j} hm g1 g2 g3 => by
    refine cntL_same g1.le fun m h1 h2 => ?_
    rw [hw.1, hw.2]
    have : 2312 ≤ W.pc u m ∧ W.pc u m < 2319 := by
      rcases Nat.lt_or_eq_of_le h1 with h3 | h3
      · have := g3 m h3 h2; omega
      · rw [← h3, g2]; decide
    intro h4
    have h4 : W.pc u m = 2222 ∨ W.pc u m = 2319 := by simpa [baLs] using h4
    omega
  have vis2 : ∀ u i0, Mate t u → W.pc u i0 = 2312 → Tog (W.st t) (W.st u) (W.ρ t) (W.ρ u) j i0 → ∃ I, i0 < I ∧ I < (W.runs u).length ∧ W.Past u I ∧ W.pc u I = 2319 ∧ rnd W u I = n + 1 ∧ cntL (baLs (wp t) (rk t)) (W.st u) I = 16 * n + 15 ∧ cntL (baLs (wp t) (rk t)) (W.st u) i0 = 16 * n + 15 := fun u i0 hm hE hT => by
    obtain ⟨I', j', b1, b2, b3, b4, b5, b6, b7, b8⟩ := vis u hm
    have h1 := (cntL_mate hw' hT).2
    rw [← flat ⟨rfl, rfl⟩ a4 a5 a7, a8] at h1
    refine ⟨I', ?_, b1, b2, b3, b6, b8, h1.symm⟩
    rcases Nat.lt_trichotomy i0 I' with h | h | h
    · exact h
    · subst h; exact absurd (hE.symm.trans b3) (by decide)
    · have := cntL_mono (L := baLs (wp t) (rk t)) (st := W.st u) (show I' + 1 ≤ i0 from h)
      rw [cntL, ite_eq_left (by rw [show (W.st u I').pc = 2319 from b3, hw.1, hw.2]; decide)] at this; omega
  obtain ⟨u, i0, hm, hT, c1⟩ := elect_goes (E := 2312) (p := 2318) (B := 2319) (List.mem_append_right _ (.tail _ (.head _))) (show j + 1 < (W.runs t).length by omega) (a2.mono (by omega)) a5 fun u i0 hm h1 h2 h3 h4 => by
    obtain ⟨I, e1, e2, e3, e4, -⟩ := vis2 u i0 hm h3 h4
    exact ⟨I, e1, e2, e3, by rw [e4]; decide⟩
  obtain ⟨I', d1, d2, d3, d4, d5, d6, d7⟩ := vis2 u i0 hm (c1 0 (by decide)).2.2 hT
  obtain ⟨e1, e2, e3⟩ := c1 6 (by decide)
  refine ⟨u, i0 + 6, hm, e1, e2, e3, ?_⟩
  have e4 : i0 + 6 < I' := by
    by_contra hn
    have := (c1 (I' - i0) (by omega)).2.2
    rw [show i0 + (I' - i0) = I' by omega, d4] at this; omega
  have hr : rk u = rk t := by unfold rk; rw [hm.1]
  have hwu : wp u = 6 ∧ rk u = 0 := by rw [← hm.2, hr]; exact hw
  obtain ⟨J, ⟨x, h1, -, rfl⟩, h2⟩ := stands (s := .by_ [132001, 132002] [14] 2) (by omega) e1 (e2.mono (Nat.le_succ _)) (by rw [hwu.1, hwu.2, show walkOf 6 0 = mmT from rfl, e3]; rfl)
  have h3 := ba_at (W := W) (t := u) (by omega) e1 (a := 1) (by rw [e3, hwu.1, hwu.2]; decide)
  rw [← hm.2, hr] at h3
  have h4 := cntL_mono (L := baLs (wp t) (rk t)) (st := W.st u) e4.le
  have h5 := cntL_mono (L := baLs (wp t) (rk t)) (st := W.st u) (show i0 ≤ i0 + 6 by omega)
  rw [List.mem_singleton] at h1
  omega
end World
end Lachesis.MegaMoe
