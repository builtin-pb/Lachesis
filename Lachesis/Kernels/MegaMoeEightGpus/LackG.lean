import Kernels.MegaMoeEightGpus.LackF

/-! # Whom a wait for a stage lacks: the loaders the matrix unit or the relay, these the loaders -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

/-- Of an arrival's kind: the warp, the branches that its elected lane does not take, the lines, and their table. -/
def fullK : Nat → Nat × List (Nat × Nat × Nat) × List Nat × List (Nat × Nat × Int)
  | 0 => (4, [(1399, 1403, 1419), (1432, 1436, 1443)], [1418], laArr0)
  | 1 => (5, [(1715, 1719, 1757), (1774, 1778, 1818), (1835, 1839, 1879), (1896, 1900, 1940)], [1756, 1817, 1878, 1939, 1738, 1798, 1859, 1920], lbArr1)
  | 2 => (6, [(2523, 2527, 2534), (2550, 2554, 2561), (2577, 2581, 2588), (2604, 2608, 2615)], [2531, 2558, 2585, 2612], reArr2)
  | 3 => (4, [(1399, 1403, 1419), (1432, 1436, 1443)], [1413], laArr3)
  | 4 => (4, [(1399, 1403, 1419), (1432, 1436, 1443)], [1417], laArr4)
  | 5 => (5, [(1715, 1719, 1757), (1774, 1778, 1818), (1835, 1839, 1879), (1896, 1900, 1940)], [1749, 1810, 1871, 1932, 1731, 1791, 1852, 1913], lbArr5)
  | _ => (5, [(1715, 1719, 1757), (1774, 1778, 1818), (1835, 1839, 1879), (1896, 1900, 1940)], [1754, 1815, 1876, 1937, 1736, 1796, 1857, 1918], lbArr6)
def emptyK : Nat → Nat × List (Nat × Nat × Nat) × List Nat × List (Nat × Nat × Int)
  | 0 => (6, [(2186, 2190, 2243), (2248, 2252, 2256), (2261, 2265, 2268), (2285, 2289, 2340), (2345, 2349, 2353), (2358, 2362, 2365)], [2255, 2352], mmArr8)
  | _ => (6, [(2523, 2527, 2534), (2550, 2554, 2561), (2577, 2581, 2588), (2604, 2608, 2615)], [2533, 2560, 2587, 2614], reArr7)
/-- What of such an entry is needed for a warp's role. -/
structure KindOk (r : Nat) (x : Nat × List (Nat × Nat × Nat) × List Nat × List (Nat × Nat × Int)) : Prop where
  tabs : tabX (metOf x.1 r).1 (x.2.1.map (·.2)) x.2.2.2 (vs x.2.2.1 (metOf x.1 r).2.1) = true ∧ overOk (metOf x.1 r).1 0 x.2.2.2 = true
  nodup : x.2.2.1.Nodup
  at_ : ∀ p ∈ x.2.2.1, tab x.2.2.2 p = some 0 ∧ tab (metOf x.1 r).2.2 p = some (-1) ∧ p < 6503
  br : ∀ y ∈ x.2.1, electBr y = true
theorem brs_of {L : List (Nat × Nat × Nat)} (h : (L.all electBr) = true) : ∀ y ∈ L, electBr y = true := List.all_eq_true.1 h
theorem fullK_ok : ∀ j < 7, ∀ r < 2, (j = 2 → r = 1) → KindOk r (fullK j) ∧ (4 ≤ (fullK j).1 ∧ (fullK j).1 ≤ 6) ∧ ((fullK j).1 = 6 ↔ j = 2) ∧ ∀ p ∈ (fullK j).2.2.1, (p, j) ∈ fullL := by
  have la : ([(1399, 1403, 1419), (1432, 1436, 1443)].all electBr) = true := by decide +kernel
  have lb : ([(1715, 1719, 1757), (1774, 1778, 1818), (1835, 1839, 1879), (1896, 1900, 1940)].all electBr) = true := by decide +kernel
  have re : ([(2523, 2527, 2534), (2550, 2554, 2561), (2577, 2581, 2588), (2604, 2608, 2615)].all electBr) = true := by decide +kernel
  intro j hj r hr h2
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  all_goals interval_cases j
  all_goals first | exact absurd (h2 rfl) (by decide) | skip
  exacts [⟨⟨laArr0_ok, by decide, by decide, brs_of la⟩, by decide, by decide, by decide⟩, ⟨⟨lbArr1_ok, by decide, by decide, brs_of lb⟩, by decide, by decide, by decide⟩, ⟨⟨laArr3_ok, by decide, by decide, brs_of la⟩, by decide, by decide, by decide⟩, ⟨⟨laArr4_ok, by decide, by decide, brs_of la⟩, by decide, by decide, by decide⟩,
    ⟨⟨lbArr5_ok, by decide, by decide, brs_of lb⟩, by decide, by decide, by decide⟩, ⟨⟨lbArr6_ok, by decide, by decide, brs_of lb⟩, by decide, by decide, by decide⟩,
    ⟨⟨laArr0_ok, by decide, by decide, brs_of la⟩, by decide, by decide, by decide⟩, ⟨⟨lbArr1_ok, by decide, by decide, brs_of lb⟩, by decide, by decide, by decide⟩, ⟨⟨reArr2_ok, by decide, by decide, brs_of re⟩, by decide, by decide, by decide⟩, ⟨⟨laArr3_ok, by decide, by decide, brs_of la⟩, by decide, by decide, by decide⟩, ⟨⟨laArr4_ok, by decide, by decide, brs_of la⟩, by decide, by decide, by decide⟩,
    ⟨⟨lbArr5_ok, by decide, by decide, brs_of lb⟩, by decide, by decide, by decide⟩, ⟨⟨lbArr6_ok, by decide, by decide, brs_of lb⟩, by decide, by decide, by decide⟩]
theorem emptyK_ok : ∀ j < 2, KindOk j (emptyK j) ∧ (emptyK j).1 = 6 ∧ ∀ p ∈ (emptyK j).2.2.1, (p, j) ∈ emptyL := by
  have mm : ([(2186, 2190, 2243), (2248, 2252, 2256), (2261, 2265, 2268), (2285, 2289, 2340), (2345, 2349, 2353), (2358, 2362, 2365)].all electBr) = true := by decide +kernel
  have re : ([(2523, 2527, 2534), (2550, 2554, 2561), (2577, 2581, 2588), (2604, 2608, 2615)].all electBr) = true := by decide +kernel
  intro j hj
  interval_cases j
  exacts [⟨⟨mmArr8_ok, by decide, by decide, brs_of mm⟩, by decide, by decide⟩, ⟨⟨reArr7_ok, by decide, by decide, brs_of re⟩, by decide, by decide⟩]

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j n g : Nat} {a : Access Loc Empty .thread}

namespace World
/-- **The work of step `g` of one kind**, by warp `x.1` of block `c`, in a round that has a task: it is done, or a lane of the warp rests before the end of the step. -/
theorem kind_made (S : W.Stuck) {c c0 y : Nat} {x : Nat × List (Nat × Nat × Nat) × List Nat × List (Nat × Nat × Int)} (hx : KindOk (c % 2) x) (hw : 4 ≤ x.1 ∧ x.1 ≤ 6) (hc : c < 148) (hcc : ld c0 = ld c) (hn : W.Posted c0 n 0 y) (hy : y ≠ 0) (hg : g < begins W c0 (n + 1)) :
    (∃ (u : Thread k) (i : Nat), u.1.val = c ∧ wp u = x.1 ∧ i < (W.runs u).length ∧ W.Past u (i + 1) ∧ W.pc u i ∈ x.2.2.1 ∧ stp W u i = g + 1) ∨ ∃ v i, v.1.val = c ∧ wp v = x.1 ∧ W.Real v i ∧ W.InLoop v i ∧ stp W v i ≤ g := by
  obtain ⟨t0, h1, h2, -⟩ := W.thread c x.1 0 hc (by omega) (by decide)
  obtain ⟨u, hm, hu⟩ := first_there W t0
  have e1 : u.1.val = c := hm.1 ▸ h1
  have e2 : wp u = x.1 := hm.2 ▸ h2
  have e3 : rk u = c % 2 := by unfold rk; rw [e1]
  have hg' : g < begins W u.1 (n + 1) := lt_of_lt_of_le hg (begins_le S.tot.toSums hn (hcc.trans (by rw [e1]))).2
  rcases made S (u := u) (by rw [e2]; exact hw) (X := x.2.1.map (·.2)) (Ls := x.2.2.1) (l := x.2.2.2) (by rw [e2, e3]; exact hx.tabs) hx.nodup (by rw [e2, e3]; exact hx.at_) (shun_first hu hx.br) (hcc.trans (by rw [e1])) hn hy hg' with ⟨i, h3, h4, h5, h6⟩ | ⟨v, i, h3, h4, h5, h6⟩
  · exact .inl ⟨u, i, e1, e2, h3, h4, h5, h6⟩
  · exact .inr ⟨v, i, h3.1 ▸ e1, h3.2 ▸ e2, h4, h5, h6⟩

/-- **A stage is full** when both loaders have done the step, and, in the pair's first block, the relay. -/
theorem stage_full (S : W.Stuck) {c c0 y : Nat} (hc : c < 148) (hcc : ld c0 = ld c) (hn : W.Posted c0 n 0 y) (hy : y ≠ 0) (hg : g < begins W c0 (n + 1)) (h : ¬(stageP W).Filled ⟨true, c, g % 6⟩ (g / 6)) :
    ∃ v i, W.Real v i ∧ W.InLoop v i ∧ stp W v i ≤ g ∧ ld v.1 = ld c ∧ (wp v = 4 ∨ wp v = 5 ∨ c % 2 = 0 ∧ wp v = 6 ∧ rk v = 1) := by
  by_contra hcon
  push Not at hcon
  refine h fun p hp => ?_
  obtain ⟨j, hj, h2, rfl⟩ : ∃ j < 7, (j = 2 → c % 2 = 0) ∧ p = (if c % 2 = 0 ∨ j < 2 then j else j - 1) := by
    simp only [stageP, ite_true] at hp
    by_cases h0 : c % 2 = 0
    · rw [ite_eq_left h0] at hp
      exact ⟨p, hp, fun _ => h0, by rw [ite_eq_left (.inl h0)]⟩
    · rw [ite_eq_right h0] at hp
      have hp : p < 6 := hp
      by_cases h1 : p < 2
      · exact ⟨p, by omega, fun h => by omega, by rw [ite_eq_left (.inr h1)]⟩
      · exact ⟨p + 1, by omega, fun h => by omega, by rw [ite_eq_right (by omega)]; rfl⟩
  -- the block whose warp it is
  obtain ⟨cu, hcu⟩ : ∃ cu, cu = if j = 2 then c + 1 else c := ⟨_, rfl⟩
  have hcu8 : cu < 148 ∧ ld cu = ld c ∧ (j = 2 → cu % 2 = 1) := by
    rw [hcu]; split
    · rename_i hj2; have := h2 hj2; unfold ld; omega
    · rename_i hj2; exact ⟨hc, rfl, fun h => absurd h hj2⟩
  obtain ⟨k1, k2, k3, k4⟩ := fullK_ok j hj (cu % 2) (Nat.mod_lt _ (by decide)) hcu8.2.2
  rcases kind_made S k1 k2 hcu8.1 (hcc.trans hcu8.2.1.symm) hn hy hg with ⟨u, i, g1, g2, g3, g4, g5, g6⟩ | ⟨v, i, g1, g2, g3, g4, g5⟩
  · refine full_arr S g3 g4 (k4 _ g5) g6 ?_
    rw [g1, hcu]
    split
    · rename_i hj2; have := h2 hj2; unfold ld; omega
    · rfl
  · obtain ⟨n4, n5, n6⟩ := hcon v i g3 g4 g5 (by rw [g1]; exact hcu8.2.1)
    have h6 : (fullK j).1 = 6 := by omega
    have hj2 := k3.1 h6
    exact absurd (by unfold rk; rw [g1]; exact hcu8.2.2 hj2) (n6 (h2 hj2) (g2.trans h6))

/-- **A stage is empty** when the matrix unit has done the step, and, in the pair's second block, the relay. -/
theorem stage_empty (S : W.Stuck) {c c0 y : Nat} (hc : c < 148) (hcc : ld c0 = ld c) (hn : W.Posted c0 n 0 y) (hy : y ≠ 0) (hg : g < begins W c0 (n + 1)) (h : ¬(stageP W).Filled ⟨false, c, g % 6⟩ (g / 6)) :
    ∃ v i, W.Real v i ∧ W.InLoop v i ∧ stp W v i ≤ g ∧ ld v.1 = ld c ∧ wp v = 6 := by
  by_contra hcon
  push Not at hcon
  refine h fun j hp => ?_
  have hj : j < 2 ∧ (j = 1 → c % 2 = 1) := by
    simp only [stageP, Bool.false_eq_true, ite_false] at hp
    by_cases h0 : c % 2 = 0
    · rw [ite_eq_left h0] at hp; have hp : j < 1 := hp; omega
    · rw [ite_eq_right h0] at hp; have hp : j < 2 := hp; omega
  obtain ⟨cu, hcu⟩ : ∃ cu, cu = if j = 0 then ld c else c := ⟨_, rfl⟩
  have hcu8 : cu < 148 ∧ ld cu = ld c ∧ cu % 2 = j := by
    rw [hcu]; split
    · rename_i hj2; unfold ld; omega
    · rename_i hj2; exact ⟨hc, rfl, by have := hj.2; omega⟩
  obtain ⟨k1, k2, k4⟩ := emptyK_ok j hj.1
  rcases kind_made S (by rw [hcu8.2.2]; exact k1) (by rw [k2]; decide) hcu8.1 (hcc.trans hcu8.2.1.symm) hn hy hg with ⟨u, i, g1, g2, g3, g4, g5, g6⟩ | ⟨v, i, g1, g2, g3, g4, g5⟩
  · refine empty_arr S g3 g4 (k4 _ g5) g6 ?_
    split
    · rw [g1]; exact hcu8.2.1
    · rename_i hj2; rw [g1, hcu, ite_eq_right hj2]
  · exact absurd (g2.trans k2) (hcon v i g3 g4 g5 (by rw [g1]; exact hcu8.2.1))

/-! ## The waits -/
/-- **A loader waits for an empty stage**: the matrix unit or the relay is not through its step six before. -/
theorem lack_empty (S : W.Stuck) (h : W.Rests t i) (hw : wp t = 4 ∨ wp t = 5) (hpc : W.pc t i ∈ stLs (wp t) (rk t)) :
    ∃ u iu, W.Real u iu ∧ W.InLoop u iu ∧ wp u = 6 ∧ ld u.1 = ld t.1 ∧ stp W u iu + 6 ≤ stp W t i := by
  have TN := S.tot.toSums
  have hw' : 4 ≤ wp t ∧ wp t ≤ 6 := by omega
  obtain ⟨j, a, hh, hno⟩ := id h
  have hd : decide (wp t = 6) = false := by simp; omega
  have hlap : lapW (wp t) (stp W t i) = stp W t i / 6 := by unfold lapW; rw [ite_eq_right (by omega)]
  have h1 := halt_stage S.toStopped TN hh hno hw' hpc
  rw [hd, hlap] at h1
  rcases h1 with ⟨m, h1, h2⟩ | h1
  · -- the lap before
    have e1 : (stp W t i - 6) % 6 = stp W t i % 6 ∧ (stp W t i - 6) / 6 = m ∧ 6 ≤ stp W t i := by omega
    rw [← e1.1, ← e1.2.1] at h2
    obtain ⟨n, y, g1, g2, g3, g4⟩ := at_stage S.toStopped hw' hh.lt hh.past hpc
    obtain ⟨n', y', g5, g6, g7⟩ : ∃ n' y', W.Posted t.1 n' 0 y' ∧ y' ≠ 0 ∧ stp W t i - 6 < begins W t.1 (n' + 1) := by
      rcases g4 with ⟨g4, g5⟩ | ⟨-, -, g5⟩
      · exact ⟨n, y, g2, g4, by omega⟩
      · cases n with
        | zero => simp only [begins, stepsTo] at g5; omega
        | succ n =>
          obtain ⟨kd, _, _, g6, g7⟩ := posted_down TN g2 (Nat.lt_succ_self n) (c' := t.1) rfl
          exact ⟨n, kd, g7.1, g6, by omega⟩
    obtain ⟨v, iv, k1, k2, k3, k4, k5⟩ := stage_empty S (W.set.cta t) rfl g5 g6 g7 h2
    exact ⟨v, iv, k1, k2, k5, k4, by omega⟩
  · -- the lap itself
    exfalso
    obtain ⟨a1, ha1⟩ : ∃ a, (stageP W).arr ⟨false, t.1, stp W t i % 6⟩ (stp W t i / 6) (t.1.val % 2) a := by
      refine h1 _ ?_
      simp only [stageP, Bool.false_eq_true, ite_false]
      split <;> simp [Mode.slots] <;> omega
    obtain ⟨-, q, hq, -⟩ := empty_after TN ha1
    rw [show (if t.1.val % 2 = 0 then ld t.1.val else t.1.val) = t.1.val by split <;> [(unfold ld; omega); rfl]] at hq
    obtain ⟨-, t', i', g', o, sc, v, b1, b2, b3, b4, b5, ⟨b6, b7⟩, b8⟩ := wait_full.1 hq
    rw [b6] at b3
    have hj2 : (if wp t = 4 then 0 else 1) ≠ 2 := by split <;> decide
    obtain ⟨u, iu, x, a2, i0, c1, c2, c3, c4, c5, c6, -⟩ := full_heard TN b8 b6 b3 b4 le_rfl rfl (j := if wp t = 4 then 0 else 1) (by split <;> decide) (fun h => absurd h hj2)
    rw [ite_eq_right hj2] at c5 c6
    have hm : Mate u t := ⟨by rw [c5]; exact Fin.ext b2, by rw [c6]; rcases hw with h | h <;> simp [h]⟩
    have := h.behind hw' hpc hm (List.mem_append_left _ c3) c1 c2
    omega

/-- **The relay, or the matrix unit, waits for a full stage**: a loader of its block is not through the step, or, for the first block's, the relay. -/
theorem lack_full (S : W.Stuck) (h : W.Rests t i) (hw : wp t = 6) (hpc : W.pc t i ∈ stLs (wp t) (rk t)) :
    ∃ u iu, W.Real u iu ∧ W.InLoop u iu ∧ (wp u = 4 ∨ wp u = 5 ∨ rk t = 0 ∧ wp u = 6 ∧ rk u = 1) ∧ ld u.1 = ld t.1 ∧ stp W u iu ≤ stp W t i := by
  have TN := S.tot.toSums
  have hw' : 4 ≤ wp t ∧ wp t ≤ 6 := by omega
  obtain ⟨j, a, hh, hno⟩ := id h
  have hd : decide (wp t = 6) = true := by simp; omega
  have hlap : lapW (wp t) (stp W t i) = stp W t i / 6 + 1 := by unfold lapW; rw [ite_eq_left hw]
  have h1 := halt_stage S.toStopped TN hh hno hw' hpc
  rw [hd, hlap] at h1
  rcases h1 with ⟨m, h1, h2⟩ | h1
  · obtain rfl : m = stp W t i / 6 := by omega
    obtain ⟨n, y, g1, g2, g3, g4⟩ := at_stage S.toStopped hw' hh.lt hh.past hpc
    obtain ⟨g4, g5⟩ := g4.resolve_right fun h => by omega
    obtain ⟨v, iv, k1, k2, k3, k4, k5⟩ := stage_full S (W.set.cta t) rfl g2 g4 g5 h2
    exact ⟨v, iv, k1, k2, k5, k4, k3⟩
  · exfalso
    obtain ⟨a1, ha1⟩ := h1 0 (by simp only [stageP, ite_true]; split <;> simp [Mode.slots])
    rcases full_after TN ha1 with ⟨⟨q, hq, -⟩, -⟩ | ⟨-, h2, -⟩
    swap
    · cases h2
    obtain ⟨-, t', i', g', o, sc, v, b1, b2, b3, b4, b5, ⟨b6, b7⟩, b8⟩ := wait_empty.1 hq
    obtain ⟨⟨u, iu, a2, i0, c1, c2, c3, c4, c5, c6, c7, -⟩, c8⟩ := empty_heard TN b8 b6 b3 b4 (g' := stp W t i) (by omega) (by omega)
    have hr' : rk t' = rk t := by unfold rk; rw [b2]
    have hld : ld t'.1 = ld t.1 := by rw [b2]
    rcases (show rk t = 0 ∨ rk t = 1 by have := rk_lt t; omega) with h0 | h0
    · have hm : Mate u t := ⟨block_eq (by rw [c5, h0]) (by rw [c6, hld]), by rw [c7, hw]⟩
      have hx : (W.pc u iu, 0) ∈ fullL ++ emptyL := by rcases c3 with h | h <;> rw [h] <;> decide
      have := h.behind hw' hpc hm hx c1 c2
      omega
    · obtain ⟨u, iu, a2, d1, d2, d3, d4, d5, d6, -⟩ := c8 (by rw [hr', h0])
      have hm : Mate u t := ⟨by rw [d5]; exact Fin.ext b2, by rw [d6, hw]⟩
      have := h.behind hw' hpc hm (List.mem_append_right _ ((by decide : ∀ p ∈ [2533, 2560, 2587, 2614], (p, 1) ∈ emptyL) _ d3)) d1 d2
      omega
end World
end Lachesis.MegaMoeEightGpus
