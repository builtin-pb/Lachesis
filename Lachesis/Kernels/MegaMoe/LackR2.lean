import Kernels.MegaMoe.LackR1
import Kernels.MegaMoe.OwnCross

/-! # The steps that a stopped run has done

A warp of which all lanes have come through a step's last barrier has done the step: the lane elected has been at each line of the step's work. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The barriers behind the steps' work. -/
def baLs (w r : Nat) : List Nat := bif Nat.beq w 4 then [1524] else bif Nat.beq w 5 then [1785, 1825, 1865, 1905] else bif Nat.beq r 0 then [2222, 2319] else [2488, 2515, 2542, 2569]
/-- A step's barrier follows its wait. -/
def baT (w r : Nat) : List (Nat × Nat × Int) := bif Nat.beq w 4 then [(0, 248, 0), (1170, 1174, 0), (1367, 1501, 0), (1501, 1525, 1), (1525, 1555, 0)]
  else bif Nat.beq w 5 then [(0, 248, 0), (1170, 1176, 0), (1177, 1184, 0), (1555, 1760, 0), (1760, 1786, 1), (1786, 1799, 0), (1799, 1826, 1), (1826, 1839, 0), (1839, 1866, 1), (1866, 1879, 0), (1879, 1906, 1), (1906, 1917, 0)]
  else bif Nat.beq r 0 then [(0, 248, 0), (1170, 1172, 0), (1184, 1186, 0), (1921, 1923, 0), (1928, 2136, 0), (2136, 2223, 1), (2223, 2235, 0), (2235, 2320, 1), (2320, 2331, 0)]
  else [(0, 248, 0), (1170, 1172, 0), (1184, 1186, 0), (1921, 1928, 0), (2348, 2474, 0), (2474, 2489, 1), (2489, 2501, 0), (2501, 2516, 1), (2516, 2528, 0), (2528, 2543, 1), (2543, 2555, 0), (2555, 2570, 1), (2570, 2580, 0)]
def baW (w r : Nat) : List (Nat × Int) := (stLs w r).map (·, 1) ++ (baLs w r).map (·, -1)
def baOk (w r : Nat) : Bool := ((baT w r).map fun (a, b, _) => (a, b)).all fun (a, b) => (List.range (b - a)).all fun j => potOk (tab (baT w r)) (baW w r) (a + j)
theorem ba4 : baOk 4 0 = true := by decide +kernel
theorem ba5 : baOk 5 0 = true := by decide +kernel
theorem ba6 : baOk 6 0 = true := by decide +kernel
theorem ba7 : baOk 6 1 = true := by decide +kernel
/-- The elections, the last line of the work that follows, and the barrier behind it. -/
def workL2 : List (Nat × Nat × Nat) := [(1504, 1523, 1524), (1763, 1784, 1785), (1802, 1824, 1825), (1842, 1864, 1865), (1882, 1904, 1905), (2477, 2487, 2488), (2504, 2514, 2515), (2531, 2541, 2542), (2558, 2568, 2569), (2202, 2209, 2222), (2299, 2306, 2319)]
/-- Both lists, of a warp: its barriers are those behind its elections. -/
def workOk (w r : Nat) : Bool := (baLs w r).all fun B => decide (tab (baT w r) B = some 1) && decide (tab (elT w r) B = some 0) && together B && (line B).2.mask.isSome && workL2.any fun (E, p, B') => Nat.beq B B' && (elLs w r).any (Nat.beq E) && decide (tab (elT w r) E = some 1)
theorem works2 : (workOk 4 0 && workOk 5 0 && workOk 6 0 && workOk 6 1) = true := by decide +kernel
theorem work2_ok : ((workL2 ++ [(1537, 1547, 1548), (2312, 2318, 2319)]).all fun (E, p, _) => soleOk E p && straightOk E p && Nat.blt (E + 1) p) = true := by decide +kernel
/-- The lines that count: the steps' waits and barriers. -/
def countL : List Nat := [1500, 5879, 5889, 5899, 5909, 5919, 1759, 1798, 1838, 1878, 2135, 2234, 2473, 2500, 2527, 2554, 1524, 1785, 1825, 1865, 1905, 2222, 2319, 2488, 2515, 2542, 2569]
theorem countL_all : ([(4, 0), (4, 1), (5, 0), (5, 1), (6, 0), (6, 1)].all fun (w, r) => (stLs w r ++ baLs w r).all fun q => countL.any (Nat.beq q)) = true := by decide
theorem work2_dom : (workL2.all fun (E, p, B) => domOk E [(E + 1, B)] && ((match cutOf B with | some _ => predT B | none => [B - 1]).all (within [(E + 1, B)])) && Nat.blt p B && countL.all fun q => !(Nat.ble E q && Nat.blt q B)) = true := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- **The lane elected at `E` has done what follows**, up to line `p`, if each lane has gone further than that. -/
theorem elect_goes {t : Thread k} {j E p B : Nat} (hx : (E, p, B) ∈ workL2 ++ [(1537, 1547, 1548), (2312, 2318, 2319)]) (hj : j + 1 < (W.runs t).length) (hp : W.Past t (j + 1)) (hpc : W.pc t j = E)
    (H : ∀ u i0, Mate t u → i0 < (W.runs u).length → W.Past u i0 → W.pc u i0 = E → Tog (W.st t) (W.st u) (W.ρ t) (W.ρ u) j i0 → ∃ I, i0 < I ∧ I < (W.runs u).length ∧ W.Past u I ∧ p < W.pc u I) :
    ∃ u i0, Mate t u ∧ Tog (W.st t) (W.st u) (W.ρ t) (W.ρ u) j i0 ∧ ∀ m ≤ p - E, i0 + m < (W.runs u).length ∧ W.Past u (i0 + m + 1) ∧ W.pc u (i0 + m) = E + m := by
  have hw := List.all_eq_true.1 work2_ok _ hx
  simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at hw
  obtain ⟨⟨ok, hs⟩, hKp⟩ := hw
  have kl : j < (W.runs t).length := by omega
  obtain ⟨x, c, -, m, -, hK, -, hne, -⟩ := sole_lines ok
  have hkm : (line E).2.mask.isSome := by rw [hK]; rfl
  obtain ⟨u, u1, u2, u3⟩ := W.thread t.1.val (wp t) (led k d t) (W.set.cta t) (W.wp_lt t) (W.led_lt t)
  have hm : Mate t u := ⟨Fin.ext u1.symm, u2.symm⟩
  obtain ⟨i0, _, _, _, _, _, _, _, _, _, b1, b2, -, -, -, b3, hT⟩ := mate_there hm kl hp (by rw [hpc]; exact hkm)
  have b3 : W.pc u i0 = E := b3.trans hpc
  obtain ⟨I, c1, c2, c3, c4⟩ := H u i0 hm b1 b2 b3 hT
  have h10 := (elect_led hK hne b1 (c3.mono c1) b3).trans ((W.led_mate hm).symm.trans u3.symm)
  refine ⟨u, i0, hm, hT, fun m hm' => ?_⟩
  obtain ⟨d1, d2⟩ := goes_on ok hs c2 c4.le b3 c1.le (W.clean (c3.mono c1)) h10 hKp m hm'
  have : i0 + m ≠ I := fun h => by rw [h] at d2; omega
  exact ⟨by omega, c3.mono (by omega), d2⟩

theorem ba_at {t : Thread k} (hw : 4 ≤ wp t ∧ wp t ≤ 6) {i : Nat} (hi : i < (W.runs t).length) {a : Int} (h : tab (baT (wp t) (rk t)) (W.pc t i) = some a) : (stp W t i : Int) - cntL (baLs (wp t) (rk t)) (W.st t) i = a := by
  have ok : baOk (wp t) (rk t) = true := of_loops (P := fun w r => baOk w r = true) ⟨ba4, ba4, ba5, ba5, ba6, ba7⟩ hw (rk_lt t)
  have h1 := (W.way t).pot (tab_ok ok) hi.le ((W.way t).pc_lt hi) h
  have h2 : (stLs (wp t) (rk t)).Nodup ∧ (baLs (wp t) (rk t)).Nodup := of_loops (P := fun w r => (stLs w r).Nodup ∧ (baLs w r).Nodup) (by decide) hw (rk_lt t)
  unfold baW at h1
  rw [weigh_app, cntL_weigh h2.1, cntL_weigh h2.2] at h1
  unfold stp; omega
theorem el_at {t : Thread k} (hw : 4 ≤ wp t ∧ wp t ≤ 6) {i : Nat} (hi : i < (W.runs t).length) {a : Int} (h : tab (elT (wp t) (rk t)) (W.pc t i) = some a) : (stp W t i : Int) - cntL (elLs (wp t) (rk t)) (W.st t) i = a := by
  have ok : elOk (wp t) (rk t) = true := of_loops (P := fun w r => elOk w r = true) ⟨el4, el4, el5, el5, el6, el7⟩ hw (rk_lt t)
  have h1 := (W.way t).pot (tab_ok ok) hi.le ((W.way t).pc_lt hi) h
  have h2 : (stLs (wp t) (rk t)).Nodup ∧ (elLs (wp t) (rk t)).Nodup := of_loops (P := fun w r => (stLs w r).Nodup ∧ (elLs w r).Nodup) (by decide) hw (rk_lt t)
  unfold elW at h1
  rw [weigh_app, cntL_weigh h2.1, cntL_weigh h2.2] at h1
  unfold stp; omega
theorem cntL_same {L : List Nat} {st : Nat → State} {i j : Nat} (h : i ≤ j) (hn : ∀ m, i ≤ m → m < j → (st m).pc ∉ L) : cntL L st j = cntL L st i := by
  induction h with
  | refl => rfl
  | @step j h ih => rw [cntL, ite_eq_right (hn j h (Nat.lt_succ_self j)), ih fun m h1 h2 => hn m h1 (Nat.lt_succ_of_lt h2)]; rfl

/-- **A lane that has passed the barrier of step `g`** has been at the step's election. -/
theorem ba_visit {t : Thread k} (hw : 4 ≤ wp t ∧ wp t ≤ 6) {F g : Nat} (hF : F ≤ (W.runs t).length) (h : g < cntL (baLs (wp t) (rk t)) (W.st t) F) :
    ∃ I j E p B, I < F ∧ j < I ∧ (E, p, B) ∈ workL2 ∧ E ∈ elLs (wp t) (rk t) ∧ B ∈ baLs (wp t) (rk t) ∧ W.pc t I = B ∧ W.pc t j = E ∧ stp W t j = g + 1 ∧ cntL (baLs (wp t) (rk t)) (W.st t) I = g ∧ (∀ m, j < m → m < I → E < W.pc t m ∧ W.pc t m < B) ∧
      (∀ m, j ≤ m → m ≤ I → stp W t m = g + 1 ∧ cntL (baLs (wp t) (rk t)) (W.st t) m = g) ∧ cntL (elLs (wp t) (rk t)) (W.st t) j = g := by
  obtain ⟨I, h1, h2, h3⟩ := cntL_nth h
  have h2 : W.pc t I ∈ baLs (wp t) (rk t) := h2
  have hI : I < (W.runs t).length := by omega
  have ok : workOk (wp t) (rk t) = true := by
    have := works2; simp only [Bool.and_eq_true] at this
    exact of_loops (P := fun w r => workOk w r = true) ⟨this.1.1.1, this.1.1.1, this.1.1.2, this.1.1.2, this.1.2, this.2⟩ hw (rk_lt t)
  have h4 := List.all_eq_true.1 ok _ h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
  obtain ⟨⟨⟨⟨h4, -⟩, -⟩, -⟩, h5⟩ := h4
  obtain ⟨⟨E, p, B⟩, h6, h7⟩ := List.any_eq_true.1 h5
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h7
  obtain ⟨⟨h7, h8⟩, h9⟩ := h7
  obtain ⟨E', h10, h11⟩ := List.any_eq_true.1 h8
  rw [Nat.beq_eq] at h11; subst h11
  have h12 := List.all_eq_true.1 work2_dom _ h6
  simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h12
  obtain ⟨⟨⟨d1, d4⟩, d2⟩, d3⟩ := h12
  have hEp : E < p := by
    have := List.all_eq_true.1 work2_ok _ (List.mem_append_left _ h6)
    simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at this; omega
  have T := W.way t
  have inr : ∀ {q}, within [(E + 1, B)] q = true ↔ E < q ∧ q < B := fun {q} => by
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; rfl
  obtain ⟨I, rfl⟩ : ∃ I', I = I' + 1 := by
    cases I with
    | zero => have := T.pc0.symm.trans h7; omega
    | succ m => exact ⟨m, rfl⟩
  have h7 : (W.st t (I + 1)).pc = B := h7
  have d4 := List.all_eq_true.1 d4 _ (h7 ▸ (T.came (i := I) (by omega) (T.pc_lt hI)).2)
  obtain ⟨j, j1, j2, j3⟩ := T.since_dom d1 (i := I) (by omega) d4 (T.pc_lt (by omega))
  have j2 : W.pc t j = E := j2
  have j3 : ∀ m, j < m → m ≤ I → E < W.pc t m ∧ W.pc t m < B := fun m g1 g2 => inr.1 (j3 m g1 g2)
  have no : ∀ m, j ≤ m → m < I + 1 → W.pc t m ∉ stLs (wp t) (rk t) ∧ W.pc t m ∉ baLs (wp t) (rk t) := fun m g1 g2 => by
    have h13 : E ≤ W.pc t m ∧ W.pc t m < B := by
      rcases Nat.lt_or_eq_of_le g1 with g3 | g3
      · have := j3 m g3 (by omega); omega
      · rw [← g3, j2]; omega
    have key : ∀ q ∈ stLs (wp t) (rk t) ++ baLs (wp t) (rk t), W.pc t m ≠ q := fun q hq he => by
      have h14 := countL_all
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h14
      have h15 : ((stLs (wp t) (rk t) ++ baLs (wp t) (rk t)).all fun q => countL.any (Nat.beq q)) = true := of_loops (P := fun w r => ((stLs w r ++ baLs w r).all fun q => countL.any (Nat.beq q)) = true) h14 hw (rk_lt t)
      obtain ⟨q', g3, g4⟩ := List.any_eq_true.1 (List.all_eq_true.1 h15 q hq)
      rw [Nat.beq_eq] at g4; subst g4
      have := List.all_eq_true.1 d3 q g3
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, ble_dec, blt_dec, decide_eq_false_iff_not] at this
      omega
    exact ⟨fun h => key _ (List.mem_append_left _ h) rfl, fun h => key _ (List.mem_append_right _ h) rfl⟩
  have e1 := ba_at (W := W) hw hI h4
  have same : ∀ m, j ≤ m → m ≤ I + 1 → stp W t m = g + 1 ∧ cntL (baLs (wp t) (rk t)) (W.st t) m = g := fun m g1 g2 => by
    have e2 : stp W t (I + 1) = stp W t m := cntL_same g2 fun q q1 q2 => (no q (by omega) q2).1
    have e3 : cntL (baLs (wp t) (rk t)) (W.st t) (I + 1) = cntL (baLs (wp t) (rk t)) (W.st t) m := cntL_same g2 fun q q1 q2 => (no q (by omega) q2).2
    omega
  have e4 := el_at (W := W) hw (i := j) (by omega) (a := 1) (by rw [j2]; exact h9)
  exact ⟨I + 1, j, E, p, B, h1, by omega, h6, h10, h7 ▸ h2, h7, j2, (same j le_rfl (by omega)).1, h3, fun m g1 g2 => j3 m g1 (by omega), same, by have := (same j le_rfl (by omega)).1; omega⟩
theorem _root_.Lachesis.MegaMoe.lines_met : ([(4, 0), (4, 1), (5, 0), (5, 1), (6, 0), (6, 1)].all fun (w, r) => (elLs w r ++ baLs w r).all fun q => together q) = true := by decide +kernel
theorem cntL_mate {t u : Thread k} (hw : 4 ≤ wp t ∧ wp t ≤ 6) {j i : Nat} (hT : Tog (W.st t) (W.st u) (W.ρ t) (W.ρ u) j i) :
    cntL (elLs (wp t) (rk t)) (W.st t) j = cntL (elLs (wp t) (rk t)) (W.st u) i ∧ cntL (baLs (wp t) (rk t)) (W.st t) j = cntL (baLs (wp t) (rk t)) (W.st u) i := by
  have h := lines_met
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  have h1 : ((elLs (wp t) (rk t) ++ baLs (wp t) (rk t)).all fun q => together q) = true := of_loops (P := fun w r => ((elLs w r ++ baLs w r).all fun q => together q) = true) (by simpa using lines_met) hw (rk_lt t)
  have h2 : (elLs (wp t) (rk t)).Nodup ∧ (baLs (wp t) (rk t)).Nodup := of_loops (P := fun w r => (elLs w r).Nodup ∧ (baLs w r).Nodup) (by decide) hw (rk_lt t)
  exact ⟨cntL_congr h2.1 fun K hK => hT.cnt K (List.all_eq_true.1 h1 K (List.mem_append_left _ hK)), cntL_congr h2.2 fun K hK => hT.cnt K (List.all_eq_true.1 h1 K (List.mem_append_right _ hK))⟩

/-- **A warp whose lanes have all passed the barrier of step `g` has done the step's work.** -/
theorem step_done {t : Thread k} (hw : 4 ≤ wp t ∧ wp t ≤ 6) {g : Nat} (H : ∀ u, Mate t u → ∃ F ≤ (W.runs u).length, W.Past u F ∧ g < cntL (baLs (wp t) (rk t)) (W.st u) F) :
    ∃ u i0 E p B, Mate t u ∧ (E, p, B) ∈ workL2 ∧ E ∈ elLs (wp t) (rk t) ∧ ∀ m ≤ p - E, i0 + m < (W.runs u).length ∧ W.Past u (i0 + m + 1) ∧ W.pc u (i0 + m) = E + m ∧ stp W u (i0 + m) = g + 1 := by
  obtain ⟨F, hF, hpF, hc⟩ := H t ⟨rfl, rfl⟩
  obtain ⟨I, j, E, p, B, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := ba_visit hw hF hc
  -- the same visit of a mate
  have vis : ∀ u i0, Mate t u → W.pc u i0 = E → Tog (W.st t) (W.st u) (W.ρ t) (W.ρ u) j i0 → ∃ I, i0 < I ∧ I < (W.runs u).length ∧ W.Past u I ∧ p < W.pc u I ∧ ∀ m, i0 ≤ m → m ≤ I → stp W u m = g + 1 := fun u i0 hm hE hT => by
    have hr : rk u = rk t := by unfold rk; rw [hm.1]
    have hw' : 4 ≤ wp u ∧ wp u ≤ 6 := by rw [← hm.2]; exact hw
    obtain ⟨F', hF', hpF', hc'⟩ := H u hm
    rw [hm.2, ← hr] at hc'
    obtain ⟨I', j', E', p', B', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := ba_visit hw' hF' hc'
    have h1 := (cntL_mate hw hT).1
    rw [a12, hm.2, ← hr, ← b12] at h1
    obtain rfl := cntL_inj (st := W.st u) (by rw [show (W.st u j').pc = E' from b7]; exact b4) (by rw [show (W.st u i0).pc = E from hE, ← hm.2, hr]; exact a4) h1
    obtain rfl := b7.symm.trans hE
    have h3 := (by decide : ∀ x ∈ workL2, ∀ y ∈ workL2, x.1 = y.1 → x = y) _ a3 _ b3 rfl
    cases h3
    refine ⟨I', b2, by omega, hpF'.mono (by omega), ?_, fun m g1 g2 => (b11 m g1 g2).1⟩
    have h4 := List.all_eq_true.1 work2_dom _ a3
    simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h4
    rw [b6]; exact h4.1.2
  have hx := List.mem_append_left [(1537, 1547, 1548), (2312, 2318, 2319)] a3
  obtain ⟨u, i0, hm, hT, c1⟩ := elect_goes hx (show j + 1 < (W.runs t).length by omega) (hpF.mono (by omega)) a7 fun u i0 hm h1 h2 h3 h4 => by
    obtain ⟨I, d1, d2, d3, d4, -⟩ := vis u i0 hm h3 h4
    exact ⟨I, d1, d2, d3, d4⟩
  obtain ⟨I', d1, d2, d3, d4, d5⟩ := vis u i0 hm (c1 0 (Nat.zero_le _)).2.2 hT
  refine ⟨u, i0, E, p, B, hm, a3, a4, fun m hm' => ?_⟩
  obtain ⟨e1, e2, e3⟩ := c1 m hm'
  refine ⟨e1, e2, e3, d5 _ (Nat.le_add_right _ _) (Nat.le_of_not_lt fun h => ?_)⟩
  have := (c1 (I' - i0) (by omega)).2.2
  rw [show i0 + (I' - i0) = I' by omega] at this
  have hs := List.all_eq_true.1 work2_ok _ hx
  simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at hs
  omega
end World
end Lachesis.MegaMoe
