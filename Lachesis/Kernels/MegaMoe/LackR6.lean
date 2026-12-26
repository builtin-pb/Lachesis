import Kernels.MegaMoe.LackR5
import Kernels.MegaMoe.Others3

/-! # How far those have come who stand for good -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The waits in the loops over tasks, but for the one at a loop's end. -/
def midL (w r : Nat) : List Nat := bif Nat.beq w 4 then [1377, 1437, 1443, 1483, 1500] else bif Nat.beq w 5 then [1686, 1759, 1798, 1838, 1878] else bif Nat.beq w 6 then (bif Nat.beq r 0 then [2066, 2096, 2135, 2234] else [2444, 2473, 2500, 2527, 2554]) else [2918, 2940, 2965] ++ barsE
theorem loop_waits_ok : (conL.all fun (w, r) => standLs.all fun p => !(roleAt p).testBit (2 * w + r) || Nat.blt p 242 || Nat.beq p 2758 || within restL p || within (exitOf w r).2.2.2 p || (midL w r).any (Nat.beq p) && taskLs.any (Nat.beq p)) = true := by decide +kernel
/-- At these waits as many steps are done as waited for; and how many rounds. -/
theorem mids_ba : ([(4, 0), (4, 1), (5, 0), (5, 1), (6, 0), (6, 1)].all fun (w, r) => (midL w r ++ [(exitOf w r).2.1]).all fun p => decide (tab (baT w r) p = some 0)) = true := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- Nobody has stopped in the opening. -/
def Past0 (W : World k d C) : Prop := ∀ {t : Thread k} {i : Nat}, W.Stands t i → 242 ≤ W.pc t i ∧ W.pc t i ≠ 2758 ∧ W.pc t i ≠ 1199

/-- **Where a thread that hears tasks stands**: at a wait of its loop, or behind the loop. -/
theorem stand_where (O : Past0 W) {u : Thread k} {i : Nat} (hc : Con u) (hs : W.Stands u i) : within (exitS u) (W.pc u i) = true ∨ W.pc u i ∈ midL (wp u) (rk u) ∧ W.Real u i := by
  have h1 := con_all (P := fun w r => standLs.all fun p => !(roleAt p).testBit (2 * w + r) || Nat.blt p 242 || Nat.beq p 2758 || within restL p || within (exitOf w r).2.2.2 p || (midL w r).any (Nat.beq p) && taskLs.any (Nat.beq p)) loop_waits_ok W hc
  have h2 := List.all_eq_true.1 h1 _ (stands_in hs)
  obtain ⟨o1, o2, -⟩ := O hs
  rw [role hs.lt hs.past (by omega), rest_no hs.lt hs.past, show Nat.blt (W.pc u i) 242 = false by rw [blt_dec]; simp; omega, show Nat.beq (W.pc u i) 2758 = false by rw [beq_dec]; simp [o2]] at h2
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, Nat.beq_eq] at h2
  rcases h2 with h2 | ⟨⟨p, h2, h3⟩, p', h4, h5⟩
  · exact .inl h2
  · subst h3; subst h5
    refine .inr ⟨h2, h4, ?_⟩
    rcases hs with hs | hs
    · exact hs
    · rw [hs.2.2] at h4; exact absurd h4 (by decide)

/-- The rounds of the pair of block `c` up to `r` have tasks. -/
def Live (W : World k d C) (c r : Nat) : Prop := ∀ r' ≤ r, ∃ c' y, ld c' = ld c ∧ y ≠ 0 ∧ Posted W c' r' 0 y

/-- **Who is behind its loop has been through all rounds that had a task.** -/
theorem exit_late {u : Thread k} (hc : Con u) {i c r : Nat} (hi : i < (W.runs u).length) (hp : W.Past u i) (h : within (exitS u) (W.pc u i) = true) (hL : Live W c r) (hcu : ld u.1 = ld c) :
    ∃ n j, r < n ∧ rnd W u i = n + 1 ∧ j < i ∧ W.pc u j = exitB u ∧ rnd W u j = n + 1 ∧ cnt (W.st u) (lp u).A i = cnt (W.st u) (lp u).A j := by
  obtain ⟨n, j, h1, h2, h3, h4, h5, h6⟩ := heard_end hc hi.le hp h
  refine ⟨n, j, ?_, h1, h3, h4, h5, h6⟩
  by_contra hn
  obtain ⟨c', y, g1, g2, g3⟩ := hL n (by omega)
  exact g2 (post_pair g3 h2 (by rw [g1, hcu]))

theorem cntL_les {st st' : Nat → State} {i j : Nat} : ∀ {L : List Nat}, L.Nodup → (∀ K ∈ L, cnt st K i ≤ cnt st' K j) → cntL L st i ≤ cntL L st' j
  | [], _, _ => by rw [show cntL [] st i = 0 by induction i with | zero => rfl | succ i ih => rw [cntL, ih fun _ h => by cases h]; rfl]; exact Nat.zero_le _
  | K :: L, h, h1 => by
    rw [List.nodup_cons] at h
    rw [cntL_cons h.1, cntL_cons h.1]
    exact Nat.add_le_add (h1 K (.head _)) (cntL_les h.2 fun K' h' => h1 K' (.tail _ h'))

/-- **Whole warps pass lines `L`** that all their lanes come to, if all who stand elsewhere than at a meeting have. -/
theorem all_passL (S : W.Stopped) {P : Thread k → Prop} (hP : ∀ {t u}, Mate t u → P t → P u) {L : List Nat} (hN : L.Nodup) (hL : ∀ K ∈ L, together K = true) {n : Nat}
    (H : ∀ {t i}, P t → W.Stands t i → n ≤ cntL L (W.st t) i) (t : Thread k) (ht : P t) : ∃ F ≤ (W.runs t).length, W.Past t F ∧ n ≤ cntL L (W.st t) F := by
  rcases S.stands t with ⟨h1, h2⟩ | ⟨i, j, a, h⟩
  · obtain ⟨j, g1, g2, -⟩ := (W.way t).nth (left_by told_all_right h1 h2)
    exact ⟨_, le_rfl, h1, (H ht (.inr ⟨g1, h1.mono g1.le, g2⟩)).trans (cntL_mono g1.le)⟩
  · refine ⟨i, h.lt.le, h.past, ?_⟩
    by_cases hat : W.AtMeet t i a
    · obtain ⟨u, iu, ju, au, g1, g2, g3, g4⟩ := mate_halts S told_all_right _ h hat rfl
      exact (H (hP g1 ht) (.inl ⟨_, _, g2, g3⟩)).trans (cntL_les hN fun K hK => g4 K (hL K hK))
    · exact H ht (.inl ⟨_, _, h, hat⟩)

/-- Behind its loop a warp of the matrix work has done all steps of the rounds that had a task. -/
theorem ba_exit {u : Thread k} (hw : 4 ≤ wp u ∧ wp u ≤ 6) {i c r : Nat} (hi : i < (W.runs u).length) (hp : W.Past u i) (h : within (exitS u) (W.pc u i) = true) (hL : Live W c r) (hcu : ld u.1 = ld c) : 16 * (r + 1) ≤ cntL (baLs (wp u) (rk u)) (W.st u) i := by
  have hc : Con u := ⟨hw.1, by omega⟩
  obtain ⟨n, j, h1, h2, h3, h4, h5, -⟩ := exit_late hc hi hp h hL hcu
  have hj : j < (W.runs u).length := by omega
  have h6 := at_edge preL_ok hj (hp.mono h3.le) (by rw [h4]; exact of_loops (P := fun w r => within preL (exitOf w r).2.1 = true) (by decide) hw (rk_lt u))
  have h7 : ((midL (wp u) (rk u) ++ [exitB u]).all fun p => decide (tab (baT (wp u) (rk u)) p = some 0)) = true := of_loops (P := fun w r => ((midL w r ++ [(exitOf w r).2.1]).all fun p => decide (tab (baT w r) p = some 0)) = true) (by simpa using mids_ba) hw (rk_lt u)
  have h8 := of_decide_eq_true (List.all_eq_true.1 h7 (exitB u) (by simp))
  have h9 := ba_at (W := W) hw hj (a := 0) (by rw [h4]; exact h8)
  have h10 := cntL_mono (L := baLs (wp u) (rk u)) (st := W.st u) h3.le
  omega

/-- **A warp has passed a step** of a round that had a task, if whoever halts in its loop has waited for more. -/
theorem passed_of (S : W.Stopped) (O : Past0 W) {c w g : Nat} (hw : 4 ≤ w ∧ w ≤ 6) (hL : Live W c (g / 16)) (H : ∀ (u : Thread k) (iu : Nat), W.Real u iu → u.1.val = c → wp u = w → W.pc u iu ∈ midL (wp u) (rk u) → g < stp W u iu) : Passed W c w g := by
  intro u hu hwu
  have hr : c % 2 = rk u := by unfold rk; rw [hu]
  have hN : (baLs w (c % 2)).Nodup ∧ ∀ K ∈ baLs w (c % 2), together K = true := by
    have h1 : ((elLs w (c % 2) ++ baLs w (c % 2)).all fun q => together q) = true := of_loops (P := fun w r => ((elLs w r ++ baLs w r).all fun q => together q) = true) (by simpa using lines_met) hw (Nat.mod_lt _ (by decide))
    exact ⟨of_loops (P := fun w r => (baLs w r).Nodup) (by decide) hw (Nat.mod_lt _ (by decide)), fun K hK => List.all_eq_true.1 h1 K (List.mem_append_right _ hK)⟩
  refine all_passL S (P := fun u => u.1.val = c ∧ wp u = w) (fun h h' => ⟨by rw [← h.1]; exact h'.1, h.2.symm.trans h'.2⟩) hN.1 hN.2 (n := g + 1) (fun {t i} ht hs => ?_) u ⟨hu, hwu⟩
  have hrt : c % 2 = rk t := by unfold rk; rw [ht.1]
  rw [hrt, ← ht.2]
  have hwt : 4 ≤ wp t ∧ wp t ≤ 6 := by rw [ht.2]; exact hw
  rcases stand_where O ⟨hwt.1, by omega⟩ hs with h | ⟨h1, h2⟩
  · have := ba_exit hwt hs.lt hs.past h hL (by rw [ht.1])
    omega
  · have h7 : ((midL (wp t) (rk t) ++ [exitB t]).all fun p => decide (tab (baT (wp t) (rk t)) p = some 0)) = true := of_loops (P := fun w r => ((midL w r ++ [(exitOf w r).2.1]).all fun p => decide (tab (baT w r) p = some 0)) = true) (by simpa using mids_ba) hwt (rk_lt t)
    have h8 := of_decide_eq_true (List.all_eq_true.1 h7 _ (List.mem_append_left _ h1))
    have h9 := ba_at (W := W) hwt hs.lt h8
    have := H t i h2 ht.1 ht.2 h1
    omega

/-- **A tokens' loader has been through a round** that had a task, if whoever halts in its loop has waited for all its steps. -/
theorem been_round (S : W.Stopped) (O : Past0 W) {c n : Nat} (hL : Live W c n) (H : ∀ (u : Thread k) (iu : Nat), W.Real u iu → u.1.val = c → wp u = 4 → W.pc u iu ∈ midL (wp u) (rk u) → 16 * n + 16 ≤ stp W u iu) : Been W c 4 1548 n := by
  intro u hu hwu
  refine all_pass S told_all_right (P := fun u => u.1.val = c ∧ wp u = 4) (fun h h' => ⟨by rw [← h.1]; exact h'.1, h.2.symm.trans h'.2⟩) done_dom.2.2 (n := n + 1) (fun {t i} ht hs => ?_) u ⟨hu, hwu⟩
  have hc : Con t := ⟨by omega, by omega⟩
  have hw : 4 ≤ wp t ∧ wp t ≤ 6 := by omega
  have hK : ∀ i, rnd W t i = cnt (W.st t) 1377 i := fun i => by unfold rnd lp; rw [ht.2]; rfl
  have T := W.way t
  have tb : ∀ {i : Nat} {a : Int}, i < (W.runs t).length → tab [(0, 248, 0), (1170, 1174, 0), (1367, 1378, 0), (1378, 1549, 1), (1549, 1555, 0)] (W.pc t i) = some a → (rnd W t i : Int) - cnt (W.st t) 1548 i = a := fun {i a} h1 h2 => by
    have := T.pot roundT h1.le (T.pc_lt h1) h2
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
    rw [hK]; omega
  have hwk : walkOf (wp t) (rk t) = laT := by rw [ht.2]; rfl
  rcases stand_where O hc hs with h | ⟨h1, h2⟩
  · obtain ⟨N, j, h1, h2, h3, h4, h5, -⟩ := exit_late hc hs.lt hs.past h hL (by rw [ht.1])
    have h6 := tb (i := j) (h3.trans hs.lt) (a := 1) (by rw [h4]; show tab _ (exitOf (wp t) (rk t)).2.1 = _; rw [ht.2]; rfl)
    have := T.cnt_mono (K := 1548) h3.le
    omega
  · have h3 := H t i h2 ht.1 ht.2 h1
    rw [ht.2] at h1
    simp only [midL, Nat.beq_refl, Bool.cond_true, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with h1 | h1 | h1 | h1 | h1
    · have h4 := tb hs.lt (a := 0) (by rw [h1]; rfl)
      have h5 := step_out hs.lt hs.past (by rw [h1]; rfl)
      omega
    · have h4 := tb hs.lt (a := 1) (by rw [h1]; rfl)
      have h5 := step_pre hs.lt hs.past (by rw [h1]; rfl)
      omega
    · have h4 := tb hs.lt (a := 1) (by rw [h1]; rfl)
      have h5 := step_pre hs.lt hs.past (by rw [h1]; rfl)
      omega
    all_goals
      have h4 := tb hs.lt (a := 1) (by rw [h1]; rfl)
      obtain ⟨J, ⟨x, h5, -, rfl⟩, h6⟩ := stands (s := .by_ [123809] (List.range 16) 0) hw hs.lt hs.past (by rw [hwk, h1]; rfl)
      have := List.mem_range.1 h5
      omega

/-- **An epilogue's warp has begun another round** after one that had a task, if whoever halts in its loop has. -/
theorem been_epi (S : W.Stopped) (O : Past0 W) {c w n : Nat} (hw : 8 ≤ w) (hL : Live W c n) (H : ∀ (u : Thread k) (iu : Nat), W.Real u iu → u.1.val = c → wp u = w → n + 2 ≤ rnd W u iu) : Been W c w 2918 (n + 1) := by
  intro u hu hwu
  refine all_pass S told_all_right (P := fun u => u.1.val = c ∧ wp u = w) (fun h h' => ⟨by rw [← h.1]; exact h'.1, h.2.symm.trans h'.2⟩) (by decide +kernel) (n := n + 2) (fun {t i} ht hs => ?_) u ⟨hu, hwu⟩
  have hw8 : 8 ≤ wp t := by omega
  rw [← epi_rnd (W := W) hw8]
  rcases stand_where O ⟨by omega, by omega⟩ hs with h | ⟨h1, h2⟩
  · obtain ⟨N, j, h1, h2, -⟩ := exit_late ⟨by omega, by omega⟩ hs.lt hs.past h hL (by rw [ht.1])
    omega
  · exact H t i h2 ht.1 ht.2
end World
end Lachesis.MegaMoe
