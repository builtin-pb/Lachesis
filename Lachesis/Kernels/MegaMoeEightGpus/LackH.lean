import Kernels.MegaMoeEightGpus.LackG

/-! # Whom an accumulator's wait lacks, and how rounds and steps of two warps compare -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j n g : Nat} {a : Access Loc Empty .thread}

namespace World
/-- In a loop behind its branch no letter is waited for. -/
theorem not_letter (hc : Con v) (h : within (byeOf (wp v) (rk v)).D (W.pc v i) = true) : W.pc v i ≠ (lp v).K := fun he => by
  have ok := con_all (P := byeOk) byes_all W hc
  unfold byeOk fromOk at ok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
  rw [he] at h
  exact absurd (h.symm.trans ok.1.1.1.1.1.1.1.1.1.2.2) (by decide)
/-! ## Where a lane of the matrix work rests -/
/-- As `stillIn`, or before the round's steps, or at a line to which nobody comes. -/
def _root_.Lachesis.MegaMoeEightGpus.stillAll : Option Stand → Bool
  | some (.at_ J) => Nat.beq J 0
  | some .dead => true
  | s => stillIn s
theorem _root_.Lachesis.MegaMoeEightGpus.still_all {w r : Nat} (hw : 4 ≤ w ∧ w ≤ 6) (hr : r < 2) : ∀ q ∈ taskLs, (roleAt q).testBit (2 * w + r) = true → within (byeOf w r).D q = true → stillAll (standAt (walkOf w r).T q) = true :=
  of_loops (P := fun w r => ∀ q ∈ taskLs, (roleAt q).testBit (2 * w + r) = true → within (byeOf w r).D q = true → stillAll (standAt (walkOf w r).T q) = true) (by decide +kernel) hw hr
/-- **A lane of the matrix work that rests in its loop** waits for a letter, all steps of the rounds before done; or it is in a round that has a task, before one of its steps. -/
theorem loop_step (hw : 4 ≤ wp v ∧ wp v ≤ 6) (hr : W.Real v i) (hl : W.InLoop v i) : W.pc v i = (lp v).K ∧ stp W v i = begins W v.1 (rnd W v i) ∨
    within (byeOf (wp v) (rk v)).D (W.pc v i) = true ∧ ∃ n y, rnd W v i = n + 1 ∧ y ≠ 0 ∧ W.Posted v.1 n 0 y ∧ begins W v.1 n ≤ stp W v i ∧ stp W v i < begins W v.1 (n + 1) := by
  have hc : Con v := ⟨hw.1, by omega⟩
  have hs : W.Stands v i := .inl hr.2
  have h65 := stand_lt hs
  rcases hl with h | h
  · obtain ⟨-, -, -, -, -, -, -, k2, -⟩ := metOf_ok hw (rk_lt v)
    exact .inl ⟨h, stands hw hs.lt.le hs.past h65.2 (show standAt (walkOf (wp v) (rk v)).T (W.pc v i) = some .over by rw [h]; exact k2)⟩
  · obtain ⟨n, y, h1, h2, h3⟩ := heard_task hc hs.lt hs.past h
    refine .inr ⟨h, n, y, h1, h2, h3, ?_⟩
    have h4 := still_all hw (rk_lt v) _ hr.1 (role hs.lt hs.past h65) h
    have hpos := len_pos W v.1 n
    cases hs' : standAt (walkOf (wp v) (rk v)).T (W.pc v i) with
    | none => rw [hs'] at h4; cases h4
    | some s =>
      rw [hs'] at h4
      have h5 := stands hw hs.lt.le hs.past h65.2 hs'
      cases s with
      | over => cases h4
      | at_ J =>
        obtain rfl : J = 0 := Nat.beq_eq.symm ▸ h4
        obtain ⟨n', h6, h7⟩ := h5
        obtain rfl : n' = n := by omega
        have h7 : stp W v i = begins W v.1 n' + 0 := h7
        simp only [begins, stepsTo] at h7 ⊢; omega
      | by_ vs R d =>
        obtain ⟨n', x, h6, h7, -, h8⟩ := h5
        obtain rfl : n' = n := by omega
        have h9 : x + d < lenAt W v.1 n' := by
          have h9 := List.all_eq_true.1 (show ([56, 24].all fun M => (R M).all fun x => Nat.blt (x + d) M) = true from h4) (lenAt W v.1 n') (by rcases len_two W v.1 n' with h | h <;> rw [h] <;> decide)
          have := List.all_eq_true.1 h9 x h7
          rwa [blt_dec, decide_eq_true_eq] at this
        have h8 : stp W v i = begins W v.1 n' + (x + d) := h8
        simp only [begins, stepsTo] at h8 ⊢; omega
      | dead => exact h5.elim

/-- **Of two warps of a pair, who has waited for no more steps is in no later round**, and in the same round no further on. -/
theorem no_later (S : W.Stuck) (hu : 4 ≤ wp u ∧ wp u ≤ 6) (ht : 4 ≤ wp t ∧ wp t ≤ 6) (hc : ld u.1 = ld t.1) {iu : Nat} (h1 : W.Real u iu) (h2 : W.InLoop u iu) (h3 : W.Rests t i) (h4 : W.pc t i ∈ stLs (wp t) (rk t)) (h : stp W u iu ≤ stp W t i) :
    rnd W u iu < rnd W t i ∨ rnd W u iu = rnd W t i ∧ W.pc u iu ≠ (lp u).K ∧ ∀ d, stp W u iu + d ≤ stp W t i → stp W u iu - begins W u.1 (rnd W u iu - 1) + d ≤ stp W t i - begins W t.1 (rnd W t i - 1) := by
  have TN := S.tot.toSums
  obtain ⟨n, y, g1, g2, g3, g4⟩ := at_stage S.toStopped ht (Stands.lt (.inl h3)) (Stands.past (.inl h3)) h4
  obtain ⟨b1, b2⟩ := begins_le TN g2 hc.symm
  have b3 := b1 n le_rfl
  have hlt : stp W t i < begins W t.1 (n + 1) := by
    rcases g4 with ⟨-, h⟩ | ⟨-, -, h⟩
    · exact h
    · have := len_two W t.1 n
      simp only [begins, stepsTo] at h ⊢; omega
  have hp := len_pos W u.1
  rcases loop_step hu h1 h2 with ⟨-, h5⟩ | ⟨h5, m, _, h6, -, -, h7, h8⟩
  · have := steps_lt hp (show stepsTo (lenAt W u.1) (rnd W u iu) < stepsTo (lenAt W u.1) (n + 1) by simp only [begins] at h5 hlt b2; omega)
    omega
  · have h9 := steps_lt hp (show stepsTo (lenAt W u.1) m < stepsTo (lenAt W u.1) (n + 1) by simp only [begins] at h7 hlt b2; omega)
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h9) with h10 | rfl
    · omega
    · refine .inr ⟨by omega, not_letter ⟨hu.1, by omega⟩ h5, fun d hd => ?_⟩
      rw [h6, g1, Nat.add_sub_cancel]
      omega

/-! ## A round's last words -/
theorem _root_.Lachesis.MegaMoeEightGpus.commit_text : predT 2365 = [2354, 2362, 2364] ∧ (cutOf 2365).isSome ∧ standAt mmT.T 2268 = some (.by_ [129440, 129441] (ups 2 2) 1) ∧ standAt mmT.T 2365 = some (.by_ [129440, 129441] (ups 2 2) 2) ∧ standAt mmT.T 2354 = some (.by_ [129440, 129441] (ups 2 2) 2) ∧
    (∃ r t, line 2354 = (some (r, true), .bra 2365) ∧ look (bankAt 2354) r = some t ∧ usesOnly [16964, 129440, 129441] t = true ∧ ∀ M ∈ [56, 24], t.eval (fun v => if v = 16964 then 128 * M else M - 2) = 0) ∧ electBr (2358, 2362, 2365) = true ∧ within mmT.Lk 2354 = true := by
  refine ⟨by decide +kernel, by decide +kernel, by rfl, by rfl, by rfl, ⟨_, _, by rfl, by rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
theorem mm_num {x M : Nat} : x ∈ ups 2 2 M → 2 ≤ M → x + 2 ≤ M := fun h h2 => by
  obtain ⟨y, h3, rfl⟩ := List.mem_map.1 h
  rw [List.mem_range] at h3; omega

/-- **The matrix unit has signalled that a round's work is done**, or a lane of it rests before the round's last step is over. -/
theorem signal_made (S : W.Stuck) {c y : Nat} (hc : c < 148) (hn : W.Posted c n 0 y) (hy : y ≠ 0) :
    (∃ (u : Thread k) (i : Nat), u.1.val = ld c ∧ wp u = 6 ∧ i < (W.runs u).length ∧ W.Past u (i + 1) ∧ W.pc u i = 2364 ∧ rnd W u i = n + 1) ∨ ∃ v i, v.1.val = ld c ∧ wp v = 6 ∧ W.Real v i ∧ W.InLoop v i ∧ stp W v i < begins W v.1 (n + 1) := by
  obtain ⟨t0, h1, h2, -⟩ := W.thread (ld c) 6 0 (by unfold ld; omega) (by omega) (by decide)
  obtain ⟨u, hm, hu⟩ := first_there W t0
  have e1 : u.1.val = ld c := hm.1 ▸ h1
  have e2 : wp u = 6 := hm.2 ▸ h2
  have e3 : rk u = 0 := by unfold rk; rw [e1]; unfold ld; omega
  have hld : ld c = ld u.1 := by rw [e1]; unfold ld; omega
  have hpos : 0 < begins W u.1 (n + 1) := by have := len_pos W u.1 n; simp only [begins, stepsTo]; omega
  obtain ⟨g, hg⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hpos)
  obtain ⟨p1, p2, s1, s2, s3, ⟨r, tm, l1, l2, l3, l4⟩, hbr, hLk⟩ := commit_text
  rcases lacks_all S.toStopped (L := [2268, 2365]) (by decide) (by decide +kernel) u g with ⟨i, h3, h4, h5, h6⟩ | ⟨v, i, h3, h4, h5⟩
  · have hpi := h4.mono (Nat.le_succ i)
    have hl : W.pc u i < 6503 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at h5; omega
    have h7 := lap_met (v := u) (by omega) h3.le hpi (x := -1) (by rw [e2, e3]; simp only [List.mem_cons, List.not_mem_nil, or_false] at h5; rcases h5 with h | h <;> rw [h] <;> decide) hl
    rw [e2, e3] at h7
    have h7 : ((cntL [2268, 2365] (W.st u) i : Nat) : Int) - stp W u i = -1 := h7
    have h8 : stp W u i = begins W u.1 (n + 1) := by omega
    have two := len_two W u.1
    have sm := fun {a b} => steps_mono (N := lenAt W u.1) (m := a) (n := b)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
    rcases h5 with h5 | h5
    · exfalso
      obtain ⟨m, x, k1, k2, -, k3⟩ := stands (t := u) (by omega) h3.le hpi hl (by rw [e2, e3, h5]; exact s1)
      have k2 := mm_num k2 (by have := two m; omega)
      have k3 : stp W u i = begins W u.1 m + (x + 1) := k3
      rcases Nat.lt_or_ge n m with h9 | h9
      · have := sm (show n + 1 ≤ m from h9); simp only [begins] at h8 k3; omega
      · have := sm (show m + 1 ≤ n + 1 by omega); simp only [begins, stepsTo] at h8 k3 this; omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show i ≠ 0 by rintro rfl; have := (W.way u).pc0; rcases (W.set.text u).cases with ⟨-, h⟩ | ⟨-, h⟩ <;> · have h9 : W.pc u 0 = _ := this; rw [h5, h] at h9; cases h9)
      have hj : j < (W.runs u).length := by have : j + 1 < _ := h3; omega
      have hpj := hpi.mono (Nat.le_succ j)
      have h9 := came_from W hj h5 (by decide) (by decide) p2
      rw [p1] at h9
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h9
      have nK : ∀ q, W.pc u j = q → q ≠ 2099 → q ∉ [2181, 2280] → rnd W u (j + 1) = rnd W u j ∧ stp W u (j + 1) = stp W u j := fun q e hq1 hq2 => by
        constructor
        · unfold rnd lp; rw [e2, e3]; change cnt (W.st u) 2099 (j + 1) = _; simp only [cnt]; rw [ite_eq_right (by rw [show (W.st u j).pc = q from e]; exact hq1)]; rfl
        · unfold stp; rw [e2, e3]; change cntL [2181, 2280] (W.st u) (j + 1) = _; simp only [cntL]; rw [ite_eq_right (by rw [show (W.st u j).pc = q from e]; exact hq2)]; rfl
      obtain ⟨m, x, k1, k2, -, k3⟩ := stands (t := u) (by omega) h3.le hpi hl (by rw [e2, e3, h5]; exact s2)
      have k2 := mm_num k2 (by have := two m; omega)
      have k3 : stp W u (j + 1) = begins W u.1 m + (x + 2) := k3
      have hmn : m = n := by
        rcases Nat.lt_trichotomy n m with h | h | h
        · have := sm (show n + 1 ≤ m from h); simp only [begins] at h8 k3; omega
        · exact h.symm
        · have a1 := sm (show m + 1 ≤ n from h); have := two n; simp only [begins, stepsTo] at h8 k3 a1; have := two m; omega
      subst hmn
      rcases h9 with h9 | h9 | h9
      · -- the jump past the signal is taken only before the round's last step
        exfalso
        obtain ⟨n1, n2⟩ := nK _ h9 (by decide) (by decide)
        obtain ⟨m', x', q1, q2, q3, q4⟩ := stands (t := u) (by omega) hj.le hpj (by rw [h9]; decide) (by rw [e2, e3, h9]; exact s3)
        obtain rfl : m' = m := by omega
        have q4 : stp W u j = begins W u.1 m' + (x' + 2) := q4
        have hx : x' + 2 = lenAt W u.1 m' := by simp only [begins, stepsTo] at h8 q4; omega
        obtain ⟨m2, c1, c2⟩ := count_known (p0 := 2101) (p1 := 2108) (x := 7) (j := 0) (Q := 2109) (D := [(1974, 2094), (2110, 2377)]) (A := mmT) (by simp [loads7]) (t := u) (by unfold lp; rw [e2, e3]; rfl) hj.le hpj (by rw [h9]; exact hLk)
        obtain rfl : m2 = m' := by omega
        have c2 : W.ρ u j 16964 = 128 * lenAt W u.1 m2 := c2
        have h10 := (took_br hj h9 l1 l2).1 (by rw [h5]; decide)
        refine h10 ((uses_eval (σ := fun v => if v = 16964 then 128 * lenAt W u.1 m2 else lenAt W u.1 m2 - 2) (fun v hv => ?_) l3).trans (l4 _ (by rcases two m2 with h | h <;> rw [h] <;> decide)))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        have a1 := q3 129440 (by simp); have a2 := q3 129441 (by simp)
        rcases hv with rfl | rfl | rfl
        · rw [ite_eq_left rfl]; exact c2
        · rw [ite_eq_right (by decide), a1]; omega
        · rw [ite_eq_right (by decide), a2]; omega
      · exact (shun_first hu (L := [(2358, 2362, 2365)]) (by simpa using hbr) (2362, 2365) (by simp) j hj hpj h9 h5).elim
      · obtain ⟨n1, -⟩ := nK _ h9 (by decide) (by decide)
        exact .inl ⟨u, j, e1, e2, hj, hpi, h9, by omega⟩
  · have f1 : v.1.val = ld c := by rw [← h3.1]; exact e1
    have f2 : wp v = 6 := by rw [← h3.2]; exact e2
    have f3 : rk v = 0 := by unfold rk; rw [f1]; unfold ld; omega
    have hlt : g < begins W v.1 (n + 1) := by rw [← h3.1]; omega
    obtain ⟨g1, g2, g3⟩ := slow S (by omega) h4 (by rw [f1]; unfold ld; omega) hn hy hlt (by rw [f2, f3]; exact h5)
    exact .inr ⟨v, i, f1, f2, g1, g2, by omega⟩

/-- **The tokens' loader has said that it is through a round**, or a lane of it rests before the round's end. -/
theorem round_made (S : W.Stuck) {c c0 y : Nat} (hc : c < 148) (hcc : ld c0 = ld c) (hn : W.Posted c0 n 0 y) (hy : y ≠ 0) :
    (∃ (u : Thread k) (i : Nat), u.1.val = c ∧ wp u = 4 ∧ i < (W.runs u).length ∧ W.Past u (i + 1) ∧ W.pc u i = 1442 ∧ rnd W u i = n + 1) ∨ ∃ v i, v.1.val = c ∧ wp v = 4 ∧ W.Real v i ∧ W.InLoop v i ∧ stp W v i < begins W v.1 (n + 1) := by
  obtain ⟨t0, h1, h2, -⟩ := W.thread c 4 0 hc (by omega) (by decide)
  obtain ⟨u, hm, hu⟩ := first_there W t0
  have e1 : u.1.val = c := hm.1 ▸ h1
  have e2 : wp u = 4 := hm.2 ▸ h2
  have m4 : ∀ {v : Thread k}, wp v = 4 → (768 : Nat).testBit (2 * wp v + rk v) = true := fun h => by rw [h]; exact (by decide : ∀ r < 2, (768 : Nat).testBit (2 * 4 + r) = true) _ (rk_lt _)
  have rounds : ∀ {v : Thread k} {i : Nat} {x : Int}, wp v = 4 → i ≤ (W.runs v).length → W.Past v i → tab laRnd (W.pc v i) = some x → W.pc v i < 6503 → (cnt (W.st v) 1443 i : Int) - rnd W v i = x := fun {v i x} h4 hi hp hx hl => by
    have := vs_at laRnd_ok (by decide) (by decide) (m4 h4) shuns_nil hi hp hx hl
    rw [cntL_one, cntL_one] at this
    unfold rnd lp; rw [h4]; exact this
  rcases lacks S.toStopped (Ls := [1442]) (Bs := [1443]) laEnd_ok (by decide) (by decide) (by decide +kernel) (m4 e2) (shun_first hu (L := [(1399, 1403, 1419), (1432, 1436, 1443)]) (brs_of (by decide +kernel))) n with ⟨i, h3, h4, h5, h6⟩ | ⟨v, i, h3, h4, h5⟩
  · have h5 := List.mem_singleton.1 h5
    have hpi := h4.mono (Nat.le_succ i)
    have h7 := vs_at laEnd_ok.1 (by decide) (by decide) (m4 e2) (shun_first hu (L := [(1399, 1403, 1419), (1432, 1436, 1443)]) (brs_of (by decide +kernel))) h3.le hpi (x := 0) (by rw [h5]; decide) (by omega)
    have h8 := rounds e2 h3.le hpi (x := -1) (by rw [h5]; decide) (by omega)
    rw [cntL_one] at h6 h7; rw [cntL_one] at h7
    exact .inl ⟨u, i, e1, e2, h3, h4, h5, by omega⟩
  · have f1 : v.1.val = c := by rw [← h3.1]; exact e1
    have f2 : wp v = 4 := by rw [← h3.2]; exact e2
    have hcon : Con v := ⟨by omega, by omega⟩
    have hcv : ld c0 = ld v.1 := by rw [f1]; exact hcc
    rw [cntL_one] at h5
    have h65 := stand_lt h4
    have done : W.Real v i → W.InLoop v i → stp W v i < begins W v.1 (n + 1) := fun hR hL => by
      rcases loop_step (by omega) hR hL with ⟨h6, h7⟩ | ⟨-, m, _, h6, -, -, -, h7⟩
      · have h8 := rounds f2 h4.lt.le h4.past (x := 0) (by rw [h6]; unfold lp; rw [f2]; exact (by decide : ∀ r < 2, tab laRnd (lpOf 4 r).K = some 0) _ (rk_lt v)) h65.2
        have h9 := steps_mono (N := lenAt W v.1) (show rnd W v i ≤ n by omega)
        have := len_pos W v.1 n
        simp only [begins, stepsTo] at h7 h9 ⊢; omega
      · obtain ⟨x, hx, hx1⟩ : ∃ x, tab laRnd (W.pc v i) = some x ∧ -1 ≤ x := by
          have key : ∀ q ∈ taskLs, (roleAt q).testBit 8 = true ∨ (roleAt q).testBit 9 = true → ∃ x, tab laRnd q = some x ∧ -1 ≤ x := by
            have : (taskLs.all fun q => !((roleAt q).testBit 8 || (roleAt q).testBit 9) || match tab laRnd q with | some x => decide (-1 ≤ x) | none => false) = true := by decide +kernel
            intro q hq hr
            have h := List.all_eq_true.1 this q hq
            have hb : ((roleAt q).testBit 8 || (roleAt q).testBit 9) = true := by simpa using hr
            rw [hb, Bool.not_true, Bool.false_or] at h
            cases hx : tab laRnd q with
            | none => rw [hx] at h; cases h
            | some x => rw [hx] at h; exact ⟨x, rfl, of_decide_eq_true h⟩
          have h8 := role h4.lt h4.past h65
          rw [f2] at h8
          exact key _ hR.1 (by have := rk_lt v; rcases (by omega : rk v = 0 ∨ rk v = 1) with h | h <;> rw [h] at h8 <;> [exact .inl h8; exact .inr h8])
        have h8 := rounds f2 h4.lt.le h4.past hx h65.2
        have h9 := steps_mono (N := lenAt W v.1) (show m + 1 ≤ n + 1 by omega)
        simp only [begins] at h7 ⊢; omega
    rcases con_where S hcon h4 with ⟨h6, h7⟩ | h6 | ⟨h6, h7, h8⟩
    · have hR : W.Real v i := ⟨by rw [h6]; unfold lp; rw [f2]; exact (by decide : ∀ r < 2, (lpOf 4 r).K ∈ taskLs) _ (rk_lt v), h7⟩
      exact .inr ⟨v, i, f1, f2, hR, .inl h6, done hR (.inl h6)⟩
    · exfalso
      obtain ⟨j, m, j1, j2, j3, j4⟩ := gone_far S hcon h4 h6 hcv hn hy
      have hb : W.pc v j = 1226 := by rw [j2, f2]; rfl
      have h7 := rounds f2 (show j ≤ _ by have := h4.lt; omega) (h4.past.mono j1.le) (x := -1) (by rw [hb]; decide) (by omega)
      have h8 := (W.way v).cnt_mono (K := 1443) j1.le
      omega
    · exact .inr ⟨v, i, f1, f2, ⟨h7, h8⟩, .inr h6, done ⟨h7, h8⟩ (.inr h6)⟩
end World
end Lachesis.MegaMoeEightGpus
