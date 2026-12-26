import Kernels.MegaMoe.EpiP

/-! # A lane of the epilogue does each store of a round once, and before the round's barrier -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k}

/-- What a thread does between the barrier that ends a task and its next task. -/
def tailL : List (Nat × Nat) := [(4904, 4924), (5394, 5395)]
theorem tails : (tailL.all fun (a, b) => (List.range (b - a)).all fun j => (match cutOf (a + j) with | some _ => predT (a + j) | none => [a + j - 1]).all fun p => opens p || within tailL p) = true ∧ (useL.all fun x => !within tailL x.1) = true := by decide +kernel
/-- Within a task a thread goes down the text, but for the three loops over scales. -/
theorem downs : ((List.range 2500).all fun j => let q := 2900 + j; match tab segT q with
  | some _ => (match cutOf q with | some _ => predT q | none => [q - 1]).all fun p => opens p || Nat.blt p q || (Nat.beq p 3611 && Nat.beq q 3590) || (Nat.beq p 4245 && Nat.beq q 4223) || (Nat.beq p 4884 && Nat.beq q 4862) || (within tailL p && Nat.beq q 2910)
  | none => true) = true := by decide +kernel
theorem uses_out : (useL.all fun x => Nat.beq x.2.1 3 || !within [(3590, 3612), (4223, 4246), (4862, 4885)] x.1) = true := by decide +kernel

/-- A task's gate is its last. -/
theorem gate_one {s s' i : Nat} (hi : i ≤ (W.runs t).length) (hs : s < i) (hs' : s' < i) (h1 : opens (W.pc t s) = true) (h2 : opens (W.pc t s') = true) (h : cntL (barLs 2) (W.st t) (s + 1) = cntL (barLs 2) (W.st t) (s' + 1)) : s' ≤ s := by
  by_contra hc
  have hcase : W.pc t s' = 2909 ∨ W.pc t s' ∈ barLs 2 := by
    simp only [opens, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at h2
    change _ ∨ W.pc t s' ∈ [4903, 5393, 5406, 5419]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  rcases hcase with h3 | h3
  · have he := early_all (W := W) (t := t) (i := s') (by omega) (by rw [h3]; decide)
    have h4 := he s (by omega)
    have h5 : W.pc t s = 2909 := by
      simp only [opens, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at h1
      rcases h1 with h1 | h1 | h1
      · exact h1
      all_goals exfalso; rw [h1] at h4; revert h4; decide
    have h6 := he (s + 1) (by omega)
    have h7 : W.pc t (s + 1) = 2910 := by
      have hg := (W.way t).goes (i := s) (by omega)
      change W.pc t (s + 1) = len ∨ W.pc t (s + 1) ∈ Warp.succs (W.pc t s) (line (W.pc t s)).1 (line (W.pc t s)).2 ∧ _ at hg
      rw [h5] at hg
      rcases hg with hg | ⟨hg, -⟩
      · rw [hg] at h6; exact absurd h6 (by decide)
      · rw [show Warp.succs 2909 (line 2909).1 (line 2909).2 = [2910] by decide +kernel] at hg; exact List.mem_singleton.1 hg
    rw [h7] at h6; revert h6; decide
  · have h4 := cntL_mono (L := barLs 2) (st := W.st t) (show s + 1 ≤ s' by omega)
    rw [cntL_step (i := s'), ite_eq_left (show (W.st t s').pc ∈ barLs 2 from h3)] at h; omega

/-- **A line of a task, no loop's, is passed once in it.** -/
theorem once {i i' p : Nat} (hi : i < (W.runs t).length) (hi' : i' < (W.runs t).length) (hpc : W.pc t i = p) (hpc' : W.pc t i' = p) (hs : (tab segT p).isSome) (ho : within [(3590, 3612), (4223, 4246), (4862, 4885)] p = false) (ht : within tailL p = false) (h : cntL (barLs 2) (W.st t) i = cntL (barLs 2) (W.st t) i') : i = i' := by
  suffices key : ∀ {i i'}, i' < (W.runs t).length → W.pc t i = p → W.pc t i' = p → cntL (barLs 2) (W.st t) i = cntL (barLs 2) (W.st t) i' → ¬i < i' by
    have h1 := key hi' hpc hpc' h
    have h2 := key hi hpc' hpc h.symm
    omega
  clear hi hi' hpc hpc' h i i'
  intro i i' hi' hpc hpc' h hlt
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨s, g1, g2, g3, -, -⟩ := placed (W := W) (t := t) (i := i) (by omega) (by rw [hpc]; exact ha)
  obtain ⟨s', f1, f2, f3, -, f5⟩ := placed (W := W) (t := t) (i := i') hi'.le (by rw [hpc']; exact ha)
  have hs' : s' ≤ s := gate_one hi'.le (by omega) f1 g2 f2 (by omega)
  have key : ∀ m, i < m → m ≤ i' → p < W.pc t m ∧ within tailL (W.pc t m) = false := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      intro h1 h2
      have hsome : (tab segT (W.pc t (m + 1))).isSome := by
        rcases Nat.lt_or_eq_of_le h2 with h3 | h3
        · exact f5 _ (by omega) h3
        · rw [h3, hpc']; exact hs
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hsome
      have hr := seg_in hb
      have hc := (W.way t).came (by omega) (seg_len hb)
      have h4 := List.all_eq_true.1 downs (W.pc t (m + 1) - 2900) (List.mem_range.2 (by omega))
      dsimp only at h4
      rw [show 2900 + (W.pc t (m + 1) - 2900) = W.pc t (m + 1) by omega, hb] at h4
      have h5 := List.all_eq_true.1 h4 _ hc.2
      change (opens (W.pc t m) || _ || _ || _ || _ || (within tailL (W.pc t m) && _)) = true at h5
      obtain ⟨hle, htm⟩ : p ≤ W.pc t m ∧ within tailL (W.pc t m) = false := by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h1) with h6 | h6
        · exact ⟨(ih h6 (by omega)).1.le, (ih h6 (by omega)).2⟩
        · rw [← h6, hpc]; exact ⟨le_rfl, ht⟩
      have hno : opens (W.pc t m) = false := by
        cases h6 : opens (W.pc t m) with
        | false => rfl
        | true =>
          exfalso
          have h7 : (tab segT (W.pc t m)).isSome := by
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h1) with h8 | h8
            · exact f5 _ (by omega) (by omega)
            · rw [← h8, hpc]; exact hs
          have h8 : ∀ q ∈ [2909, 4903, 5393], tab segT q = none := by decide
          rw [h8 _ (by unfold opens at h6; exact inB_iff.1 h6)] at h7; cases h7
      have hnt : within tailL (W.pc t (m + 1)) = false := by
        cases h6 : within tailL (W.pc t (m + 1)) with
        | false => rfl
        | true =>
          exfalso
          obtain ⟨⟨a', b'⟩, h7, h8⟩ := List.any_eq_true.1 h6
          simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h8
          have h9 := List.all_eq_true.1 (List.all_eq_true.1 tails.1 _ h7) (W.pc t (m + 1) - a') (List.mem_range.2 (by omega))
          rw [show a' + (W.pc t (m + 1) - a') = W.pc t (m + 1) by omega] at h9
          have h10 := List.all_eq_true.1 h9 _ hc.2
          change (opens (W.pc t m) || within tailL (W.pc t m)) = true at h10
          rw [hno, htm] at h10; cases h10
      refine ⟨?_, hnt⟩
      rw [htm] at h5
      simp only [hno, Bool.false_or, Bool.false_and, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, blt_dec, decide_eq_true_eq] at h5
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, Bool.and_eq_false_iff, ble_dec, blt_dec, decide_eq_false_iff_not] at ho
      rw [show (W.st t m).pc = W.pc t m from rfl] at h5
      omega
  have := (key i' hlt le_rfl).1
  rw [hpc'] at this; omega

/-! ## Before the barrier -/

/-- Where the lanes that store at line `p` and the others are together again. -/
def jn (p : Nat) : Nat := bif (cutOf (p + 1)).isSome then p + 1 else p + 2
def visOk (x : Nat × Nat × Nat) : Bool := !puts x.2.1 || wgLs.all fun B => !(decide (tab segT B = tab segT x.1) && (if two x.2.1 then within path2 B else within path1 B)) ||
  (if Nat.beq x.2.1 5 || Nat.beq x.2.1 6 then domOk x.1 [(x.1 + 1, B + 1)] && Nat.blt x.1 B else
    let q := jn x.1; let b := bif Nat.beq x.2.1 0 then x.1 - 1 else q - 3
    domOk q [(q + 1, B + 1)] && Nat.blt q B && decide (predT q = [b, q - 1]) && (cutOf q).isSome && Nat.ble (headOf (q - 1)) x.1 && Nat.blt b x.1 && Nat.ble x.1 (q - 1) && match line b with
      | (some (g, true), .bra q') => Nat.beq q q' && (look (bankAt b) g).any fun c => Nat.ble 24 b && tryAt b c fun w _ l _ v => Nat.beq v 0 || !comes x.2.1 w l
      | _ => false) &&
  (List.range (B - x.1)).all fun j => !inB (barLs 2) (x.1 + j)
theorem vis_ok : (useL.all visOk) = true := by decide +kernel

/-- **A lane that stands at a round's barrier has done the round's stores.** -/
theorem visited {iu p kd r : Nat} {a : Int} (hi : iu < (W.runs t).length) (hp : W.Past t iu) (hb : W.pc t iu ∈ wgLs) (hs : tab segT (W.pc t iu) = some a) (hx : (p, kd, r) ∈ useL) (hw : puts kd = true) (hsp : tab segT p = some a)
    (hpath : if two kd then within path2 (W.pc t iu) = true else within path1 (W.pc t iu) = true) (hc : comes kd (wp t) (ln t) = true) : ∃ j < iu, W.pc t j = p ∧ cntL (barLs 2) (W.st t) j = cntL (barLs 2) (W.st t) iu := by
  have T := W.way t
  have h := List.all_eq_true.1 vis_ok _ hx
  unfold visOk at h
  simp only [hw, Bool.not_true, Bool.false_or] at h
  have h := List.all_eq_true.1 h _ hb
  have hcond : (decide (tab segT (W.pc t iu) = tab segT p) && (if two kd then within path2 (W.pc t iu) else within path1 (W.pc t iu))) = true := by
    rw [hs, hsp, decide_eq_true rfl, Bool.true_and]
    split at hpath <;> rename_i h2 <;> simp only [h2, ite_true, Bool.false_eq_true, ite_false] <;> exact hpath
  rw [hcond, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨h, hno⟩ := h
  have hlen : W.pc t iu < len := T.pc_lt hi
  -- a record at the line, with nothing but the stretch up to the barrier in between
  have fin : ∀ {j : Nat}, j < iu → W.pc t j = p → (∀ m, j ≤ m → m < iu → p ≤ W.pc t m ∧ W.pc t m < W.pc t iu + 1) → (∀ m, j < m → m < iu → W.pc t m ≠ W.pc t iu) → ∃ j < iu, W.pc t j = p ∧ cntL (barLs 2) (W.st t) j = cntL (barLs 2) (W.st t) iu := fun {j} h1 h2 h3 h4 => by
    refine ⟨j, h1, h2, ?_⟩
    have key : ∀ m, j ≤ m → m ≤ iu → cntL (barLs 2) (W.st t) m = cntL (barLs 2) (W.st t) j := by
      intro m h5
      induction m, h5 using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ m h5 ih =>
        intro h6
        rw [cntL_step, ih (by omega), ite_eq_right]; · rfl
        intro h7
        obtain ⟨h8, h9⟩ := h3 m h5 (by omega)
        have h10 : W.pc t m ≠ W.pc t iu := by
          rcases Nat.lt_or_eq_of_le h5 with h10 | h10
          · exact h4 m h10 (by omega)
          · intro h11
            have : ∀ p ∈ barLs 2, p ∉ wgLs := by decide
            exact this _ (show W.pc t m ∈ barLs 2 from h7) (h11 ▸ hb)
        have h11 := List.all_eq_true.1 hno (W.pc t m - p) (List.mem_range.2 (by omega))
        rw [show p + (W.pc t m - p) = W.pc t m by omega, inB_iff.2 h7] at h11; cases h11
    exact (key iu h1.le le_rfl).symm
  -- the barrier's own line is not passed in between, as the line behind it is not in the stretch
  have noB : ∀ {q j : Nat}, (∀ m, j < m → m ≤ iu → within [(q + 1, W.pc t iu + 1)] (W.pc t m) = true) → ∀ m, j < m → m < iu → W.pc t m ≠ W.pc t iu := fun {q j} h1 m h2 h3 h4 => by
    have h5 := h1 (m + 1) (by omega) (by omega)
    have hg := T.goes (i := m) (by omega)
    change W.pc t (m + 1) = len ∨ W.pc t (m + 1) ∈ Warp.succs (W.pc t m) (line (W.pc t m)).1 (line (W.pc t m)).2 ∧ _ at hg
    rw [h4] at hg
    have hsu : ∀ p ∈ wgLs, Warp.succs p (line p).1 (line p).2 = [p + 1] := by decide +kernel
    rw [hsu _ hb] at hg
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h5
    rcases hg with hg | ⟨hg, -⟩
    · omega
    · rw [List.mem_singleton] at hg; omega
  have wb : ∀ {q}, q < W.pc t iu → within [(q + 1, W.pc t iu + 1)] (W.pc t iu) = true := fun h => by
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega
  split at h
  · rw [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h
    obtain ⟨j, h1, h2, h3⟩ := T.since_dom h.1 hi.le (wb h.2) hlen
    have h2 : W.pc t j = p := h2
    refine fin h1 h2 (fun m h4 h5 => ?_) (noB h3)
    rcases Nat.lt_or_eq_of_le h4 with h6 | rfl
    · have := h3 m h6 h5.le
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
      change _ ≤ (W.st t m).pc ∧ (W.st t m).pc < _; omega
    · rw [h2]; have := h.2; omega
  · generalize hq : jn p = q at h
    generalize hbr : (bif Nat.beq kd 0 then p - 1 else q - 3) = b at h
    simp only [Bool.and_eq_true, blt_dec, ble_dec, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    obtain ⟨j, f1, f2, f3⟩ := T.since_dom h1 hi.le (wb h2) hlen
    have f2 : W.pc t j = q := f2
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := by
      cases j with
      | zero => exfalso; have h9 : W.pc t 0 = 0 := T.pc0; omega
      | succ m => exact ⟨m, rfl⟩
    have hm : m < (W.runs t).length := by omega
    have h9 := came_from W hm f2 (by omega) h4
    rw [h3] at h9
    have h10 : W.pc t m = q - 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h9
      rcases h9 with h9 | h9
      · exfalso
        split at h8
        swap
        · cases h8
        rename_i g q' hln
        simp only [Bool.and_eq_true, Option.any_eq_true, ble_dec, decide_eq_true_eq] at h8
        obtain ⟨h11, c, h12, h13, h14⟩ := h8
        have h15 := (took_br hm h9 hln h12).1 (by rw [f2]; omega)
        obtain ⟨σ, h16, -⟩ := tried hm (hp.mono (by omega)) (by omega) (by rw [h9]; exact h14)
        rw [hc] at h16
        simp only [Bool.not_true, Bool.or_false, Nat.beq_eq] at h16
        exact h15 h16
      · exact h9
    obtain ⟨g1, g2⟩ := T.stretch (i := m) hm.le h10 (by omega)
    have g3 := g2 (q - 1 - p) (by omega)
    have g3 : W.pc t (m - (q - 1 - p)) = p := by change (W.st t _).pc = p; rw [g3]; omega
    refine fin (j := m - (q - 1 - p)) (by omega) g3 (fun m' h11 h12 => ?_) (fun m' h11 h12 h13 => ?_)
    · by_cases h14 : m' ≤ m
      · have := g2 (m - m') (by omega)
        rw [show m - (m - m') = m' by omega] at this
        change _ ≤ (W.st t m').pc ∧ (W.st t m').pc < _; omega
      · by_cases h15 : m' = m + 1
        · rw [h15, f2]; omega
        · have := f3 m' (by omega) h12.le
          simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
          change _ ≤ (W.st t m').pc ∧ (W.st t m').pc < _; omega
    · by_cases h14 : m' ≤ m
      · have := g2 (m - m') (by omega)
        rw [show m - (m - m') = m' by omega] at this
        change (W.st t m').pc = _ at h13; omega
      · by_cases h15 : m' = m + 1
        · rw [h15, f2] at h13; omega
        · exact noB f3 m' (by omega) h12 h13
end Lachesis.MegaMoe.Epi
