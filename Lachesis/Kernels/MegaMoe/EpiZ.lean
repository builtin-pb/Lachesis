import Kernels.MegaMoe.EpiM3

/-! # What the epilogue has written in the device's memory when its task is over -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k}

/-- The lines that write there in a task: the scales and rows of the first matrix's results, and the second's results. -/
def devL : List Nat := [3605, 4241, 4880] ++ rowCp ++ outG.map (·.1)
theorem dev_lines : ∀ p ∈ devL, p ∉ barLs 2 ∧ 24 ≤ p ∧ (p ∉ rowCp → match line p with | (none, .st .weak (.sp .global) ..) => True | _ => False) ∧ (p ∈ rowCp → ∃ r < 2, (p, 7, r) ∈ useL) := by
  have h : (devL.all fun p => !inB (barLs 2) p && Nat.ble 24 p && (inB rowCp p || match line p with | (none, .st .weak (.sp .global) ..) => true | _ => false) && (!inB rowCp p || (List.range 2).any fun r => useL.any fun x => decide (x = (p, 7, r)))) = true := by decide +kernel
  intro p hp
  have := List.all_eq_true.1 h p hp
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, ble_dec, decide_eq_true_eq] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  refine ⟨?_, h2, fun h => ?_, fun h => ?_⟩
  · intro h; rw [inB_iff.2 h] at h1; cases h1
  · have h3 := h3.resolve_left fun h' => h (inB_iff.1 h')
    split at h3
    · trivial
    · cases h3
  · obtain ⟨r, h5, h6⟩ := List.any_eq_true.1 (h4.resolve_left fun h' => by rw [inB_iff.2 h] at h'; cases h')
    obtain ⟨x, h7, h8⟩ := List.any_eq_true.1 h6
    exact ⟨r, List.mem_range.1 h5, (of_decide_eq_true h8) ▸ h7⟩

theorem own_lt {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} (h : W.H.ev e = .own t (t, i) j y) : i < (W.runs t).length := by
  obtain ⟨_, n, rc, g1, g2, -⟩ := own_pos h; cases g1; exact (List.getElem?_eq_some_iff.1 g2).1

/-- **What a line wrote in a task is out of its proxy and over for whoever is behind the task's last barrier.** -/
theorem task_over {x e : W.E} {u t : Thread k} {iu i j : Nat} {y : Ev Loc} (hx : W.Of x u iu) (hob : W.H.obj x = false) (hl : W.pc u iu ∈ devL) (hwu : 8 ≤ wp u) (he : W.H.ev e = .own t (t, i) j y) (hc : u.1.val = t.1.val) (hwt : 8 ≤ wp t) (ht : W.H.tcgen05 e = false) (hlt : tk W u iu < tk W t i) :
    ∃ f, W.H.BaseCause x f ∧ W.H.Surfaces x f ∧ W.H.BasePath f e := by
  obtain ⟨n1, h24, n2, n3⟩ := dev_lines _ hl
  have wu : 8 ≤ wp u ∧ wp u < 16 := ⟨hwu, W.wp_lt u⟩
  have wt' : 8 ≤ wp t ∧ wp t < 16 := ⟨hwt, W.wp_lt t⟩
  obtain ⟨i0, j0, y0, h1, h2⟩ := hx
  have hil := own_lt h1
  have hr := List.getElem?_eq_getElem hil
  -- an event of the thread's own is its own surface
  have own : x = i0 → W.H.tcgen05 x = false → W.H.proxy x = .generic → _ := fun h ht0 hp0 => by
    subst h
    exact (⟨x, ⟨x, .refl, .refl⟩, .inl hp0, bar_cross (b := 2) h1 he hc (late_two wu) (late_two wt') n1 hlt ht0 ht⟩ : ∃ f, W.H.BaseCause x f ∧ W.H.Surfaces x f ∧ W.H.BasePath f e)
  by_cases hfa : y0 = .fail
  · subst hfa
    rcases h2 with h2 | h2
    · exact own h2 (by simp [Exec.tcgen05, h2, h1]) (by rw [h2]; exact proxy_own h1 (by simp))
    · exfalso
      obtain ⟨b, hb⟩ : ∃ b, W.H.ev x = .unit i0 b := by
        unfold Exec.issueOf at h2; split at h2
        · rename_i b hb; cases h2; exact ⟨b, hb⟩
        · cases h2
      obtain ⟨t', n, u', j', rc', b0, x', c1, c2, c3, c4, -⟩ := unit_pos hb
      rw [h1] at c3; cases c3
      obtain ⟨un, c5, -⟩ := Option.bind_eq_some_iff.1 c2
      rcases (W.nx c1).next with hv | hf
      · by_cases hcp : W.pc u iu ∈ rowCp
        · obtain ⟨r, -, hu⟩ := n3 hcp
          obtain ⟨_, _, _, rfl, -⟩ := cp_rec c1 (past_of h1) hv hu rfl
          cases u' with
          | zero => cases c4
          | succ u' => simp at c4
        · have := n2 hcp
          split at this
          · rename_i a xs hln
            obtain ⟨told, pick, h⟩ := (W.nx c1).step_of hln hv
            simp only [Instr.step] at h
            replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
            replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
            replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
            obtain rfl := (Prod.mk.inj (Option.some.inj h)).1
            simp at c5
          · exact this
      · rw [((W.nx c1).fails rfl hf).1] at c5; simp at c5
  have hv := valid_of_ev h1 hfa hr
  by_cases hcp : W.pc u iu ∈ rowCp
  · obtain ⟨r, -, hu⟩ := n3 hcp
    obtain ⟨ls, ld, v, hrc, -⟩ := cp_rec hr (past_of h1) hv hu rfl
    have hy : y0 = .issue .bulkGroup ∧ j0 = 0 := by
      obtain ⟨i', n, rc', c1, c2, c3⟩ := own_pos h1
      cases c1
      obtain rfl := Option.some.inj (hr.symm.trans c2)
      rw [hrc] at c3
      cases j0 with
      | succ j0 => simp at c3
      | zero =>
        cases n with
        | zero => simp at c3; exact ⟨c3.symm, rfl⟩
        | succ n => simp at c3
    obtain ⟨rfl, rfl⟩ := hy
    rcases h2 with h2 | h2
    · exact own h2 (by simp [Exec.tcgen05, h2, h1, AsyncOp.tcgen05, AsyncOp.committed]) (by rw [h2]; exact proxy_own h1 (by simp))
    · obtain ⟨_, -, _, _, _, q, -, -, -, -, a3⟩ := bar_past (b := 2) (n := tk W u iu) (own_lt he).le (past_of he) (late_two wt') hlt
      obtain ⟨im, _, _, l1, l2, l3, l4, -, -, -⟩ := bar_heard a3 (Nat.lt_succ_self _) hc (late_two wu)
      obtain ⟨iw, -, w0, w, w1, w2, -, w3⟩ := drained h1 rfl hcp l1 l2 l3 l4
      have hcx := w3 x h2 hob
      exact ⟨w, hcx.reach, .inr (.inr (.inr ⟨⟨i0, h2, by simp [Exec.asyncOp, h1, AsyncOp.bulk]⟩, hcx, .inr fun t r k n => by rw [w1]; simp⟩)),
        bar_cross (b := 2) w1 he hc (late_two wu) (late_two wt') (by rw [w0]; decide) (by change tk W u iw < tk W t i; rw [w2]; exact hlt) (by simp [Exec.tcgen05, w1]) ht⟩
  · have := n2 hcp
    split at this
    swap
    · exact this.elim
    rename_i a xs hln
    obtain ⟨told, pick, h⟩ := (W.nx hr).step_of hln hv
    simp only [Instr.step] at h
    replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
    have hrc := (Prod.mk.inj (Option.some.inj h)).1
    obtain ⟨i', n, rc', c1, c2, c3⟩ := own_pos h1
    cases c1
    obtain rfl := Option.some.inj (hr.symm.trans c2)
    rcases h2 with h2 | h2
    · rw [← hrc] at c3
      cases j0 with
      | succ j0 => simp at c3
      | zero =>
        obtain ⟨⟨fp, z⟩, -, c6⟩ := List.mem_map.1 (List.mem_of_getElem? (show ((_ : List (Ev Loc)))[n]? = some y0 from c3))
        subst c6
        exact own h2 (by simp [Exec.tcgen05, h2, h1]) (by rw [h2]; exact proxy_own h1 (by simp))
    · exfalso
      obtain ⟨b, hb⟩ : ∃ b, W.H.ev x = .unit i0 b := by
        unfold Exec.issueOf at h2; split at h2
        · rename_i b hb; cases h2; exact ⟨b, hb⟩
        · cases h2
      obtain ⟨t', n', u', j', rc', b0, x', d1, d2, d3, -⟩ := unit_pos hb
      rw [h1] at d3; cases d3
      obtain rfl := Option.some.inj (hr.symm.trans d1)
      rw [← hrc] at d2; simp at d2

/-! ## Rounds and tasks -/

theorem rnd_is {t : Thread k} (h : 8 ≤ wp t) (i : Nat) : World.rnd W t i = cnt (W.st t) 2918 i := by unfold World.rnd; rw [epi_lp h]
/-- A lane at a line of a task has heard of one task more than its block has put behind it. -/
theorem rnd_line {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i ∈ devL) : World.rnd W t i = tk W t i + 1 ∧ 8 ≤ wp t := by
  have h1 : ∀ p ∈ devL, 2960 ≤ p ∧ p < 4899 ∨ 4924 ≤ p ∧ p < 5391 := by decide
  have h1 := h1 _ hl
  have hw := epi_warp hi hp (by omega)
  exact ⟨(rnd_is hw i).trans (task_no hi.le (by omega)), hw⟩
/-- At the mark of a slice its task is behind the block. -/
theorem rnd_mark {i : Nat} (hi : i ≤ (W.runs t).length) (hw : 8 ≤ wp t) (h : 4904 ≤ W.pc t i ∧ W.pc t i < 4924 ∨ W.pc t i = 5394) : World.rnd W t i = tk W t i := by
  rw [rnd_is hw]
  have h2 := (W.way t).pot tasksT hi (a := 0) (by change W.pc t i < len; unfold len; omega) (by
    change tab _ (W.pc t i) = _
    rcases h with h | h
    · simp only [tab, ble_dec, blt_dec, show ¬ W.pc t i < 248 by omega, show ¬ W.pc t i < 1177 by omega, show ¬ W.pc t i < 1189 by omega, show ¬ W.pc t i < 2738 by omega, show ¬ W.pc t i < 2919 by omega, show ¬ W.pc t i < 4904 by omega, show 4904 ≤ W.pc t i by omega, show W.pc t i < 4924 by omega, decide_true, decide_false, Bool.and_false, Bool.and_true, Bool.cond_false, Bool.cond_true]
    · rw [h]; decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h2
  change _ = cntL [4903, 5393, 5406, 5419] _ _
  rw [Epi.cntL_cons (by decide), Epi.cntL_cons (by decide), Epi.cntL_cons (by decide), Epi.cntL_cons (by decide), Epi.cntL_nil]
  omega

/-- **The first matrix's results are written when their slice is marked**: every write of the bulk copies and of the stores of scales that the epilogue's warps of a block made in the round is out of its proxy, and before the add at line 4918 that marks it. -/
theorem mid_done {x a : W.E} {u t : Thread k} {iu i ja : Nat} {ya : Ev Loc} (hx : W.Of x u iu) (hob : W.H.obj x = false) (hl : W.pc u iu ∈ [3605, 4241, 4880, 3622, 4257, 4896]) (ha : W.H.ev a = .own t (t, i) ja ya) (hpc : W.pc t i = 4918) (hc : u.1.val = t.1.val) (hr : World.rnd W u iu = World.rnd W t i) :
    ∃ f, W.H.BaseCause x f ∧ W.H.Surfaces x f ∧ W.H.BasePath f a := by
  have hl' : W.pc u iu ∈ devL := by
    have : ∀ p ∈ [3605, 4241, 4880, 3622, 4257, 4896], p ∈ devL := by decide
    exact this _ hl
  obtain ⟨i0, j0, y0, h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := rnd_line (own_lt h1) (past_of h1) hl'
  have hw : 8 ≤ wp t := epi_warp (own_lt ha) (past_of ha) (by omega)
  have h5 := rnd_mark (own_lt ha).le hw (by omega)
  refine task_over ⟨i0, j0, y0, h1, h2⟩ hob hl' h4 ha hc hw ?_ (by omega)
  by_cases hy : ya = .fail
  · subst hy; simp [Exec.tcgen05, ha]
  · obtain ⟨-, _, _, _, _, -, -, h6⟩ := mark_ev ha hy hpc
    simp [Exec.tcgen05, h6]

end Lachesis.MegaMoe.Epi
