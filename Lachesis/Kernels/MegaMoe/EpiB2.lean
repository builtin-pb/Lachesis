import Kernels.MegaMoe.EpiB1
import Kernels.MegaMoe.LackR8
import Kernels.MegaMoe.OthersH

/-! # What the epilogue's barriers lack

A lane that halts at a barrier of the epilogue lacks another warp. If none halted earlier, each warp would have come: who has left the loop has been through the round, who halts in a later round has passed the block's last barrier of this one, and who halts further on in the round has passed as many barriers of the half, since the rounds of a task are as many for each lane of the half. -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t v : Thread k} {i iv : Nat}

/-- In a stopped run nobody has stopped in the opening. -/
theorem past0 (S : W.Stopped) : Past0 W := fun {t i} hs =>
  have hr : W.pc t i ≠ 5923 → W.Rests t i := fun h => hs.resolve_right fun h1 => h h1.2.2
  ⟨(stand_open S told_all_right hs).le, fun h => no_first S told_all_right (.inr h) (hr (by omega)), fun h => no_1199 S told_all_right h (hr (by omega))⟩

/-- **Whole warps come to one of the lines `L`** where they meet, if all who stand elsewhere than at a meeting have. -/
theorem all_comeL (S : W.Stopped) {P : Thread k → Prop} (hP : ∀ {t u}, Mate t u → P t → P u) {L : List Nat} (hN : L.Nodup) (hL : ∀ K ∈ L, together K = true ∧ (line K).2.mask.isSome = true ∧ K ≠ 5923) {n : Nat}
    (H : ∀ {t i}, P t → W.Stands t i → n < cntL L (W.st t) i ∨ W.pc t i ∈ L ∧ cntL L (W.st t) i = n) (t : Thread k) (ht : P t) :
    ∃ i < (W.runs t).length, W.Past t i ∧ W.pc t i ∈ L ∧ cntL L (W.st t) i = n ∧ (W.Done t i ∨ W.Rests t i) := by
  have over : ∀ {t F}, F ≤ (W.runs t).length → W.Past t F → n < cntL L (W.st t) F → ∃ i < (W.runs t).length, W.Past t i ∧ W.pc t i ∈ L ∧ cntL L (W.st t) i = n ∧ (W.Done t i ∨ W.Rests t i) := fun {t F} h1 h2 h3 => by
    obtain ⟨j, g1, g2, g3⟩ := cntL_nth h3
    exact ⟨j, by omega, h2.mono g1.le, g2, g3, .inl (h2 j g1)⟩
  have key : ∀ {t i}, P t → W.Stands t i → ∃ i < (W.runs t).length, W.Past t i ∧ W.pc t i ∈ L ∧ cntL L (W.st t) i = n ∧ (W.Done t i ∨ W.Rests t i) := fun {t i} ht hs => by
    rcases H ht hs with h | ⟨h, h'⟩
    · exact over hs.lt.le hs.past h
    · exact ⟨i, hs.lt, hs.past, h, h', .inr (hs.resolve_right fun h1 => (hL _ h).2.2 h1.2.2)⟩
  rcases S.stands t with ⟨h1, h2⟩ | ⟨i, j, a, h⟩
  · obtain ⟨j, g1, g2, -⟩ := (W.way t).nth (left_by told_all_right h1 h2)
    exact key ht (.inr ⟨g1, h1.mono g1.le, g2⟩)
  · by_cases hat : W.AtMeet t i a
    · obtain ⟨u, iu, ju, au, g1, g2, g3, g4⟩ := mate_halts S told_all_right _ h hat rfl
      have hle := cntL_les (st := W.st u) (st' := W.st t) (i := iu) (j := i) hN fun K hK => g4 K (hL K hK).1
      rcases H (hP g1 ht) (.inl ⟨_, _, g2, g3⟩) with h1 | ⟨h1, h2⟩
      · exact over h.lt.le h.past (h1.trans_le hle)
      · obtain ⟨i', h3, h4, h5⟩ := Rests.mates S ⟨g1.1.symm, g1.2.symm⟩ ⟨_, _, g2, g3⟩ (hL _ h1).2.1 h hat
        have e1 := cntL_les (st := W.st u) (st' := W.st t) (i := iu) (j := i') hN fun K hK => (h5 K (hL K hK).1).ge
        have h6 : (W.st t i').pc ∈ L := by rw [show (W.st t i').pc = W.pc u iu from h4]; exact h1
        refine over h.lt.le h.past ?_
        have := cntL_mono (L := L) (st := W.st t) (show i' + 1 ≤ i from h3)
        rw [cntL_step, ite_eq_left h6] at this
        omega
    · exact key ht (.inl ⟨_, _, h, hat⟩)

/-- **Nobody of a block has passed the last barrier of a task in which one rests** at a barrier of a half. -/
theorem no_ahead (h : W.Rests t i) (hb : W.pc t i ∈ wgLs) (hc : v.1.val = t.1.val) (h1 : 8 ≤ wp t ∧ wp t < 16) (h2 : 8 ≤ wp v ∧ wp v < 16) (hi : iv ≤ (W.runs v).length) (hp : W.Past v iv) : tk W v iv ≤ tk W t i := by
  by_contra hn
  obtain ⟨j, a, hh, -⟩ := h
  obtain ⟨_, -, _, _, _, q, -, -, -, -, g⟩ := bar_past (b := 2) (n := tk W t i) hi hp (late_two h2) (by change _ < cntL (barLs 2) _ _; change ¬ cntL (barLs 2) _ _ ≤ _ at hn; omega)
  obtain ⟨m, _, e, f1, f2, f3, f4, f5, -⟩ := bar_heard g (Nat.lt_succ_self _) hc.symm (late_two h1)
  change W.pc t m ∈ barLs 2 at f3
  change cntL (barLs 2) _ _ = cntL (barLs 2) _ _ at f4
  have h3 : m ≤ i := by rcases hh.last f5 with h | h <;> omega
  have h4 : m ≠ i := fun h => by rw [h] at f3; exact (by decide : ∀ p ∈ barLs 2, p ∉ wgLs) _ f3 hb
  have := cntL_mono (L := barLs 2) (st := W.st t) (show m + 1 ≤ i by omega)
  rw [cntL_step, ite_eq_left (show (W.st t m).pc ∈ barLs 2 from f3)] at this
  omega

theorem bars_freed : (conL.all fun (w, r) => Nat.blt w 8 || barsE.all fun p => freedAt w r p 0) = true := by decide +kernel
theorem epi_roles (t : Thread k) (h : 8 ≤ wp t) : exitB t = 2923 ∧ midL (wp t) (rk t) = [2918, 2940, 2965] ++ barsE := by
  have h4 : Nat.beq (wp t) 4 = false := by rw [beq_dec]; simp; omega
  have h5 : Nat.beq (wp t) 5 = false := by rw [beq_dec]; simp; omega
  have h6 : Nat.beq (wp t) 6 = false := by rw [beq_dec]; simp; omega
  unfold exitB exitOf midL
  rw [h4, h5, h6]; exact ⟨rfl, rfl⟩
theorem bars_in : ∀ p ∈ barsE, 2960 ≤ p ∧ p < 4904 ∨ 4924 ≤ p ∧ p < 5394 := by decide

/-- **How far the others are**: in a stopped run in which nobody lacks more than `t` does, who stands for good is in a later task, or in the same and at the same barrier or a later one. -/
theorem all_ahead (S : W.Stopped) (h : W.Real t i) (hp : W.pc t i ∈ barsE) (hw : 8 ≤ wp t) (hc : v.1.val = t.1.val) (hv : 8 ≤ wp v) (hs : W.Stands v iv)
    (H : ∀ u iu, W.Real u iu → 8 ≤ wp u → ld u.1 = ld t.1 → ¬(World.rnd W u iu < World.rnd W t i ∨ World.rnd W u iu = World.rnd W t i ∧ W.pc u iu ≠ 2918 ∧ W.pc u iu < W.pc t i)) :
    tk W t i < tk W v iv ∨ tk W v iv = tk W t i ∧ W.pc v iv ∈ barsE ∧ W.pc t i ≤ W.pc v iv ∧ (W.pc t i < 4904 ↔ W.pc v iv < 4904) := by
  have hts : W.Stands t i := .inl h.2
  have hin := bars_in _ hp
  have hct : World.Con t := ⟨by omega, by omega⟩
  have hcv : World.Con v := ⟨by omega, by omega⟩
  have hr : World.rnd W t i = tk W t i + 1 := (rnd_is hw i).trans (task_no hts.lt.le (by omega))
  have hL : Live W t.1 (tk W t i) := by
    refine live_at hct hts.lt.le hts.past ?_ rfl
    have h1 := con_all (P := fun w r => Nat.blt w 8 || barsE.all fun p => freedAt w r p 0) bars_freed W hct
    rw [show Nat.blt (wp t) 8 = false by rw [blt_dec]; simp; omega, Bool.false_or] at h1
    have := slot_freed hts.lt (List.all_eq_true.1 h1 _ hp)
    omega
  rcases stand_where (past0 S) hcv hs with h1 | ⟨h1, h2⟩
  · obtain ⟨n, j, g1, -, g3, g4, g5, -⟩ := exit_late hcv hs.lt hs.past h1 hL (by rw [hc])
    rw [(epi_roles v hv).1] at g4
    have g6 := (rnd_is hv j).symm.trans g5
    have g7 : cnt (W.st v) 2918 j = tk W v j + 1 := task_no (g3.le.trans hs.lt.le) (by omega)
    have g8 : tk W v j ≤ tk W v iv := cntL_mono g3.le
    left; omega
  · rw [(epi_roles v hv).2] at h1
    have h3 := H v iv h2 hv (by rw [hc])
    by_cases h4 : W.pc v iv = 2918
    · have h5 := (W.way v).pot tasksT hs.lt.le (a := 0) (by change W.pc v iv < len; rw [h4]; decide) (by change tab _ (W.pc v iv) = _; rw [h4]; decide)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h5
      have h6 : tk W v iv = cntL [4903, 5393, 5406, 5419] (W.st v) iv := rfl
      rw [cntL_cons (by decide), cntL_cons (by decide), cntL_cons (by decide), cntL_cons (by decide), cntL_nil] at h6
      have h7 := rnd_is (W := W) hv iv
      left; omega
    · have hb : W.pc v iv = 2940 ∨ W.pc v iv = 2965 ∨ W.pc v iv ∈ barsE := by
        rcases List.mem_append.1 h1 with h1 | h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; omega
        · exact .inr (.inr h1)
      have hin' : 2919 ≤ W.pc v iv ∧ W.pc v iv < 4904 ∨ 4924 ≤ W.pc v iv ∧ W.pc v iv < 5394 := by
        rcases hb with h | h | h
        · omega
        · omega
        · have := bars_in _ h; omega
      have h5 : World.rnd W v iv = tk W v iv + 1 := (rnd_is hv iv).trans (task_no hs.lt.le hin')
      rcases Nat.lt_or_ge (tk W t i) (tk W v iv) with h6 | h6
      · exact .inl h6
      · have h7 : tk W v iv = tk W t i := by omega
        have h8 : W.pc t i ≤ W.pc v iv := by omega
        have h9 : 3427 ≤ W.pc t i := (by decide : ∀ p ∈ barsE, 3427 ≤ p) _ hp
        have hb : W.pc v iv ∈ barsE := by rcases hb with h | h | h; exacts [by omega, by omega, h]
        exact .inr ⟨h7, hb, h8, ways_same hts.lt hs.lt hts.past hs.past (by rw [hc]) (by omega) hin (bars_in _ hb)⟩
end Lachesis.MegaMoe.Epi
