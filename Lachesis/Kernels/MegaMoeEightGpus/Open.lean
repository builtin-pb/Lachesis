import Kernels.MegaMoeEightGpus.Tm
import Kernels.MegaMoeEightGpus.Clu
import Kernels.MegaMoeEightGpus.Params

/-! # The opening goes well -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem early_sites : isAt 146 (.disp 116 32 0) [] (fun _ r _ _ => sa r 229760) = true ∧ isAt 146 (.reg 117) [] (fun _ _ _ _ => 512) = true := by decide +kernel
theorem early_lines : ((List.range 279).all fun p => (line p).2.mask.isNone || [23, 118, 119, 146, 191, 277, 278].any (Nat.beq p)) = true := by decide +kernel
theorem early_loads : ((List.range 279).all fun p => match line p with | (_, .ld _ (.sp .param) ..) => Nat.beq p 117 | _ => !infoLoad p && !Nat.beq p 3092) = true := by decide +kernel

namespace World

theorem weigh_le {t : Thread k} : ∀ {i}, i ≤ (W.runs t).length → W.Clean t i → weigh (W.st t) firsts i ≤ (W.st t i).meets := by
  have T := W.way t
  intro i
  induction i with
  | zero => intro _ _; simp [weigh, firsts, cnt]
  | succ i ih =>
    intro hi hc
    have hr : (W.runs t)[i]? = some (W.runs t)[i] := List.getElem?_eq_getElem (by omega)
    have N := T.nx (i := i) (by omega)
    rw [weigh_succ]
    have h1 := ih (by omega) fun h => hc (by omega)
    have h2 := N.mono
    by_cases h3 : 0 < wt firsts (W.st t i).pc
    · have h4 := List.all_eq_true.1 firsts_only.2 _ (List.mem_range.2 N.lt)
      rw [decide_eq_true h3] at h4
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h4
      have hf := hc (Nat.lt_succ_self i) hr h4.1
      have h5 := N.counts h4.1 hf
      have h6 : wt firsts (W.st t i).pc ≤ 1 := by
        have : ∀ p < 279, wt firsts p ≤ 1 := by decide +kernel
        exact this _ (by rw [← Nat.blt_eq]; exact h4.2)
      omega
    · omega

/-- The meetings of the opening. -/
def Early (t : Thread k) (n : Nat) : Prop := (n : Int) < dl (wp t)

theorem early_pc {t : Thread k} {i : Nat} (hs : skip (env k t) ≤ i) (hi : i < (W.runs t).length) (hp : W.Past t i) (hc : W.Clean t i) (he : Early t (W.st t i).meets) : W.pc t i < 279 := by
  by_contra h
  have h1 := past_dawn hs (le_of_lt hi) hp (by omega)
  have h2 := weigh_le (le_of_lt hi) hc
  unfold Early at he; omega

theorem early_valid (W : World k C) : ∀ {t : Thread k} {i : Nat} {r : Rec}, (W.runs t)[i]? = some r → (line (W.pc t i)).2.mask.isSome → Early t (W.st t i).meets → W.Past t i → W.Clean t i →
    Valid (env k t) (W.st t i) r (W.st t (i + 1)) ∧ Side (env k t) (W.st t i) r (line (W.pc t i)).2 := by
  intro t i r hr hm hS hp hc
  have hi : i < (W.runs t).length := (List.getElem?_eq_some_iff.1 hr).1
  have h1 := early_pc (past_skip hi.le hm) hi hp hc hS
  have h2 := List.all_eq_true.1 early_lines _ (List.mem_range.2 h1)
  rw [Bool.or_eq_true] at h2
  replace h2 := h2.resolve_left (by intro h; rw [Option.isNone_iff_eq_none] at h; rw [h] at hm; cases hm)
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at h2
  have N := W.nx hr
  have hclu := clu_at (le_of_lt hi) hc
  have cl : ∀ {p x}, W.pc t i = p → p < tlen → tab [(0, 119, 0), (119, 120, 1), (120, 278, 2), (278, 279, 3)] p = some x → ((W.st t i).clu : Int) = x := fun {p x} h3 h4 h5 => by
    rw [hclu]
    exact (W.way t).pot clu_pot (le_of_lt hi) (by rw [show (W.st t i).pc = p from h3]; exact h4) (by rw [show (W.st t i).pc = p from h3]; exact h5)
  rcases h2 with h3 | h3 | h3 | h3 | h3 | h3 | h3
  · have hl : line (W.st t i).pc = _ := (congrArg line h3).trans line23
    have hs : True := trivial
    exact ⟨N.meets_valid hl rfl rfl hs (W.set.lanes t), by rw [show line (W.pc t i) = _ from hl]; exact hs⟩
  · have hl : line (W.st t i).pc = _ := (congrArg line h3).trans (show line 118 = (none, .cluArrive .relaxed) from rfl)
    have hs : (W.st t i).clu % 2 = 0 := by have := cl h3 (by decide) (x := 0) (by decide); omega
    exact ⟨N.meets_valid hl rfl rfl hs (W.set.lanes t), by rw [show line (W.pc t i) = _ from hl]; exact hs⟩
  · have hl : line (W.st t i).pc = _ := (congrArg line h3).trans (show line 119 = (none, .cluWait) from rfl)
    have hs : (W.st t i).clu % 2 = 1 := by have := cl h3 (by decide) (x := 1) (by decide); omega
    exact ⟨N.meets_valid hl rfl rfl hs (W.set.lanes t), by rw [show line (W.pc t i) = _ from hl]; exact hs⟩
  · have hl : line (W.st t i).pc = _ := (congrArg line h3).trans (show line 146 = (none, .alloc (.disp 116 32 0) (.reg 117)) from rfl)
    have e1 := val hi hp h3 ⟨by decide, by decide⟩ _ _ early_sites.1 (fun _ => rfl)
    have e2 := val hi hp h3 ⟨by decide, by decide⟩ _ _ early_sites.2 (fun _ => rfl)
    have hv := alloc_valid W.set N hl (o := 229760) (by unfold smBytes; decide) (by decide) (by rw [e1, adr_def]; rfl) e2
    exact ⟨hv, by rw [show line (W.pc t i) = _ from hl]; exact ⟨_, _, hv⟩⟩
  · have hl : line (W.st t i).pc = _ := (congrArg line h3).trans (show line 191 = (none, .elect 136 137 (.reg 133)) from rfl)
    have hs : True := trivial
    exact ⟨N.meets_valid hl rfl rfl hs (W.set.lanes t), by rw [show line (W.pc t i) = _ from hl]; exact hs⟩
  · have hl : line (W.st t i).pc = _ := (congrArg line h3).trans (show line 277 = (none, .cluArrive .release) from rfl)
    have hs : (W.st t i).clu % 2 = 0 := by have := cl h3 (by decide) (x := 2) (by decide); omega
    exact ⟨N.meets_valid hl rfl rfl hs (W.set.lanes t), by rw [show line (W.pc t i) = _ from hl]; exact hs⟩
  · have hl : line (W.st t i).pc = _ := (congrArg line h3).trans (show line 278 = (none, .cluWait) from rfl)
    have hs : (W.st t i).clu % 2 = 1 := by have := cl h3 (by decide) (x := 3) (by decide); omega
    exact ⟨N.meets_valid hl rfl rfl hs (W.set.lanes t), by rw [show line (W.pc t i) = _ from hl]; exact hs⟩

theorem early_prem (W : World k C) : Prem W Early where
  mate := fun h hs => by unfold Early at *; rw [← h.2]; exact hs
  down := fun h hs => by unfold Early at *; omega
  spec := by
    intro t u i i' hm hS hi hi' hp hp' hc hc' hT hpc hSp
    have hl : W.pc t i < tlen := by
      have h1 : W.pc t i < len := (W.way t).pc_lt hi
      by_contra h2
      have h3 : W.pc t i = 6503 ∨ W.pc t i = 6504 := by unfold len at h1; unfold tlen at h2; omega
      rcases hSp with h | h | ⟨g, sem, kk, ds, a, h⟩
      · rcases h3 with h3 | h3 <;> rw [h3] at h <;> exact absurd h (by decide)
      · omega
      · rcases h3 with h3 | h3 <;> rw [h3] at h <;> cases h
    have h1 := early_pc ((W.way t).skip_le hi.le hl) hi (hp.mono (by omega)) (fun h => hc (by omega)) hS
    have h2 := List.all_eq_true.1 early_loads _ (List.mem_range.2 h1)
    have h117 : W.pc t i = 117 := by
      rcases hSp with h | h | ⟨g, sem, kk, ds, a, h⟩
      · split at h2
        · simpa [Nat.beq_eq] using h2
        · rw [h] at h2; cases h2
      · rw [h] at h1; omega
      · rw [h] at h2; simpa [Nat.beq_eq] using h2
    have e1 := World.param p117 hi (hp i (Nat.lt_succ_self i)) (hp.mono (by omega)) h117
    have e2 := World.param p117 hi' (hp' i' (Nat.lt_succ_self i')) (hp'.mono (by omega)) (hpc ▸ h117)
    intro kk dd hd _
    rw [h117, show line 117 = (none, .ld .weak (.sp .param) 8 [103] (.disp 4 64 0)) from rfl] at hd
    cases kk with
    | zero => cases hd; rw [e1, e2]
    | succ kk => simp [Instr.dsts] at hd
  valid := fun hr hm hS hp hc => (early_valid W hr hm hS hp hc).1
  side := fun hr hm hS hp hc _ _ => (early_valid W hr hm hS hp hc).2

theorem early_step : ((List.range 279).all fun p => decide (wt firsts p = if (line p).2.mask.isSome then 1 else 0)) = true := by decide +kernel
theorem early_tab : ([23, 118, 119, 146, 191, 277, 278].all fun p => (List.range 32).all fun j => Nat.blt p 24 && true || !(roleAt p).testBit j || (match tab (if j / 2 = 2 ∨ j / 2 = 3 then dawn23 else dawnX) p with | some x => decide (x < dl (j / 2)) | none => false)) = true := by decide +kernel

/-- **What a thread has whole of the opening went well**, and it has met as often as it was at the first lines. -/
theorem dawn_good {t : Thread k} : ∀ {i}, i ≤ (W.runs t).length → W.Past t i → (∀ j < i, skip (env k t) ≤ j → W.pc t j < 279) → W.Clean t i ∧ ((W.st t i).meets : Int) = weigh (W.st t) firsts i := by
  have T := W.way t
  intro i
  induction i with
  | zero => intro _ _ _; exact ⟨fun h => absurd h (Nat.not_lt_zero _), by rw [T.start.1]; rfl⟩
  | succ i ih =>
    intro hi hp hlt
    obtain ⟨hc, hm⟩ := ih (by omega) (hp.mono (by omega)) fun j hj => hlt j (by omega)
    by_cases hs : skip (env k t) ≤ i
    swap
    · have h0 := (T.before (i := i) (by omega) (by omega)).1
      have hq : (line (W.st t i).pc).2.mask = none ∧ wt firsts (W.st t i).pc = 0 := by
        have : (W.st t i).pc = 6503 ∨ (W.st t i).pc = 6504 := by unfold skip at hs; split at hs <;> omega
        rcases this with h | h <;> rw [h] <;> decide
      refine ⟨fun {j r} hj hrj hmj => ?_, ?_⟩
      · by_cases h : j = i
        · subst h; rw [show line (W.pc t j) = line (W.st t j).pc from rfl, hq.1] at hmj; cases hmj
        · exact hc (by omega) hrj hmj
      · rw [(T.nx (i := i) (by omega)).meets0 hq.1, hm, weigh_succ, hq.2, Int.add_zero]
    have hr : (W.runs t)[i]? = some (W.runs t)[i] := List.getElem?_eq_getElem (by omega)
    have N := T.nx (i := i) (by omega)
    have h242 := hlt i (Nat.lt_succ_self i) hs
    have hw := of_decide_eq_true (List.all_eq_true.1 early_step _ (List.mem_range.2 h242))
    by_cases hk : (line (W.pc t i)).2.mask.isSome
    · rw [ite_eq_left hk] at hw
      have hE : Early t (W.st t i).meets := by
        unfold Early
        rw [hm]
        have h2 := List.all_eq_true.1 early_lines _ (List.mem_range.2 h242)
        rw [Bool.or_eq_true] at h2
        replace h2 := h2.resolve_left (by intro h; rw [Option.isNone_iff_eq_none] at h; rw [h] at hk; cases hk)
        obtain ⟨p, h3, h4⟩ := List.any_eq_true.1 h2
        rw [Nat.beq_eq] at h4; subst h4
        have hr2 := rk_lt t; have hw16 := W.wp_lt t
        by_cases h24 : W.pc t i < 24
        · obtain ⟨h5, -⟩ := at23 (W := W) (t := t) (i := i) (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; omega)
          rw [← hm, h5]; unfold dl; split <;> decide
        · have h5 := List.all_eq_true.1 (List.all_eq_true.1 early_tab _ h3) (2 * wp t + rk t) (List.mem_range.2 (by omega))
          have hrole := role (W := W) (t := t) (i := i) (by omega) (hp.mono (by omega)) ⟨by omega, by omega⟩
          rw [hrole, show Nat.blt (W.pc t i) 24 = false by rw [blt_dec]; exact decide_eq_false h24, show (2 * wp t + rk t) / 2 = wp t by omega] at h5
          simp only [Bool.false_and, Bool.not_true, Bool.false_or] at h5
          split at h5
          · rename_i x hx
            rw [potR_at (first_level W) (i := i) (by omega) (hp.mono (by omega)) (by unfold tlen; omega) hx]
            exact of_decide_eq_true h5
          · cases h5
      have hg := (early_prem W).good _ hr hk (hp i (Nat.lt_succ_self i)) (hp.mono (by omega)) hE rfl
      refine ⟨fun {j r} hj hrj hmj => ?_, ?_⟩
      · by_cases h : j = i
        · subst h; rw [hr] at hrj; cases hrj; exact hg
        · exact hc (by omega) hrj hmj
      · rw [N.counts hk hg, weigh_succ, show wt firsts (W.st t i).pc = 1 from hw, ← hm]; push_cast; rfl
    · refine ⟨fun {j r} hj hrj hmj => ?_, ?_⟩
      · by_cases h : j = i
        · subst h; exact absurd hmj hk
        · exact hc (by omega) hrj hmj
      · rw [ite_eq_right hk] at hw
        rw [N.meets0 (by cases h : (line (W.st t i).pc).2.mask with | none => rfl | some m => exact absurd (by rw [show line (W.pc t i) = line (W.st t i).pc from rfl, h]; rfl) hk), hm, weigh_succ, show wt firsts (W.st t i).pc = 0 from hw, Int.add_zero]
end World
end Lachesis.MegaMoeEightGpus
