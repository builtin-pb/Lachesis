import Kernels.MegaMoeEightGpus.LackB1
import Kernels.MegaMoeEightGpus.LackC
import Kernels.MegaMoeEightGpus.Epi2
import Kernels.MegaMoeEightGpus.EpiO3

/-! # What the epilogue's barriers lack

A lane that halts at a barrier of the epilogue lacks another warp. If none halted earlier, each warp would have come: who has left the loop has been through the round, who halts in a later round has passed the block's last barrier of this one, and who halts further on in the round has passed as many barriers of the half, since the rounds of a task are as many for each lane of the half. -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The epilogue's barriers. -/
def barsE : List Nat := [3903, 4027, 4452, 4574, 5004, 5126, 5323, 5463, 5505, 5645, 5691, 5160, 5765]

variable {k : Job} {C : Calls} {W : World k C} {t v : Thread k} {i iv : Nat}

/-- **Whole warps come to one of the lines `L`** where they meet, if all who stand elsewhere than at a meeting have. -/
theorem all_comeL (S : W.Stopped) {P : Thread k → Prop} (hP : ∀ {t u}, Mate t u → P t → P u) {L : List Nat} (hN : L.Nodup) (hL : ∀ K ∈ L, together K = true ∧ (line K).2.mask.isSome = true ∧ K ≠ 6486) {n : Nat}
    (H : ∀ {t i}, P t → W.Stands t i → n < cntL L (W.st t) i ∨ W.pc t i ∈ L ∧ cntL L (W.st t) i = n) (t : Thread k) (ht : P t) :
    ∃ i < (W.runs t).length, W.Past t i ∧ W.pc t i ∈ L ∧ cntL L (W.st t) i = n ∧ (W.Done t i ∨ W.Rests t i) := by
  have gone_on : ∀ {t F}, F ≤ (W.runs t).length → W.Past t F → n < cntL L (W.st t) F → ∃ i < (W.runs t).length, W.Past t i ∧ W.pc t i ∈ L ∧ cntL L (W.st t) i = n ∧ (W.Done t i ∨ W.Rests t i) := fun {t F} h1 h2 h3 => by
    obtain ⟨j, g1, g2, g3⟩ := cntL_nth h3
    exact ⟨j, by omega, h2.mono g1.le, g2, g3, .inl (h2 j g1)⟩
  have key : ∀ {t i}, P t → W.Stands t i → ∃ i < (W.runs t).length, W.Past t i ∧ W.pc t i ∈ L ∧ cntL L (W.st t) i = n ∧ (W.Done t i ∨ W.Rests t i) := fun {t i} ht hs => by
    rcases H ht hs with h | ⟨h, h'⟩
    · exact gone_on hs.lt.le hs.past h
    · exact ⟨i, hs.lt, hs.past, h, h', .inr (hs.resolve_right fun h1 => (hL _ h).2.2 h1.2.2)⟩
  rcases S.stands t with ⟨h1, h2⟩ | ⟨i, j, a, h⟩
  · obtain ⟨j, g1, g2, -⟩ := (W.way t).nth (left_by S ⟨h1, h2⟩)
    exact key ht (.inr ⟨g1, h1.mono g1.le, g2⟩)
  · by_cases hat : W.AtMeet t i a
    · obtain ⟨u, iu, ju, au, g1, g2, g3, g4⟩ := mate_halts S _ h hat rfl
      have hle := MegaMoeEightGpus.cntL_le (st := W.st u) (st' := W.st t) (i := iu) (j := i) hN fun K hK => g4 K (hL K hK).1
      rcases H (hP g1 ht) (.inl ⟨_, _, g2, g3⟩) with h1 | ⟨h1, h2⟩
      · exact gone_on h.lt.le h.past (h1.trans_le hle)
      · obtain ⟨i', h3, h4, h5⟩ := Rests.mates S ⟨g1.1.symm, g1.2.symm⟩ ⟨_, _, g2, g3⟩ (hL _ h1).2.1 h hat
        have e1 := MegaMoeEightGpus.cntL_le (st := W.st u) (st' := W.st t) (i := iu) (j := i') hN fun K hK => (h5 K (hL K hK).1).ge
        have h6 : (W.st t i').pc ∈ L := by rw [show (W.st t i').pc = W.pc u iu from h4]; exact h1
        refine gone_on h.lt.le h.past ?_
        have := cntL_mono (L := L) (st := W.st t) (show i' + 1 ≤ i from h3)
        rw [cntL_step, ite_eq_left h6] at this
        omega
    · exact key ht (.inl ⟨_, _, h, hat⟩)

/-- **Nobody of a block has passed the last barrier of a task in which one rests** elsewhere than there. -/
theorem no_ahead (h : W.Rests t i) (hb : W.pc t i ∉ barLs 2) (hc : v.1.val = t.1.val) (h1 : 8 ≤ wp t ∧ wp t < 16) (h2 : 8 ≤ wp v ∧ wp v < 16) (hi : iv ≤ (W.runs v).length) (hp : W.Past v iv) : tk W v iv ≤ tk W t i := by
  by_contra hn
  obtain ⟨j, a, hh, -⟩ := h
  obtain ⟨_, -, _, _, _, q, -, -, -, -, g⟩ := bar_past (b := 2) (n := tk W t i) hi hp (late_two h2) (by change _ < cntL (barLs 2) _ _; change ¬ cntL (barLs 2) _ _ ≤ _ at hn; omega)
  obtain ⟨m, _, e, f1, f2, f3, f4, f5, -⟩ := bar_heard g (Nat.lt_succ_self _) hc.symm (late_two h1)
  change W.pc t m ∈ barLs 2 at f3
  change cntL (barLs 2) _ _ = cntL (barLs 2) _ _ at f4
  have h3 : m ≤ i := by rcases hh.last f5 with h | h <;> omega
  have h4 : m ≠ i := fun h => by rw [h] at f3; exact hb f3
  have := cntL_mono (L := barLs 2) (st := W.st t) (show m + 1 ≤ i by omega)
  rw [cntL_step, ite_eq_left (show (W.st t m).pc ∈ barLs 2 from f3)] at this
  omega

theorem bars_in : ∀ p ∈ barsE, 3479 ≤ p ∧ p < 5161 ∨ 5189 ≤ p ∧ p < 5766 := by decide
theorem rnd_is (hw : 8 ≤ wp v) (i : Nat) : World.rnd W v i = cnt (W.st v) 3436 i := by
  have : (lp v).K = 3436 := (by decide : ∀ w < 16, ∀ r < 2, 8 ≤ w → (lpOf w r).K = 3436) _ (W.wp_lt v) _ (rk_lt v) hw
  unfold World.rnd; rw [this]
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
theorem epi_bye : ∀ w < 16, ∀ r < 2, 8 ≤ w → (byeOf w r).b = 3441 ∧ ∀ q ∈ taskLs, within (byeOf w r).D q = true → (roleAt q).testBit (2 * w + r) = true → q = 3458 ∨ q = 3487 ∨ q ∈ barsE := by decide +kernel

/-- **How far the others are**: in a stopped run in which nobody lacks more than `t` does, who stands for good is in a later task, or in the same and at the same barrier or a later one. -/
theorem all_ahead (S : W.Stuck) (h : W.Real t i) (hp : W.pc t i ∈ barsE) (hw : 8 ≤ wp t) (hc : v.1.val = t.1.val) (hv : 8 ≤ wp v) (hs : W.Stands v iv)
    (H : ∀ u iu, W.Real u iu → W.InLoop u iu → 8 ≤ wp u → ld u.1 = ld t.1 → ¬(World.rnd W u iu < World.rnd W t i ∨ World.rnd W u iu = World.rnd W t i ∧ W.pc u iu ≠ 3436 ∧ W.pc u iu < W.pc t i)) :
    tk W t i < tk W v iv ∨ tk W v iv = tk W t i ∧ W.pc v iv ∈ barsE ∧ W.pc t i ≤ W.pc v iv ∧ (W.pc t i < 5161 ↔ W.pc v iv < 5161) := by
  have TN := S.tot.toSums
  have hts : W.Stands t i := .inl h.2
  have hin := bars_in _ hp
  have hct : World.Con t := ⟨by omega, by omega⟩
  have hcv : World.Con v := ⟨by omega, by omega⟩
  have hr : World.rnd W t i = tk W t i + 1 := (rnd_is hw i).trans (task_no hts.lt.le (by omega))
  obtain ⟨n, y, k1, k2, k3⟩ := heard_task hct hts.lt hts.past ((by decide +kernel : ∀ w < 16, ∀ r < 2, 8 ≤ w → ∀ p ∈ barsE, within (byeOf w r).D p = true) _ (W.wp_lt t) _ (rk_lt t) hw _ hp)
  obtain ⟨b1, b2⟩ := epi_bye _ (W.wp_lt v) _ (rk_lt v) hv
  rcases con_where S hcv hs with ⟨h4, h5⟩ | h1 | ⟨h1, h2, h2'⟩
  · have h4 : W.pc v iv = 3436 := h4.trans ((by decide : ∀ w < 16, ∀ r < 2, 8 ≤ w → (lpOf w r).K = 3436) _ (W.wp_lt v) _ (rk_lt v) hv)
    have h3 := H v iv ⟨by rw [h4]; decide, h5⟩ (.inl (h4.trans ((by decide : ∀ w < 16, ∀ r < 2, 8 ≤ w → 3436 = (lpOf w r).K) _ (W.wp_lt v) _ (rk_lt v) hv))) hv (by rw [hc])
    have h5 := (W.way v).pot tasksT hs.lt.le (a := 0) (by change W.pc v iv < tlen; rw [h4]; decide) (by change tab _ (W.pc v iv) = _; rw [h4]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h5
    have h6 : tk W v iv = cntL [5160, 5765, 5777, 5787] (W.st v) iv := rfl
    rw [cntL_cons (by decide), cntL_cons (by decide), cntL_cons (by decide), cntL_one] at h6
    have h7 := rnd_is (W := W) hv iv
    left; omega
  · obtain ⟨j, m, j1, j2, j3, j4⟩ := gone_far S hcv hs h1 (by rw [hc]) k3 k2
    have g7 : cnt (W.st v) 3436 j = tk W v j + 1 := task_no (j1.le.trans hs.lt.le) (by rw [j2, b1]; omega)
    have g6 := (rnd_is hv j).symm.trans j3
    have g8 : tk W v j ≤ tk W v iv := cntL_mono j1.le
    left; omega
  · have h3 := H v iv ⟨h2, h2'⟩ (.inr h1) hv (by rw [hc])
    have hb := b2 _ h2 h1 (role hs.lt hs.past (stand_lt hs))
    have hin' : 3437 ≤ W.pc v iv ∧ W.pc v iv < 5161 ∨ 5189 ≤ W.pc v iv ∧ W.pc v iv < 5766 := by
      rcases hb with h | h | h
      · omega
      · omega
      · have := bars_in _ h; omega
    have h5 : World.rnd W v iv = tk W v iv + 1 := (rnd_is hv iv).trans (task_no hs.lt.le hin')
    rcases Nat.lt_or_ge (tk W t i) (tk W v iv) with h6 | h6
    · exact .inl h6
    · have h7 : tk W v iv = tk W t i := by omega
      have h8 : W.pc t i ≤ W.pc v iv := by omega
      have h9 : 3903 ≤ W.pc t i := (by decide : ∀ p ∈ barsE, 3903 ≤ p) _ hp
      have hb : W.pc v iv ∈ barsE := by rcases hb with h | h | h; exacts [by omega, by omega, h]
      exact .inr ⟨h7, hb, h8, ways_same TN hts.lt hs.lt hts.past hs.past (by rw [hc]) (by omega) hin (bars_in _ hb)⟩

/-- The barriers of a task in order, and a test's place among them. -/
theorem bar_order : (∀ p ∈ wgLs, ∀ q ∈ wgLs, p ≤ q → (p < 5161 ↔ q < 5161) → ∃ a b, tab segT p = some a ∧ tab segT q = some b ∧ a ≤ b) ∧
    (∀ p ∈ wgLs, ∃ a, tab segT p = some a ∧ (p < 5161 → a < 6) ∧ (5161 ≤ p → a < 5)) ∧
    (∀ y ∈ testL, ∀ p ∈ wgLs, ∀ a, tab segT p = some a → (y.2.2.1 : Int) ≤ a → (p < 5161 ↔ y.2.2.2.2.2 = 5156) → y.2.2.2.2.1 < p ∧ p < y.2.2.2.2.2) ∧
    (∀ y ∈ testL, (3466 ≤ y.1 ∧ y.1 < 5161 ∨ 5189 ≤ y.1 ∧ y.1 < 5763) ∧ y.2.2.2.2.2 ≤ tlen ∧ (y.2.2.2.2.2 = 5156 ∨ y.2.2.2.2.2 = 5763)) ∧
    (∀ p ∈ barsE, ∀ q ∈ barsE, p ∈ barLs 2 → p ≤ q → (p < 5161 ↔ q < 5161) → p = q) ∧ (∀ p ∈ barsE, p ∈ wgLs ∨ p ∈ barLs 2) ∧ (∀ p ∈ barsE, p ∈ barLs 2 → p = 5160 ∨ p = 5765) := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · have h : (wgLs.all fun p => wgLs.all fun q => !Nat.ble p q || decide ¬(p < 5161 ↔ q < 5161) || match tab segT p, tab segT q with | some a, some b => decide (a ≤ b) | _, _ => false) = true := by decide +kernel
    intro p hp q hq h1 h2
    have := List.all_eq_true.1 (List.all_eq_true.1 h p hp) q hq
    rw [show Nat.ble p q = true by rw [ble_dec, decide_eq_true_eq]; exact h1, decide_eq_false (not_not.2 h2)] at this
    simp only [Bool.not_true, Bool.false_or] at this
    split at this
    · rename_i a b h3 h4; exact ⟨a, b, h3, h4, of_decide_eq_true this⟩
    · cases this
  · have h : (wgLs.all fun p => match tab segT p with | some a => decide ((p < 5161 → a < 6) ∧ (5161 ≤ p → a < 5)) | _ => false) = true := by decide +kernel
    intro p hp
    have := List.all_eq_true.1 h p hp
    split at this
    · rename_i a h3; exact ⟨a, h3, of_decide_eq_true this⟩
    · cases this
  · have h : (testL.all fun y => wgLs.all fun p => match tab segT p with | some a => decide ((y.2.2.1 : Int) ≤ a → (p < 5161 ↔ y.2.2.2.2.2 = 5156) → y.2.2.2.2.1 < p ∧ p < y.2.2.2.2.2) | _ => false) = true := by decide +kernel
    intro y hy p hp a ha
    have := List.all_eq_true.1 (List.all_eq_true.1 h y hy) p hp
    rw [ha] at this
    exact of_decide_eq_true this

/-- **A lane further on in its task than a test has a row left there.** -/
theorem went_on (TN : Sums W) {p c a H E : Nat} {b : Bool} (hx : (p, c, a, b, H, E) ∈ testL) (hi : i < (W.runs t).length) (hp : W.Past t i) (hw : 8 ≤ wp t) (h1 : H < W.pc t i) (h2 : W.pc t i < E) :
    ∃ n r, tk W t i = n ∧ W.Posted t.1 n 5 r ∧ 96 * ((wp t - 8) / 4) + c < r := by
  have h := List.all_eq_true.1 tests_ok _ hx
  unfold testOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, h3⟩, h4⟩, -⟩, -⟩, -⟩, h8⟩ := h
  have h5 := (bar_order.2.2.2.1 _ hx)
  simp only at h5
  have T := W.way t
  obtain ⟨j, hj, hK, hs⟩ := T.since_dom h3 hi.le (by change within _ (W.pc t i) = true; simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (show W.pc t i < tlen by unfold tlen; omega)
  have hK : W.pc t j = H := hK
  have h9 := (by decide : ∀ y ∈ testL, y.2.2.2.2.1 ≠ 0 ∧ y.2.2.2.2.1 ≠ 6503) _ hx
  simp only at h9
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := by
    cases j with
    | zero =>
      exfalso
      rcases start_pc (W := W) (t := t) with h | h
      · exact h9.1 (hK.symm.trans h)
      · exact h9.2 (hK.symm.trans h)
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs t).length := by omega
  have hpm : W.pc t m = p := by
    have h1 := (T.came hm (by change W.pc t (m + 1) < tlen; unfold tlen; omega) (by change W.pc t (m + 1) ≠ 0; omega)).2
    change W.pc t m ∈ (match cutOf (W.pc t (m + 1)) with | some _ => predT (W.pc t (m + 1)) | none => [W.pc t (m + 1) - 1]) at h1
    rw [hK] at h1
    revert h1 h4
    cases cutOf H <;> (intro h4 h1; dsimp only at h4 h1; rw [h4] at h1; simpa using h1)
  obtain ⟨n, r, g1, g2, g3⟩ := test_says TN hx hm (hp.mono (by omega)) hw hpm
  refine ⟨n, r, ?_, g2, g3.1 hK⟩
  have e1 : World.rnd W t m = tk W t m + 1 := (rnd_is hw m).trans (task_no hm.le (by rw [hpm]; have := h5.1; omega))
  have e2 : tk W t i = tk W t m := cntL_flat (L := barLs 2) (by omega) fun q q1 q2 q3 => by
    rcases Nat.eq_or_lt_of_le q1 with rfl | q1
    · have := List.all_eq_true.1 tests_plain _ hx
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      rw [inB_iff.2 (show p ∈ barLs 2 by rw [← hpm]; exact q3)] at this; exact absurd this.2 (by decide)
    · have hq : H ≤ W.pc t q ∧ W.pc t q < E := by
        rcases Nat.eq_or_lt_of_le (show m + 1 ≤ q from q1) with rfl | q1
        · omega
        · have := hs q q1 q2.le
          simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
          change H + 1 ≤ W.pc t q ∧ W.pc t q < E at this; omega
      have := List.all_eq_true.1 h8 (W.pc t q - H) (List.mem_range.2 (by omega))
      rw [show H + (W.pc t q - H) = W.pc t q by omega] at this
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      rw [inB_iff.2 (show W.pc t q ∈ barLs 2 from q3)] at this; exact absurd this.1 (by decide)
  omega

/-- **Further on in the task, not behind in barriers**: a lane of the half that stands at a later barrier of the task has passed more of the half's. -/
theorem half_ahead (TN : Sums W) (hi : i < (W.runs t).length) (hp : W.Past t i) (hiv : iv < (W.runs v).length) (hpv : W.Past v iv) (hc : v.1.val = t.1.val) (hw : 8 ≤ wp t) (hwv : 8 ≤ wp v) (hh : (wp t - 8) / 4 = (wp v - 8) / 4)
    (hb : W.pc t i ∈ wgLs) (hbv : W.pc v iv ∈ barsE) (hle : W.pc t i ≤ W.pc v iv) (hs : W.pc t i < 5161 ↔ W.pc v iv < 5161) (ht : tk W v iv = tk W t i) :
    cntL wgLs (W.st t) i < cntL wgLs (W.st v) iv ∨ W.pc v iv ∈ wgLs ∧ cntL wgLs (W.st v) iv = cntL wgLs (W.st t) i := by
  obtain ⟨o1, o2, o3, o4, -, o6, o7⟩ := bar_order
  have w1 : 8 ≤ wp t ∧ wp t < 16 := ⟨hw, W.wp_lt t⟩
  have w2 : 8 ≤ wp v ∧ wp v < 16 := ⟨hwv, W.wp_lt v⟩
  rcases o6 _ hbv with h | h
  · obtain ⟨a, b, h1, h2, h3⟩ := o1 _ hb _ h hle hs
    have := same_pos hc hh w1 w2 hi.le hiv.le hp hpv h1 h2 ht.symm
    by_cases h4 : a = b
    · right; exact ⟨h, by omega⟩
    · left; omega
  · obtain ⟨a, h1, h2, h3⟩ := o2 _ hb
    obtain ⟨X, Y, A, E, hx, hA, hE⟩ : ∃ X Y A E, (W.pc v iv, E, X, Y, A) ∈ endL ∧ a < A ∧ (W.pc t i < 5161 ↔ E = 5156) := by
      rcases o7 _ hbv h with h4 | h4 <;> rw [h4] at hs ⊢
      · exact ⟨_, _, _, _, .head _, h2 (by omega), by omega⟩
      · exact ⟨_, _, _, _, .tail _ (.head _), h3 (by omega), by omega⟩
    obtain ⟨e, he, g1, g2, g3⟩ := came_out hx hiv rfl
    have hev : e < (W.runs v).length := by omega
    rcases g3 with g3 | ⟨⟨p, c, b, bb, H, E'⟩, y1, y2, rfl, y3⟩
    · have := same_pos hc hh w1 w2 hi.le hev.le hp (hpv.mono he.le) h1 g3 (ht.symm.trans g2)
      left; omega
    · simp only at y2 y3 hE hx
      have k0 := List.all_eq_true.1 tests_ok _ y1
      unfold testOk at k0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at k0
      have k1 : tab segT (W.pc v e) = some (b : Int) := by rw [← y2]; exact k0.1.1.1.1.1.1.2
      have := same_pos hc hh w1 w2 hi.le hev.le hp (hpv.mono he.le) h1 k1 (ht.symm.trans g2)
      by_cases h4 : a < b
      · left; omega
      · exfalso
        obtain ⟨k2, k3⟩ := o3 _ y1 _ hb a h1 (by simp only; omega) hE
        obtain ⟨n, r, l1, l2, l3⟩ := went_on TN y1 hi hp hw k2 k3
        obtain ⟨n', r', m1, m2, m3⟩ := test_says TN y1 hev (hpv.mono he.le) hwv y2.symm
        have m4 : World.rnd W v e = tk W v e + 1 := (rnd_is hwv e).trans (task_no hev.le (by rw [← y2]; have := (o4 _ y1).1; simp only at this; omega))
        obtain rfl : n = n' := by omega
        obtain rfl := post_pair TN l2 m2 (by rw [hc])
        rw [← hh] at m3
        exact y3 (m3.2 l3)

/-- The warps of a half are those of its barrier. -/
theorem half_of (h : 8 ≤ wp t ∧ wp t < 16) (hv : wp v ∈ barW (wgb t).val) : (8 ≤ wp v ∧ wp v < 16) ∧ (wp t - 8) / 4 = (wp v - 8) / 4 := by
  unfold wgb at hv
  cases h1 : Nat.blt (wp t) 12 <;> rw [h1] at hv <;> [have h1 : ¬ wp t < 12 := (by rw [blt_dec] at h1; simpa using h1); have h1 : wp t < 12 := (by rw [blt_dec] at h1; simpa using h1)]
  · change wp v ∈ [12, 13, 14, 15] at hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega
  · change wp v ∈ [8, 9, 10, 11] at hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega
end Lachesis.MegaMoeEightGpus.Epi
