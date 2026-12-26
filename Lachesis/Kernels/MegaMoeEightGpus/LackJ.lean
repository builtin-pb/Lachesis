import Kernels.MegaMoeEightGpus.LackE
import Kernels.MegaMoeEightGpus.Jobs12
import Kernels.MegaMoeEightGpus.Slot

/-! # Letters told, and in which order

Whoever is past a wait for a letter has been told it; before a letter all earlier ones were told, tasks each of them, to both blocks of the pair; so the end's comes last for both. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j n : Nat}

namespace World
/-- **A turn that a scheduler's lane has ended had a task, told to both blocks.** -/
theorem turn_was_told (S : Sums W) (h7 : wp t = 7) (h0 : rk t = 0) {I : Nat} (hI : I ≤ (W.runs t).length) (hp : W.Past t I) (h : n < W.tn t I) {c : Nat} (hc : ld c = t.1.val) : ∃ kd b s, kd ≠ 0 ∧ W.Tasked c n kd b s := by
  obtain ⟨j, j1, j2, rfl⟩ := turns_nth h
  have hj : j < (W.runs t).length := by omega
  have hpj : W.Past t (j + 1) := hp.mono j1
  obtain ⟨m, hm, j3⟩ : ∃ m < 3, W.pc t j = turnEnd m := by
    obtain ⟨p, h1, h2⟩ := List.any_eq_true.1 j2
    have h2 : W.pc t j = p := Nat.beq_eq.symm ▸ h2
    simp only [schedTurns, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, h2⟩
    · exact (dead hj.le (hp.mono j1.le) (by rw [h2]; decide)).elim
    · exact ⟨1, by decide, h2⟩
    · exact ⟨2, by decide, h2⟩
  obtain ⟨x, hx, rfl⟩ := loop_row m hm
  have hc2 : c % 2 < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨u, iu, u1, u2, u3, u4, u5, -, u7⟩ := both_told hx hj hpj j3 hc2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨T, hT, hTp⟩, -⟩ := ends_text _ hx
  have hTT : (W.pc u iu, T.2) ∈ taskT8 := by rw [u5, ← hTp]; exact hT
  have hc1 : c = ld c + c % 2 := by unfold ld; omega
  have hct : ld u.1 = u.1.val := by rw [u1.1]; unfold rk at h0; unfold ld; omega
  have tell : x.2.1 = 1199 ∨ x.2.1 = 3107 ∨ x.2.1 = 3203 := by
    simp only [ends_, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> simp
  rcases stands_at S u3 u4 hTT with ⟨hE, -⟩ | ⟨kd, b, s, hK⟩
  · have := hE.at_; omega
  exact ⟨kd, b, s, by have := hK.is_.kinds; omega, hK.tasked hTT u3 u4 (u1.2.trans h7) (by rw [hct, u2, u1.1, ← hc]; exact hc1.symm) (by rw [u1.1]; exact hc.symm) (tn_counts u7)⟩

theorem told_sched {c x y iu : Nat} (h : W.Told8 c n x y u iu) : rk u = 0 := by
  have := h.2.2.2.1; unfold rk; unfold ld at this; omega
/-- **Before a letter all earlier ones were told**, tasks each, to both blocks. -/
theorem posted_down (S : Sums W) {c c' n r x y : Nat} (h : W.Posted c n x y) (hr : r < n) (hc : ld c' = ld c) : ∃ kd b s, kd ≠ 0 ∧ W.Tasked c' r kd b s := by
  obtain ⟨u, iu, h⟩ := h
  exact turn_was_told S h.2.2.2.2.1 (told_sched h) h.1.le h.2.1 (h.2.2.2.2.2.1.symm ▸ hr) (hc.trans h.2.2.2.1.symm)
/-- **The end's letter comes behind every task**, for both blocks. -/
theorem end_after (S : Sums W) {c c' n n' y : Nat} (h : W.Posted c n 0 y) (hy : y ≠ 0) (h' : W.Posted c' n' 0 0) (hc : ld c = ld c') : n < n' := by
  rcases Nat.lt_trichotomy n n' with h1 | rfl | h1
  · exact h1
  · exact absurd (post_pair S h h' hc) hy
  · obtain ⟨kd, _, _, h2, h3⟩ := posted_down S h h1 hc.symm
    exact absurd (posted_one h3.1 h') h2
/-- **Who has waited for a round's letter has been told it.** -/
theorem heard_round (St : W.Stopped) (hc : Con v) (hi : i ≤ (W.runs v).length) (hp : W.Past v i) (h : n < rnd W v i) : ∃ y, W.Posted v.1 n 0 y := by
  obtain ⟨jq, h1, h2, h3⟩ := (W.way v).nth h
  have hj : jq < (W.runs v).length := by omega
  have h2 : W.pc v jq = (lp v).K := h2
  have hr := List.getElem?_eq_getElem hj
  have hd : W.Done v jq := hp jq h1
  have hv := done_step St hj hd
  obtain ⟨u0, u1, hrc⟩ := cons_wait hj h2 (hp.mono h1.le) hr hv
  obtain ⟨q, hq⟩ := hd ((own_of hr).2 (by rw [hrc]; rfl) : ownAt W.X.all v jq 1 0 = some _)
  have hw : (taskP W).wait ⟨true, v.1, n % 2⟩ (n / 2 + 1) q := wait_fill.2 ⟨Nat.mod_lt _ (by decide), v, jq, n, u1, hj, rfl, rfl, hc, h2, h3, rfl, by
    rw [hq, show rnd W v jq = n from h3]
    rcases Nat.mod_two_eq_zero_or_one (n / 2) with h | h <;> rcases Nat.mod_two_eq_zero_or_one (n / 2 + 1) with h' | h' <;> simp [h, h'] <;> omega⟩
  obtain ⟨u, iu, i0, a, x, k1, k2, k3, k4, k5, k6, k7, k8, k9, -⟩ := heard_fill hw (j := n / 2) (h := 0) (by omega) (by decide)
  obtain ⟨T, hT, h0⟩ : ∃ T, (W.pc u iu, T) ∈ taskT8 ∧ T ≠ [] := by
    have key : ∀ p ∈ fillsS, MegaMoeEightGpus.half p = 0 → ∃ y ∈ taskT8, y.1 = p ∧ y.2 ≠ [] := by decide
    obtain ⟨⟨_, T⟩, h4, rfl, h5⟩ := key _ (fillS_mem.1 k8) k9
    exact ⟨T, h4, h5⟩
  obtain ⟨tm, l, rfl⟩ := List.exists_cons_of_ne_nil h0
  exact ⟨_, u, iu, k2, k1, k3, k5, k6, by rw [k7]; omega, _, tm, hT, rfl, rfl⟩
end World
end Lachesis.MegaMoeEightGpus
