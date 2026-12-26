import Kernels.MegaMoe.LackR4

/-! # What the rounds' work brings to the accumulators' barriers -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

theorem givenT : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2919, 0), (2919, 2984, 1), (2984, 2985, 0), (2985, 4624, 1), (4624, 4924, 0), (4924, 4951, 1), (4951, 4952, 0), (4952, 5341, 1), (5341, 5395, 0)]) ([(2918, 1)] ++ backL.map (·, -1)) q = true := tab_ok (by decide +kernel)

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- All lanes of warp `w` of block `c` have been more than `n` times at line `K`. -/
def Been (W : World k d C) (c w K n : Nat) : Prop := ∀ u : Thread k, u.1.val = c → wp u = w → ∃ F ≤ (W.runs u).length, W.Past u F ∧ n < cnt (W.st u) K F

/-- **An accumulator is full once the matrix unit has passed the round's last step**, and the tokens' loader the round. -/
theorem acc_filled {c n : Nat} (hc : c < 148) (h6 : Passed W (ld c) 6 (16 * n + 15)) (h4 : Been W c 4 1548 n) : (accP W).Filled ⟨true, c, n % 2⟩ (n / 2) := by
  have TN := told_all_right W
  intro p hp
  have hp : p < 2 := by simpa [accP, Mode.slots] using hp
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  · obtain ⟨t, h1, h2, -⟩ := W.thread (ld c) 6 0 (by unfold ld; omega) (by decide) (by decide)
    have hr : rk t = 0 := by unfold rk; rw [h1]; unfold ld; omega
    have h0 : ld c % 2 = 0 := by unfold ld; omega
    obtain ⟨u, i, hm, a1, a2, a3, a4⟩ := last_done (t := t) ⟨h2, hr⟩ (n := n) fun u hm => by
      rw [h2, hr, ← h0]; exact h6 u (by rw [← hm.1]; exact h1) (hm.2.symm.trans h2)
    have hr' := List.getElem?_eq_getElem a1
    have hd : W.Done u i := a2 i (Nat.lt_succ_self i)
    obtain ⟨-, n', u0, u1, b1, -, b2⟩ := last_rec a3 a1 (a2.mono (Nat.le_succ i)) hr' (valid_done TN a1 hd)
    obtain rfl : n' = n := by omega
    have hld : ld u.1 = ld c := by rw [← hm.1, h1]; unfold ld; omega
    have go : ∀ {a i0 : W.E}, Hit W u i c (205744 + 8 * (n' % 2)) (.mb 1 0) a i0 → ∃ a, (accP W).arr ⟨true, c, n' % 2⟩ (n' / 2) 0 a := fun {a i0} h =>
      ⟨a, acc_full.2 ⟨by omega, u, i, i0, a2.mono (Nat.le_succ i), a1, by omega, .inl ⟨a3, hld, rfl⟩, h⟩⟩
    rcases (show c = ld u.1 + 0 ∨ c = ld u.1 + 1 by rw [hld]; unfold ld; omega) with h | h
    · obtain ⟨a, i0, g1, g2⟩ := signal_there (n := 0) (m := 0) (x := .issue .commit) (l := mb c (205744 + 8 * (n' % 2))) (u := .mb 1 0) (v := u0) hr' hd (by rw [b2]; rfl) (by rw [b2, h]; rfl)
      exact go ⟨⟨0, _, g1⟩, .inr ⟨_, g2⟩⟩
    · obtain ⟨a, i0, g1, g2⟩ := signal_there (n := 1) (m := 0) (x := .issue .commit) (l := mb c (205744 + 8 * (n' % 2))) (u := .mb 1 0) (v := u1) hr' hd (by rw [b2]; rfl) (by rw [b2, h]; rfl)
      exact go ⟨⟨0, _, g1⟩, .inr ⟨_, g2⟩⟩
  · obtain ⟨t, h1, h2, -⟩ := W.thread c 4 0 hc (by decide) (by decide)
    obtain ⟨u, i, hm, a1, a2, a3, a4⟩ := round_done (t := t) (n := n) fun u hm => h4 u (by rw [← hm.1]; exact h1) (hm.2.symm.trans h2)
    have hr' := List.getElem?_eq_getElem a1
    have hd : W.Done u i := a2 i (Nat.lt_succ_self i)
    obtain ⟨hw, n', u0, b1, b2⟩ := done_rec a3 a1 (a2.mono (Nat.le_succ i)) hr' (valid_done TN a1 hd)
    have hK : (lp u).K = 1377 := by unfold lp; rw [hw]; rfl
    have a5 : rnd W u i = n + 1 := by unfold rnd; rw [hK]; exact a4
    obtain rfl : n' = n := by omega
    have huc : u.1.val = c := by rw [← hm.1]; exact h1
    rw [huc] at b2
    obtain ⟨a, ha⟩ := hd ((own_of hr').2 (by rw [b2]; rfl) : ownAt W.runs u i 0 0 = some _)
    exact ⟨a, acc_full.2 ⟨by omega, u, i, a, a2.mono (Nat.le_succ i), a1, by omega, .inr ⟨a3, huc, rfl⟩, ⟨0, _, ha⟩, .inl ⟨rfl, _, _, _, ha, ⟨_, _, rfl⟩, .inr rfl⟩⟩⟩

theorem back_at {u : Thread k} {i : Nat} (hi : i < (W.runs u).length) {a : Int} (h : tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2919, 0), (2919, 2984, 1), (2984, 2985, 0), (2985, 4624, 1), (4624, 4924, 0), (4924, 4951, 1), (4951, 4952, 0), (4952, 5341, 1), (5341, 5395, 0)] (W.pc u i) = some a) :
    (cnt (W.st u) 2918 i : Int) - cntL backL (W.st u) i = a := by
  have := (W.way u).pot givenT hi.le ((W.way u).pc_lt hi) h
  rw [weigh_app, cntL_weigh (by decide)] at this
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
theorem epi_rnd {u : Thread k} (hw : 8 ≤ wp u) (i : Nat) : rnd W u i = cnt (W.st u) 2918 i := by
  have : (lp u).K = 2918 := by
    unfold lp lpOf
    rw [show Nat.beq (wp u) 4 = false by rw [beq_dec]; simp; omega, show Nat.beq (wp u) 5 = false by rw [beq_dec]; simp; omega, show Nat.beq (wp u) 6 = false by rw [beq_dec]; simp; omega]; rfl
  unfold rnd; rw [this]

/-- **An accumulator is empty again once all lanes of the pair's epilogues have begun another round.** -/
theorem acc_freed {c n : Nat} (hc : c < 148) (h0 : c % 2 = 0) (H : ∀ w, 8 ≤ w → w < 16 → Been W c w 2918 (n + 1) ∧ Been W (c + 1) w 2918 (n + 1)) : (accP W).Filled ⟨false, c, n % 2⟩ (n / 2) := by
  have TN := told_all_right W
  intro p hp
  have hp : p < 512 := by simpa [accP, Mode.slots] using hp
  obtain ⟨u, h1, h2, h3⟩ := W.thread (c + p / 256) (8 + p % 256 / 32) (p % 32) (by omega) (by omega) (by omega)
  obtain ⟨F, f1, f2, f3⟩ : ∃ F ≤ (W.runs u).length, W.Past u F ∧ n + 1 < cnt (W.st u) 2918 F := by
    obtain ⟨g1, g2⟩ := H (8 + p % 256 / 32) (by omega) (by omega)
    rcases (show p / 256 = 0 ∨ p / 256 = 1 by omega) with h | h
    · exact g1 u (by rw [h1, h]; rfl) h2
    · exact g2 u (by rw [h1, h]) h2
  obtain ⟨J, j1, j2, j3⟩ := (W.way u).nth f3
  have j4 := back_at (W := W) (u := u) (i := J) (by omega) (a := 0) (by rw [show W.pc u J = 2918 from j2]; rfl)
  obtain ⟨i, i1, i2, i3⟩ := cntL_nth (st := W.st u) (L := backL) (n := n) (i := J) (by omega)
  have i2 : W.pc u i ∈ backL := i2
  have hi : i < (W.runs u).length := by omega
  have i4 := back_at (W := W) (u := u) hi (a := 1) ((by decide : ∀ p ∈ backL, tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2919, 0), (2919, 2984, 1), (2984, 2985, 0), (2985, 4624, 1), (4624, 4924, 0), (4924, 4951, 1), (4951, 4952, 0), (4952, 5341, 1), (5341, 5395, 0)] p = some 1) _ i2)
  have hpi := f2.mono (show i + 1 ≤ F by omega)
  have hr := List.getElem?_eq_getElem hi
  have hd : W.Done u i := hpi i (Nat.lt_succ_self i)
  obtain ⟨hw, n', u0, b1, b2⟩ := back_rec i2 hi (hpi.mono (Nat.le_succ i)) hr (valid_done TN hi hd)
  have b3 := epi_rnd (W := W) hw i
  obtain rfl : n' = n := by omega
  have hld : ld u.1 = c := by rw [h1]; unfold ld; omega
  rw [hld] at b2
  obtain ⟨a, ha⟩ := hd ((own_of hr).2 (by rw [b2]; rfl) : ownAt W.runs u i 0 0 = some _)
  refine ⟨a, acc_empty.2 ⟨by omega, u, i, a, hpi.mono (Nat.le_succ i), hi, by omega, ⟨i2, hld, ?_⟩, ⟨0, _, ha⟩, .inl ⟨rfl, _, _, _, ha, ⟨_, _, rfl⟩, .inr rfl⟩⟩⟩
  unfold seatE rk; rw [h1, h2, h3]; omega
end World
end Lachesis.MegaMoe
