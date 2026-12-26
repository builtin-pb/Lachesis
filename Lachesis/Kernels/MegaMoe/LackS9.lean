import Kernels.MegaMoe.LackS8

/-! # Nobody waits for a second task's count -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- What a lane has at line 2965: its task, and the word and the number of its wait. -/
theorem at_2965 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 2965) : ∃ n b s N, b ≤ 87 ∧ s < 16 ∧ cnt (W.st t) 2918 i = n + 1 ∧ Job W t.1 n 1 b s ∧
    (W.st t i).val (env k d t) (.disp 2322 64 0) = some (bufA k + 16814848 + 4 * b) ∧ (W.st t i).regs 2324 = some N ∧ AluOp.apply (.setp .ne 32 false) [0, N] = 0 := by
  have TN := W.told_all_right
  have hw := epi_warp hi hp (by omega)
  obtain ⟨n, u, iu, a1, a2, a3, a4⟩ := epi_task hi hp (.inl (by omega))
  rw [epi_count hw] at a1
  have hk := kind_one hi hp (by omega)
  have hb := (word_low TN a3).2.2 rfl
  have hs := (word_low TN a4).2.1 rfl
  have hva := second_at hi hp (R := 2322) (by rw [hpc]; exact line2965.2.1) (by omega) hb
  obtain ⟨N, v2, hz0⟩ := asks_zero hi hp hpc hb
  exact ⟨n, _, _, N, hb, Nat.lt_succ_of_le hs, a1, ⟨⟨u, iu, hk ▸ a2⟩, ⟨u, iu, a3⟩, ⟨u, iu, a4⟩⟩, hva, v2, hz0⟩

/-- Nothing is written to the word of a first task that has a lane before its mark. -/
theorem none_yet {t : Thread k} {i j n b s : Nat} {a : Access Loc Empty .thread} (h : W.Halts t i j a) (hpc : W.pc t i = 2965) (hw : 8 ≤ wp t) (hn : cnt (W.st t) 2918 i = n + 1) (hj : Job W t.1 n 1 b s) (hb : b ≤ 87) (hs : s < 16) {w : W.E} {l : Loc} (hl : l ∈ gl k (bufA k + (16814848 + 4 * b)) 4)
    (hw' : W.H.Writes w) (hwl : W.H.In w l) : W.H.IsInit w := by
  have early : ∀ {e : W.E} {u : Thread k} {i2 j2 : Nat} {y : Ev Loc}, W.H.ev e = .own u (u, i2) j2 y → ¬Aft W u i2 := fun he => halts_early h (c := t.1) ⟨by omega, by omega⟩ rfl (by rw [epi_count hw]; exact hn.le) hj (by decide) he
  by_contra hi
  obtain ⟨v, m, j', x, n2, s2, g1, g2, g3, g4, g5, g6⟩ := second_who early hb hl hw' hwl hi
  obtain ⟨c', n', z, iz, k3, k4, k5, k6, k7, k8, k9, k10⟩ := all_marked g1 g2 g4 (by omega) g5 g6 (s1 := s) (r := rk t) hs (rk_lt t)
  obtain ⟨m1, rfl⟩ := job_once hj k3 (by decide)
  rw [epi_count (by omega)] at k7
  have hz : z.1.val = t.1.val := by unfold ld at k4 m1; unfold rk at k5; omega
  exact no_mark_yet h hpc hw hn hz k6 k9 k10 k8 k7

variable (S : W.Stopped)
include S

/-- **No second task has counted where a first is still to be written.** -/
theorem no_2965 {t : Thread k} {i : Nat} (hR : W.Real t i) : W.pc t i ≠ 2965 := fun hpc => by
  obtain ⟨-, j, a, h, hno⟩ := hR
  obtain ⟨n, b, s, N, hb, hs, hn, hj, hva, v2, hz0⟩ := at_2965 h.lt h.past hpc
  have hw := epi_warp h.lt h.past (by omega)
  obtain ⟨-, h64, h16⟩ := buf_room W
  obtain ⟨c, u0, rfl, hc⟩ := h.spin hno ((congrArg line hpc).trans line2965.1) (.inr ⟨2324, rfl, by decide, v2⟩) hva (by omega) (by omega) (by omega) (by decide)
  have h1 := h
  rw [Nat.add_assoc] at h1
  exact h1.zero S (by omega) (by omega) (fun w' l hl hw' hwl => none_yet h hpc hw hn hj hb hs hl hw' hwl) (hc 0 hz0)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.no_2965
