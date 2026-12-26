import Kernels.MegaMoe.Jobs14
import Kernels.MegaMoe.Told

/-! # The tasks: each once, and all over at the end -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- Both blocks of a pair are told one task. -/
theorem post_pair {c c' n x y y' : Nat} (h : Posted W c n x y) (h' : Posted W c' n x y') (hc : ld c = ld c') : y = y' := pair_post W.told_lanes h h' hc
/-- A task's block is one of its expert's, and its rows are what that block holds. -/
theorem post_words {c n kd e q b r : Nat} (h0 : Posted W c n 0 kd) (hk : kd ≠ 0) (h1 : Posted W c n 1 e) (h2 : Posted W c n 2 q) (h4 : Posted W c n 4 b) (h5 : Posted W c n 5 r) :
    e < 16 ∧ q < blk (rowsOf C (rows k) e) ∧ b = blocksTo k C e + q ∧ r = min (rowsOf C (rows k) e - q * per (rowsOf C (rows k) e)) (per (rowsOf C (rows k) e)) := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := told_words W.told_lanes h0 hk h1 h2 h4 h5
  exact ⟨a1, a6, by rw [blocks_sum k C a1.le]; omega, a5⟩
/-- **No task is given twice.** -/
theorem job_once {c c' n n' kd b s : Nat} (h : Job W c n kd b s) (h' : Job W c' n' kd b s) (hk : kd ≠ 0) : ld c = ld c' ∧ n = n' := once_job W.told_lanes h h' hk
/-- **When a thread is past the farewell, every task is over**: whoever hears of tasks in the pair that had it has gone on to a later round. -/
theorem jobs_over {e2 : W.E} {t : Thread k} {i2 j2 : Nat} {y2 : Ev Loc} (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (ht : Aft W t i2) {kd b s : Nat} (hk : kd = 1 ∧ s < 16 ∨ kd = 2 ∧ s < 8) (hb : b < blocksTo k C 16) :
    ∃ c n, Job W c n kd b s ∧ ∀ v : Thread k, Con v → ld v.1 = ld c → ∃ (e1 : W.E) (i j : Nat) (y : Ev Loc), W.H.ev e1 = .own v (v, i) j y ∧ Fore W v i ∧ n + 2 ≤ rnd W v i :=
  over_all W.told_lanes h2 ht hk (by rw [blocks_all]; exact hb)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.jobs_over
