import Kernels.MegaMoe.Jobs
import Kernels.MegaMoe.JobsN

/-! # In a run that ends every task is done -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- A thread that is past the farewell, in a run that ended. -/
theorem some_aft (hx : (k.prog d).Executes W.runs W.H) (hc : (k.prog d).Complete W.runs) : ∃ (e : W.E) (t : Thread k) (i j : Nat) (y : Ev Loc), W.H.ev e = .own t (t, i) j y ∧ Aft W t i := by
  obtain ⟨u, -, hu, -⟩ := W.thread 0 0 0 (by decide) (by decide) (by decide)
  obtain ⟨z, m, hz, hA⟩ := last_exit told_all_right hx hc hu
  exact ⟨z, u, m, 0, _, hz, hA⟩

/-- **Every task is made**: sixteen for the first matrix and eight for the second, of every block of rows. -/
theorem made (hx : (k.prog d).Executes W.runs W.H) (hc : (k.prog d).Complete W.runs) : ∀ b < blocksTo k C 16, (∀ s < 16, ∃ c n, W.Job c n 1 b s) ∧ ∀ s < 8, ∃ c n, W.Job c n 2 b s := fun b hb => by
  obtain ⟨e, t, i, j, y, he, hA⟩ := some_aft hx hc
  exact ⟨fun s hs => let ⟨c, n, h, _⟩ := jobs_over he hA (.inl ⟨rfl, hs⟩) hb; ⟨c, n, h⟩, fun s hs => let ⟨c, n, h, _⟩ := jobs_over he hA (.inr ⟨rfl, hs⟩) hb; ⟨c, n, h⟩⟩

/-- **And every thread that takes tasks goes through each of its pair's, to the end**: it is at its wait for the task at `r1`, at the next wait at `r2`, and in the task's round between them. -/
theorem gone_through (hx : (k.prog d).Executes W.runs W.H) (hc : (k.prog d).Complete W.runs) {c n kd b s : Nat} (h : W.Job c n kd b s) (hk : kd ≠ 0) {v : Thread k} (hv : Con v) (hl : ld v.1 = ld c) :
    ∃ r1 r2, r1 < r2 ∧ r2 < (W.runs v).length ∧ W.Past v r2 ∧ Fore W v r2 ∧ W.pc v r1 = (lp v).K ∧ rnd W v r1 = n ∧ W.pc v r2 = (lp v).K ∧ rnd W v r2 = n + 1 ∧ ∀ m, r1 < m → m ≤ r2 → rnd W v m = n + 1 := by
  obtain ⟨e, t, i, j, y, he, hA⟩ := some_aft hx hc
  have TN := W.told_lanes
  obtain ⟨K, p, s1, x1, b0, w, i1, e1, x, a1, a2, a3, a4, a5, a6, rfl, rfl, rfl⟩ := job_tix TN h hk
  have hb : x % 2 ^ 32 / wd s1 < blocksTo k C 16 := by rw [← blocks_all]; exact Nat.div_lt_of_lt_mul a6
  obtain ⟨c', n', h', H⟩ := jobs_over he hA (kd := kd s1) (b := x % 2 ^ 32 / wd s1) (s := slice s1 (ld c) (x % 2 ^ 32)) (by
    rcases kd_cases s1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, by unfold slice; rw [h2]; omega⟩
    · exact .inr ⟨h1, by unfold slice; rw [h2]; omega⟩) hb
  obtain ⟨g1, rfl⟩ := job_once h h' hk
  obtain ⟨e2, i2, j2, y2, f1, f2, f3⟩ := H v hv (hl.trans g1)
  have hi := ev_lt f1
  have hp := past_of f1
  obtain ⟨r2, q1, q2, q3⟩ := visit (st := W.st v) (K := (lp v).K) (m := n + 1) (j := i2) (by unfold rnd at f3; omega)
  obtain ⟨r1, p1, p2, p3⟩ := visit (st := W.st v) (K := (lp v).K) (m := n) (j := r2) (by omega)
  have hr2 := q1.trans hi
  refine ⟨r1, r2, p1, hr2, hp.mono q1.le, fore_con hv hr2 (hp.mono q1.le) (by rw [show W.pc v r2 = _ from q2]; exact (con_K hv).1), p2, p3, q2, q3, fun m m1 m2 => ?_⟩
  have h1 := (W.way v).cnt_mono (K := (lp v).K) (show r1 + 1 ≤ m from m1)
  have h2 := (W.way v).cnt_mono (K := (lp v).K) m2
  simp only [cnt, ite_eq_left p2] at h1
  unfold rnd; omega
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.made
#print axioms Lachesis.MegaMoe.World.gone_through
