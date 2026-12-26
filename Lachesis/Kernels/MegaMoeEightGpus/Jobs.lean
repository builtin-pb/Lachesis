import Kernels.MegaMoeEightGpus.Jobs16

/-!
# The tasks: each once, in order, and all over at the end

One task a turn for both blocks of a pair (`post_pair`), what its words are (`post_words`, `post_shared`, `post_sizes`), which tasks there are (`Is`, `job_is`) and in which order a pair gets them (`job_order`) stand in Jobs4. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- **No task is given twice.** -/
theorem job_once (U : W.X.Each Uses) (S : Sums W) (O : Opened W) {c c' n n' kd b s : Nat} (h : W.Tasked c n kd b s) (h' : W.Tasked c' n' kd b s) (hk : kd ≠ 0) : ld c = ld c' ∧ n = n' := once_job U S O h h' hk
/-- **When a thread is past the farewell, every task is over**: whoever hears of tasks in the pair that had it has gone on to a later round. -/
theorem jobs_over (U : W.X.Each Uses) (S : Sums W) (O : Opened W) {e2 : W.E} {t : Thread k} {i2 j2 : Nat} {y2 : Ev Loc} (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (ht : W.Aft t i2) {kd b s : Nat} (hk : Is k C kd b s) :
    ∃ c n, W.Tasked c n kd b s ∧ ∀ v : Thread k, Con v → ld v.1 = ld c → ∃ (e1 : W.E) (i j : Nat) (y : Ev Loc), W.H.ev e1 = .own v (v, i) j y ∧ W.Fore v i ∧ n + 2 ≤ W.rnd v i := by
  obtain ⟨c, n, hc, h, h3⟩ := over_all U S O h2 ht hk
  exact ⟨c, n, h c hc, h3⟩
end World
end Lachesis.MegaMoeEightGpus
