import Kernels.MegaMoeEightGpus.TaskV
import Kernels.MegaMoeEightGpus.RowU
import Kernels.MegaMoeEightGpus.Owed
import Kernels.MegaMoeEightGpus.Fine
import Kernels.MegaMoeEightGpus.Trap

/-! # No line of a kernel fails

What each thread is owed at its lines (`Told'`), it is told: by the sums that ranks send one another (`Sums`), and by the counts that anybody has stored (`Counted`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- **Every thread's numbers are in their ranges**, at every record. -/
theorem owed_all (S : Sums W) (N : Counted W.X) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) : W.Owed t i :=
  owed_of (fun _ _ hj hp _ => loads_in S hj hp) (fun _ _ hj hp _ _ => near N hj hp) t i hi hp

/-- **What a line rests on, its thread has been told.** -/
theorem told_all (S : Sums W) (N : Counted W.X) (t : Thread k) (i : Nat) (hi : i < (W.runs t).length) (hp : W.Past t i) : Told' W t i where
  owed := owed_all S N hi.le hp
  named := named_ok S hi hp
  rank h := by rcases h with h | h <;> exact rank_in N hi hp h (heads595 _ (by decide) (by decide)) (by decide) (by decide)
  row h := by
    have := (row_least N hi hp h (heads595 _ (by decide) (by decide)) (by decide) (by decide)).2.2
    simp only [rowT, Term.eval, op_add]
    exact (Nat.mod_le _ _).trans (by omega)
  col0 := no_trap hi hp
  height := height_ok S hi hp

/-- **No line of any thread fails.** -/
theorem fine_all (S : Sums W) (N : Counted W.X) {t : Thread k} {i : Nat} {r : Rec} (hr : (W.runs t)[i]? = some r) (hd : W.Done t i) : r.fails = false := fine_of (told_all S N) hr hd
end World
end Lachesis.MegaMoeEightGpus
