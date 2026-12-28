import Kernels.MoeDispatch.Length.Send
import Kernels.MoeDispatch.Length.Combine
import Kernels.MoeDispatch.Launch.Exit
import Kernels.MoeDispatch.Combine.Aligned

/-! # A uniform run bound for all launch sequences

Each aligned prefix of a full history contains the entire run.
The unrolled local launches have only short branches. Dispatch
and combine use the separate bounds on their loop nests.
-/

namespace Lachesis.Dispatch.History
open Front

variable {S : Launches} {C : Calls} {route : Combine.Router} (H : History S C)

theorem bounded (full : S.prog.Executes H.runs H.X) (D : H.Sends)
    (A : Combine.Replay H route) (t : S.Thread) : (H.runs t).length ≤ 2^34 := by
  have present : ∀ t, H.Present t := fun _ _ _ _ _ h => full.own_event h
  have R : H.Ready := .inl present
  by_cases hd : t.1.val/8%6 = 1
  · rw [← (D.aligned t hd).whole (present t)]
    have p := D.plan t hd
    exact ((D.path t).upper p.walk).trans (p.end_bound.trans (by decide))
  by_cases hc : t.1.val/8%6 = 5
  · rw [← (A.aligned R hc).whole (present t)]
    have p := A.path t hc
    exact ((A.view t).upper (p.front.join p.back)).trans (p.end_bound.trans (by decide))
  obtain ⟨P⟩ := H.of_issued t (fun _ => True)
  rw [← (R.local_aligned P hd hc).whole (present t)]
  have stage : t.1.val/8%6 = 0 ∨ t.1.val/8%6 = 2 ∨ t.1.val/8%6 = 3 ∨ t.1.val/8%6 = 4 := by omega
  rcases stage with hk|hk|hk|hk
  · obtain ⟨p⟩ := Prepare.trace P hk
    apply (P.upper p.walk).trans
    unfold Prepare.joinAt Site.prepareBarrier entry
    split_ifs <;> omega
  · obtain ⟨p⟩ := Sanitize.trace P hk
    apply (P.upper p.walk).trans
    unfold Sanitize.last entry
    split_ifs <;> omega
  · obtain ⟨p⟩ := Expert.trace P hk
    apply (P.upper p.walk).trans
    unfold Expert.after entry
    split_ifs <;> omega
  obtain ⟨p⟩ := Stage.trace P hk
  apply (P.upper p.walk).trans
  unfold Stage.last Stage.tailAt Stage.joinAt entry
  split_ifs <;> omega

end Lachesis.Dispatch.History
#print axioms Lachesis.Dispatch.History.bounded
