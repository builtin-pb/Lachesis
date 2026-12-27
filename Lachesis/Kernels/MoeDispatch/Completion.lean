import Kernels.MoeDispatch.Maps.Answers
import Kernels.MoeDispatch.Send.Exit
import Kernels.MoeDispatch.Combine.End
import Kernels.MoeDispatch.Launch.Idle

/-! # A terminal thread of any of the six grids exits

Recover every map answer from the preceding dispatch, so the
control path argument applies to combine as well. -/

namespace Lachesis.Dispatch.History
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C}

theorem Ready.exits (R : H.Ready) (D : H.Sends) (t : S.Thread) (present : H.Present t) :
    H.Exits t := by
  by_cases hd : t.1.val/8%6=1
  · exact R.send_exit hd present
  by_cases hc : t.1.val/8%6=5
  · exact (D.answers R).exits R hc
  exact H.local_exit (by omega) (fun P => R.local_aligned P hd hc)

theorem present (full : S.prog.Executes H.runs H.X) (t : S.Thread) : H.Present t :=
  fun _ _ _ _ h => full.own_event h

end Lachesis.Dispatch.History
#print axioms Lachesis.Dispatch.History.Ready.exits
