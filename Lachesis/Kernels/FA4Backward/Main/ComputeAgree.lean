import Kernels.FA4Backward.Main.ComputeAgreeTurn
import Kernels.FA4Backward.Main.ComputeRun
import Kernels.FA4Backward.Main.FinalAgree
import Kernels.FA4Backward.Main.ReducePoint

/-! # Agreement from compute dispatch through the dK and dV reductions -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script

set_option maxHeartbeats 400000
set_option maxRecDepth 12000

variable {S : Launches} {t u : S.Thread}

private theorem start_points (t : S.Thread) :
    (before t).filterMap point =
      [.check 1614 5,.broadcast 1616 (block t%2),.broadcast 1625 (block t%2)] := rfl

private theorem begin_agree (e : SameWarp t u) :
    (before t).filterMap point = (before u).filterMap point := by
  rw [start_points t,start_points u,e.2.1]

private theorem turns_agree (D : Setup S) (e : SameWarp t u) (x y : Nat) (eq : x = y) :
    (iterations D t 0 x).filterMap point = (iterations D u 0 y).filterMap point := by
  subst y
  exact Reduce.list_agree (f:=iteration D t) (g:=iteration D u)
    (iteration_agree D e) (List.range' 0 x)

theorem agree (D : Setup S) (e : SameWarp t u) :
    (program D t).filterMap point = (program D u).filterMap point :=
  Load.both (a:=before t) (b:=before u)
    (c:=iterations D t 0 (work D t) ++ Final.program D t)
    (d:=iterations D u 0 (work D u) ++ Final.program D u) (begin_agree e)
    (Load.both (a:=iterations D t 0 (work D t)) (b:=iterations D u 0 (work D u))
      (c:=Final.program D t) (d:=Final.program D u)
      (turns_agree D e (work D t) (work D u) (work_eq D e.2.1)) (Final.agree D e))

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.agree
