import Kernels.FA4Backward.Main.ReduceWalk
import Kernels.FA4Backward.Main.ReducePoint

/-! # Agreement of dQ lanes across the full query interval -/

namespace Lachesis.Backward.Main.Reduce
open Front Setup Script Warp

set_option maxHeartbeats 250000
set_option maxRecDepth 16384

variable {S : Launches} {t u : S.Thread}

private theorem each (D : Setup S) (e : SameWarp t u) (i : Nat) :
    (iteration D t i).filterMap point = (iteration D u i).filterMap point :=
  Load.both (a:=loadActs t i ++ retire D t) (b:=loadActs u i ++ retire D u)
    (c:=strips D t i 0 8) (d:=strips D u i 0 8)
    (retire_agree D e i) (list_agree (f:=strip D t i) (g:=strip D u i)
      (strip_agree D e i) (List.range' 0 8))

private theorem cycles (D : Setup S) (e : SameWarp t u) (x y : Nat) (eq : x = y) :
    (iterations D t 0 x).filterMap point = (iterations D u 0 y).filterMap point := by
  subst y
  exact list_agree (f:=iteration D t) (g:=iteration D u) (each D e) (List.range' 0 x)

private theorem initial_points (t : S.Thread) :
    (start t).filterMap point =
      [.check 2880 5,.broadcast 2886 (warp t),.broadcast 2888 (block t%2)] := rfl

private theorem initial_agree (e : SameWarp t u) :
    (start t).filterMap point = (start u).filterMap point := by
  rw [initial_points t,initial_points u,e.2.1,e.2.2]

private theorem final_points (t : S.Thread) :
    (trailer t).filterMap point = [.check 3159 4,.check 3161 5] := by
  unfold trailer gate
  split <;> rfl

theorem agree (D : Setup S) (e : SameWarp t u) :
    (program D t).filterMap point = (program D u).filterMap point :=
  Load.both (a:=start t) (b:=start u)
    (c:=iterations D t 0 (work D t) ++ trailer t)
    (d:=iterations D u 0 (work D u) ++ trailer u) (initial_agree e)
    (Load.both (a:=iterations D t 0 (work D t)) (b:=iterations D u 0 (work D u))
      (c:=trailer t) (d:=trailer u)
      (cycles D e (work D t) (work D u) (work_eq D e.2.1))
      ((final_points t).trans (final_points u).symm))

end Lachesis.Backward.Main.Reduce
#print axioms Lachesis.Backward.Main.Reduce.agree
