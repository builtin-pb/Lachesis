import Kernels.FA4Backward.Main.FinalRun

/-! # The same meetings for all lanes of a compute warp -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script Lachesis.Flow

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {S : Launches} {t : S.Thread} {D : Setup S}

private theorem sync_points (t : S.Thread) (pc : Nat) :
    (syncActs t pc).filterMap point = [.check pc (bid t).val] := rfl

private theorem finish_points (t : S.Thread) (pc : Nat) :
    (finishStrip t pc).filterMap point = [.check pc (bid t).val,.check (pc+1) 0] := rfl

private theorem open_points (D : Setup S) (t : S.Thread) :
    (opening D t).filterMap point = [.check 2742 0] := by
  unfold opening release picked gate
  split <;> rfl

private theorem burst_points (t : S.Thread) (pc : Nat) (x : Grad) (s : Nat) :
    (burst t pc x s).filterMap point =
      [.check pc (Reduce.address t (column t x s)),.check (pc+1) 0] := by
  rfl

private theorem issue_points (D : Setup S) (t : S.Thread) (pc : Nat) (x : Grad) (s : Nat) :
    (issue D t pc x s).filterMap point =
      if warp t%4 = 0 then [.check pc 0] else [] := by
  simp only [issue,picked,gate]
  split_ifs <;> rfl

theorem agree (D : Setup S) {u : S.Thread} (e : SameWarp t u) :
    (program D t).filterMap point = (program D u).filterMap point := by
  have ids : (bid t).val = (bid u).val := by simp only [bid,group,e.2.2]
  have tc (x : Grad) (s : Nat) :
      Reduce.address t (column t x s) = Reduce.address u (column u x s) := by
    simp only [Reduce.address,column,group,e.2.2]
  have bar : ([arrive t]).filterMap point = ([arrive u]).filterMap point := rfl
  have polls : (ready t 120).filterMap point = (ready u 120).filterMap point := rfl
  simp only [program,path,v0,v1,k0,k1,List.filterMap_append,sync_points,finish_points,open_points,
    burst_points,issue_points,ids,tc,bar,polls,e.2.2]

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.agree
