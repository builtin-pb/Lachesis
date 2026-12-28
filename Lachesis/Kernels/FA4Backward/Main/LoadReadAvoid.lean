import Kernels.FA4Backward.Main.LoadReadBody
import Kernels.FA4Backward.Main.ComputeValueReceipt

/-! # Barrier events cannot touch shared tensor or statistics storage -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}

variable {sc : Scope} {odd : Bool} {w : Told} {wr : Wr} {d l : Nat}

theorem not_poll (hp : 1024 ≤ p) (low : l ≤ 352)
    (hr : (H.runs t)[n]? = some (pollRecord (sharedBytes d l 8) sc odd w))
    (here : AtIssue H t n x) (hit : H.X.In x (some 1,sm c p)) : False := by
  obtain ⟨a,j,y,h,own⟩ := here.direct hr rfl
  rcases a with _|_|a <;> cases j <;> simp [pollRecord] at h
  all_goals
    subst y
    rw [In,fp_own own] at hit
    exact mb_away hp low (unmap hit)

theorem not_arm (hp : 1024 ≤ p) (low : l ≤ 352)
    (hr : (H.runs t)[n]? = some (signalRecord (sharedBytes d l 8) sc wr k w))
    (here : AtIssue H t n x) (hit : H.X.In x (some 1,sm c p)) : False := by
  obtain ⟨a,j,y,h,own⟩ := here.direct hr rfl
  cases a <;> cases j <;> simp [signalRecord] at h
  subst y
  rw [In,fp_own own] at hit
  exact mb_away hp low (unmap hit)

theorem not_report (hp : 1024 ≤ p) (low : l ≤ 352)
    (hr : (H.runs t)[n]? = some (reported t l w))
    (here : AtIssue H t n x) (hit : H.X.In x (some 1,sm c p)) : False := by
  rcases here.raw hr with ⟨s,m,y,hb,own⟩|⟨o,u,m,y,b,op,_,_,hb,unit,_⟩
  · cases s <;> rcases m with _|_|m <;> simp [reported] at hb
    all_goals
      subst y
      rw [In,fp_own own] at hit
      cases hit
  rcases u with _|_|u <;> cases m <;> simp [reported] at hb
  all_goals
    subst b
    rw [In,fp_unit unit] at hit
    exact mb_away hp low (unmap hit)

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.not_report
