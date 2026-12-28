import Kernels.FA4Backward.Main.ForwardClearIssue

/-! # The middle intervals of the product script -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}

open Pulse Main.Issuer Main.Bundle

theorem Clock.preScore (ctx : Clock σ D pos (8*(i+1)+2)) (h : Active D t)
    (hw : issuing t) (hi : i+1 < work D t) :
    Clear σ D pos t ((mmaBook D t).baseAt (i+1)) (a1114 D t i) := by
  have mid : i < work D t-1 := by omega
  have lo : i < work D t := by omega
  unfold a1114
  refine Tagged.append ?_ reports
  refine Tagged.append ?_ (Tagged.clear Off.key)
  refine Tagged.append ?_ (Tagged.clear (Off.one .fence))
  refine Tagged.append ?_ (Tagged.one (ctx.gradEmpty h hw hi.le (by omega) ?_))
  refine Tagged.append ?_ (Tagged.one (ctx.ask h hw .qt rfl lo (by simp) (by simp) ?_))
  refine Tagged.append ?_ reports
  refine Tagged.append ?_ reports
  refine Tagged.append ?_ (Tagged.clear Off.score)
  refine Tagged.append ?_ (Tagged.clear (Off.one .fence))
  refine Tagged.append ?_ (Tagged.one (ctx.queryEmpty h hw lo (by omega) ?_))
  exact Tagged.one (ctx.ask h hw .q rfl hi (by simp) (by simp) (by
    simp [Load.Feed.pollAt,Load.Feed.pageStart,Load.Feed.book,hw.2,Load.Feed.localWord,
      Load.Feed.sectionNo,Load.Feed.slot,Load.Feed.usingTile]))
  all_goals
    simp [at88,wait88,at152,wait152,Load.Feed.usingTile,Load.Feed.pollAt,Load.Feed.pageStart,
      Load.Feed.book,hw.2,Load.Feed.localWord,Load.Feed.sectionNo,Load.Feed.slot,mid,min_eq_left hi.le]
    <;> omega

theorem Clock.preGrad (ctx : Clock σ D pos (8*(i+1)+2)) (h : Active D t)
    (hw : issuing t) (hi : i+1 < work D t) :
    Clear σ D pos t ((mmaBook D t).baseAt (i+1)+(a1114 D t i).length)
      ([waitAt t 16 ((i+1)%2)] ++ [Issuer.after] ++ a1210 D t ++ report D t 1155 80) := by
  refine Tagged.append ?_ reports
  refine Tagged.append ?_ (Tagged.clear Off.score)
  refine Tagged.append ?_ (Tagged.clear (Off.one .fence))
  exact Tagged.one (ctx.ask h hw .g rfl hi (by simp) (by simp) (by
    simp [Load.Feed.pollAt,Load.Feed.pageStart,Load.Feed.book,hw.2,Load.Feed.localWord,
      Load.Feed.sectionNo,Load.Feed.slot,Load.Feed.usingTile]))

theorem Clock.steadyEarly (ctx : Clock σ D pos (8*(i+1)+2)) (h : Active D t)
    (hw : issuing t) (hi : i+1 < work D t) :
    Clear σ D pos t ((mmaBook D t).baseAt (i+1)) (earlyTurn D t i) :=
  Tagged.append (ctx.preScore h hw hi) (ctx.preGrad h hw hi)

theorem Clock.derivative (ctx : Clock σ D pos (8*(i+1)+4)) (h : Active D t)
    (hw : issuing t) (hi : i+1 < work D t) :
    Clear σ D pos t ((mmaBook D t).baseAt (i+1)+(a1114 D t i).length) (a1208 D t i) := by
  have mid : i < work D t-1 := by omega
  unfold a1208
  refine Tagged.append ?_ reports
  refine Tagged.append ?_ reports
  refine Tagged.append ?_ (Tagged.clear Off.dq)
  refine Tagged.append ?_ (Tagged.clear Off.dq)
  refine Tagged.append ?_ (Tagged.clear (Off.one .fence))
  refine Tagged.append ?_ (Tagged.one (ctx.remoteReady h hw hi.le ?_))
  refine Tagged.append ?_ (Tagged.one (ctx.localReady h hw hi.le ?_))
  exact (ctx.lower (s:=8*(i+1)+2) (by omega)).preGrad h hw hi
  all_goals
    simp [at96,at352,wait96,steady96,mid]
    <;> omega

theorem Clock.middle (ctx : Clock σ D pos (8*(i+1)+4)) (h : Active D t)
    (hw : issuing t) (hi : i+1 < work D t) :
    Clear σ D pos t ((mmaBook D t).baseAt (i+1)) (Issuer.turn D t i) := by
  unfold Issuer.turn a1398
  refine Tagged.append (Tagged.append ((ctx.lower (s:=8*(i+1)+2) (by omega)).preScore h hw hi)
    (ctx.derivative h hw hi)) ?_
  refine Tagged.append ?_ reports
  refine Tagged.append ?_ (Tagged.clear Off.kv)
  refine Tagged.append ?_ (Tagged.clear (Off.one .fence))
  exact Tagged.one (ctx.freeP h hw (show i+2 ≤ work D t from hi) (by omega)
    (by simp only [at72,wait72,joined,show i+2-1=i+1 by omega,List.length_append,Nat.add_assoc]))

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.middle
