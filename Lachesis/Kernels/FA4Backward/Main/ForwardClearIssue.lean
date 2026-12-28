import Kernels.FA4Backward.Main.ForwardClock
import Kernels.FA4Backward.Main.ForwardWorkers
import Kernels.FA4Backward.Main.PulseProducts

/-! # Dependencies of the two product issue cuts -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}


open Pulse Main.Issuer Main.Bundle

variable {a : Act}

theorem Clock.ask (ctx : Clock σ D pos r) (h : Active D t)
    (hw : issuing t) (z : Load.Feed) (tile : z.localWord = false)
    (turn : i < work D t) (first : z = .kt → i = 0)
    (lt : 8*(if z = .qt then i+1 else i)+1 < r)
    (eq : n = z.pollAt false D t i) : Charge σ D pos t n a := by
  have role : z.roleOf false t := by simpa [Load.Feed.roleOf,tile] using hw.1
  refine ctx.load (i:=i) h role ⟨turn,fun e => ⟨rfl,first e⟩⟩ ?_ eq
  intro j hj
  change j+1 = i+1 at hj
  obtain rfl := Nat.succ.inj hj
  cases z <;> simp [Load.Feed.offset,Load.Feed.ready,Load.Feed.localWord,due,hw.2] at tile lt ⊢ <;> exact lt

theorem Clock.freeP (ctx : Clock σ D pos r) (h : Active D t)
    (hw : issuing t) (hi : i ≤ work D t)
    (lt : i = 0 ∨ 8*(i-1)+3 < r)
    (eq : n = at72 D t i) : Charge σ D pos t n a := by
  refine ctx.pulse h (.scoreFree i hw) hi (by simp) (seen72 hw hi).hit ?_ eq
  intro j hj
  change 8*j+3 < r
  omega

theorem Clock.gradEmpty (ctx : Clock σ D pos r) (h : Active D t)
    (hw : issuing t) (hi : i ≤ work D t) (lt : 8*i ≤ r)
    (eq : n = at88 D t i) : Charge σ D pos t n a := by
  refine ctx.pulse h (.gradFree i hw) hi (by simp) (seen88 hw hi).hit ?_ eq
  intro j hj
  change 8*j+6 < r
  omega

theorem Clock.queryEmpty (ctx : Clock σ D pos r) (h : Active D t)
    (hw : issuing t) (hi : i < work D t) (lt : 8*(i+1) ≤ r)
    (eq : n = at152 D t i) : Charge σ D pos t n a := by
  refine ctx.pulse h (.queryFree i hw) hi.le (by simp) (seen152 hw hi).hit ?_ eq
  intro j hj
  change 8*(j+1)+7 < r
  omega

theorem Clock.localReady (ctx : Clock σ D pos (8*(i+1)+4)) (h : Active D t)
    (hw : issuing t) (hi : i+1 ≤ work D t)
    (eq : n = at96 D t (i+1)) : Charge σ D pos t n a := by
  refine ctx.pulse h (.localDS i hw) hi (by simp) (seen96 hw hi (by omega)).hit ?_ eq
  intro j hj
  change 8*(j+1)+3 < 8*(i+1)+4
  omega

theorem Clock.remoteReady (ctx : Clock σ D pos (8*(i+1)+4)) (h : Active D t)
    (hw : issuing t) (hi : i+1 ≤ work D t)
    (eq : n = at352 D t (i+1)) : Charge σ D pos t n a := by
  refine ctx.pulse h (.remoteDS i hw) hi (by simp) (seen352 hw hi (by omega)).hit ?_ eq
  intro j hj
  change 8*j+7 < 8*(i+1)+4
  omega

theorem Clock.initial (ctx : Clock σ D pos (8*0+2)) (h : Active D t) (hw : issuing t) :
    Clear σ D pos t ((mmaBook D t).baseAt 0) (early0 D t) := by
  have lo := h.tiles.1
  unfold early0
  refine Tagged.append ?_ reports
  refine Tagged.append ?_ (Tagged.clear Off.score1)
  refine Tagged.append ?_ (Tagged.cons (.inr (ctx.gradEmpty h hw lo.le (by omega) ?_))
    (Tagged.clear (Off.one .fence)))
  refine Tagged.append ?_ (Tagged.one (ctx.ask h hw .g rfl lo (by simp) (by decide) ?_))
  refine Tagged.append ?_ reports
  refine Tagged.append ?_ reports
  refine Tagged.append ?_ (Tagged.clear Off.score0)
  refine Tagged.cons (.inr (ctx.ask h hw .q rfl lo (by simp) (by decide) ?_))
    (Tagged.cons (.inr (ctx.freeP h hw lo.le (.inl rfl) rfl)) (Tagged.clear (Off.one .fence)))
  all_goals
    simp [at88,wait88,initial88,Load.Feed.pollAt,Load.Feed.pageStart,Load.Feed.sectionNo,
      Load.Feed.book,hw.2,Load.Feed.slot,Load.Feed.localWord,Load.Feed.usingTile] <;> omega

theorem Clock.warm (ctx : Clock σ D pos (8*0+4)) (h : Active D t) (hw : issuing t) :
    Clear σ D pos t ((mmaBook D t).baseAt 0) ((mmaBook D t).turn 0) := by
  have lo := h.tiles.1
  change Clear _ _ _ _ _ (Issuer.warm D t ++ [waitAt t 320 0])
  refine Tagged.append ?_ (Tagged.one (ctx.ask h hw .kt rfl lo (by simp) (by decide) ?_))
  unfold Issuer.warm
  refine Tagged.append ?_ reports
  refine Tagged.append ?_ (Tagged.clear Off.value)
  refine Tagged.append ?_ (Tagged.cons (.inr (ctx.freeP h hw
    (show 1 ≤ work D t from lo) (by decide) ?_)) (Tagged.clear (Off.one .fence)))
  exact (ctx.lower (s:=8*0+2) (by decide)).initial h hw
  all_goals
    simp [at72,wait72,first72,initial88,Load.Feed.pollAt,Load.Feed.pageStart,Load.Feed.sectionNo,
      Load.Feed.book,hw.2,Load.Feed.slot,Load.Feed.localWord,Load.Feed.usingTile]
  all_goals omega

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.warm
