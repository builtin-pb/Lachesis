import Kernels.FA4Backward.Main.LoadReadMark
import Kernels.FA4Backward.Main.LoadReadUnits

/-! # Handshake actions in the product-issuing warp -/

namespace Lachesis.Backward.Main.Load
open Front Setup Main.Bundle Main.Issuer

set_option maxHeartbeats 1200000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {z : Feed} {i n pc : Nat}

theorem label_ask (h : Active D t) (hw : warp t = 12) (even : block t%2 = 0)
    (z : Feed) (tile : z.localWord = false)
    (turn : i < work D t) (first : z = .kt → i = 0)
    (idx : n = z.pollAt false D t i) :
    Label D t n (Issuer.waitAt t z.ready (i%2)) := by
  have ok : z.Valid false (work D t) i := ⟨turn,fun e => ⟨rfl,first e⟩⟩
  have role : z.roleOf false t := by simp [Feed.roleOf,hw,even,tile]
  have rd : pollOrder z.ready = .acquire := by cases z <;> decide
  rw [idx]
  simpa only [Feed.poll,Feed.phase,Feed.testScope,even,rd,Feed.offset,tile,Issuer.waitAt,
    Feed.consume_parity,Bool.not_false,Bool.false_eq_true,↓reduceIte] using Label.poll h role ok

theorem label_back (h : Active D t) (hw : warp t = 12) (even : block t%2 = 0)
    (z : Feed) (tile : z.localWord = false) (kt : z ≠ .kt)
    (turn : i < work D t)
    (idx : lane t = leader D t → n+1 = z.sendAt false D t i 0) :
    Labeled D t n (Issuer.report D t pc (z.ready+8)) := by
  apply Tagged.chosen
  intro chosen
  rw [idx chosen]
  exact .report (fun r hr => Feed.multicast_ticket h hw even chosen turn tile kt hr) tile

theorem label_warm (h : Active D t) (hw : warp t = 12) (even : block t%2 = 0) :
    Labeled D t ((mmaBook D t).baseAt 0) (warm D t ++ [waitAt t 320 0]) := by
  have hi := h.tiles.1
  refine Tagged.append ?_ (Tagged.one (label_ask h hw even .kt rfl hi (by simp) ?_))
  unfold warm
  refine Tagged.append ?_ (label_back (pc:=951) h hw even .g rfl (by decide) hi ?_)
  refine Tagged.append ?_ (Tagged.clear Off.value)
  refine Tagged.append ?_ (Tagged.clear (Off.cons (Off.waitAt (p:=72) (by decide)) (Off.one .fence)))
  refine Tagged.append ?_ (Tagged.clear (Off.reports (p:=80) (by decide)))
  refine Tagged.append ?_ (Tagged.clear Off.score1)
  refine Tagged.append ?_ (Tagged.clear (Off.cons (Off.waitAt (p:=88) (by decide)) (Off.one .fence)))
  refine Tagged.append ?_ (Tagged.one (label_ask h hw even .g rfl hi (by simp) ?_))
  refine Tagged.append ?_ (label_back (pc:=838) h hw even .q rfl (by decide) hi ?_)

  refine Tagged.append ?_ (Tagged.clear (Off.reports (p:=64) (by decide)))
  refine Tagged.append ?_ (Tagged.clear Off.score0)
  refine Tagged.cons (.inr (label_ask h hw even .q rfl hi (by simp) ?_))
    (Tagged.clear (Off.cons (Off.waitAt (p:=72) (by decide)) (Off.one .fence)))
  all_goals
    try intro chosen
  all_goals
    simp only [Feed.sendAt,Feed.pollAt,Feed.pageStart,Feed.sectionNo,Feed.book,Feed.slot,
      Feed.localWord,Feed.send,Feed.sendBack,Feed.sendQ,Feed.usingTile,even,or_true,reduceCtorEq,Bool.false_eq_true,
      ↓reduceIte,warm,List.length_append,List.length_cons,List.length_nil]
    try
      have e : (report D t 951 24).length = 2 :=
        (Feed.pick_width ..).trans (ite_eq_left (by assumption : lane t = leader D t))
      rw [e]
    all_goals omega

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.label_warm
