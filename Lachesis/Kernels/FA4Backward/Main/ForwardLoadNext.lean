import Kernels.FA4Backward.Main.ForwardClearLoad
import Kernels.FA4Backward.Main.ForwardFired
import Kernels.FA4Backward.Main.LoadReadStatGet

/-! # An elected loader pays every seat on its current page

For the final Qᵗ, the page also contains the tail polls. Use a
strictly shorter bound for the send, independent of those polls. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named Load

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j n k m r p c : Nat} {b : Bool}

open Load.Feed
variable {z : Load.Feed}

theorem Clock.sent (ctx : Clock σ D pos (due z.ready i))
    (tick : z.Ticket true D t (block t) i k) (hw : warp t = 13) :
    Indexed σ D t (pos t) (z.sendAt true D t i k) := by
  have hi := tick.turn
  have time : due z.ready i = 8*z.sectionNo (work D t) i := by
    cases z <;> simp [sectionNo,Load.Feed.ready,due,min_eq_left (show i+1 ≤ work D t from hi)]
  have room : z.sectionNo (work D t) i ≤ work D t := by
    unfold sectionNo
    split <;> omega
  rw [time] at ctx
  apply crossed ctx.before ctx.emb tick.active
  apply (ctx.loading tick.active hw room).less
  change (loadBook D t).baseAt _+z.send true D t i k+1 ≤ (loadBook D t).baseAt _+_
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  unfold loadingEnd
  split
  · next last =>
    have qt : z = .qt := by unfold sectionNo at last; split at last <;> first | assumption | omega
    subst z
    have lim := tick.limit
    have w := tick.width
    change k < nFull (block t) 304 + 1 at lim
    simp only [Load.Feed.send,Load.Feed.slot,Load.Feed.loading,hi.ne,localWord,ite_self,readsLast,
      List.length_append,List.length_cons,wake,Load.Feed.pick_width,Segment.expect_width,
      Segment.tensor_width,w,Load.Feed.ready,Bool.false_eq_true,ne_eq,not_true_eq_false,and_false,
      ↓reduceIte]
    split_ifs <;> omega
  exact tick.bounds.2

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Clock.sent
