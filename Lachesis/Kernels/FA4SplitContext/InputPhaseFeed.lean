import Kernels.FA4SplitContext.InputPhaseCommon
import Kernels.FA4SplitContext.SoftFeedReady
import Kernels.FA4SplitContext.SoftBell

/-! # Score, probability and correction return phases -/
namespace Lachesis.FA4SplitContext.Tile.Input.Window
open Front Flow Prepare Exec Classical
open Corr.Fix (Block)
open Corr.Fix.Overlay
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {x o j k i n m s d : Nat} {e w z : H.E} {r : Record}
variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
  (C : Soft.Certified H) (K : Corr.Fix.Certified H)

include F C K in
theorem bell (hs : s<2) (send : Low.Sender H x (208+8*s) e) : Valid H e := by
  refine protocol (port:=none) (Soft.Link.exchange_rules F C K x hs) ?_ send
  have inside : ¬ Low.apart (208+8*s) := by unfold Low.apart; omega
  rcases send with ⟨t,i,n,tx,v,ht,hx,where_,stage⟩|signal
  · obtain ⟨hw,rfl,rfl⟩ := where_.resolve_left inside
    exact ⟨_,_,t,i,v,⟨ht,hx,hw⟩,rfl,rfl,stage⟩
  exact (inside signal.1).elim

include F D G R C K in
theorem feed (port : Soft.Feed.Port) (hs : s<2)
    (send : Low.Sender H x (port.base+8*s) e) : Valid H e :=
  protocol (Soft.Feed.protocol (x:=x) F D G R C K hs)
    (Soft.Feed.classified (w:=port) C hs (Soft.Feed.producers F D G R K hs) send) send

end Lachesis.FA4SplitContext.Tile.Input.Window
#print axioms Lachesis.FA4SplitContext.Tile.Input.Window.feed
#print axioms Lachesis.FA4SplitContext.Tile.Input.Window.bell
