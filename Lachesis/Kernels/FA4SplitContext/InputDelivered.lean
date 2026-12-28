import Kernels.FA4SplitContext.InputOrdered
import Kernels.FA4SplitContext.InputMailbox

/-! # Matrix operands in all issued prefixes -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Exec W15
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x i j o k pc : Nat}
  {r : Record} {q e z : H.E} {l : Location} {b : Access Location H.E .unit}
  {y : Access Location Empty .thread}
  (F : Frame H) (D : Domains H) (G : Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
local notation "byte" => Corr.Fix.Output.atByte
include F D G R U

theorem delivered (K : Corr.Fix.Certified H) (ev : H.X.ev e=.unit z b)
    (hit : H.X.In e (byte x j)) (nw : ¬H.X.Writes e) :
    KV.Delivered H (byte x j) e := by
  obtain ⟨t,ht,who⟩ := from_shared ev hit
  obtain ⟨hw,_,i,d,dims,ws,issue⟩ := mma F D G R U ht ev who hit nw
  obtain ⟨B,⟨M⟩⟩ := Matrix.Reader.available F D G R ht hw issue ev
  obtain ⟨u,_,⟨A⟩⟩ := Loader.runner (B:=B) F D G R ht M.owner
  rcases M.span U issue ev hit with
    ⟨s,hs,j,hj,k,hk,_,pt,act,read,_⟩|⟨k,take,rd,hi⟩
  · exact KV.query_order A M U K hs hj hk pt act read hit
  exact KV.copy_order A U K take rd hi hit

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.delivered
