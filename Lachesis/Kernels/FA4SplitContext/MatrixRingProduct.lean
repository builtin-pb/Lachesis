import Kernels.FA4SplitContext.MatrixRingSource
import Kernels.FA4SplitContext.MatrixSlotsVisit

/-! # Ring positions of arbitrary visible matrix units -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Reader
open Front Flow Exec Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)
open Index (takeKV giveKV)
open Leader (base)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t l : S.Thread} {B : Block c} {x s k i j : Nat}
  {R : Reader H B t} {e z w : H.E}

theorem locate (R : Reader H B t)
    (ht : l.1.val=1) (hx : l.2.1.val=t.2.1.val)
    (hw : l.2.2.val/32=12) {a b ws op}
    (ev : H.X.ev z=.own l (l,i) 0 (.issue (.mma a b ws)))
    (unit : H.X.ev w=.unit z op) :
    l=t ∧ ∃ j, Combine.Point R.path i (base c p t B.b+j) ∧ Index.Chosen (Soft.size B-1) j := by
  obtain ⟨_,_,_,_,hr,busy,issued⟩ := H.issuer unit
  cases issued.symm.trans ev
  obtain rfl := R.lane_eq ht hx hw ev hr busy
  obtain ⟨_,y,pt,get,shape⟩ := Combine.at_point R.path (R.ok.seen ev) hr
    (by rintro rfl;exact busy rfl)
  obtain ⟨j,rfl,site⟩ := R.in_visit get shape busy
  obtain ⟨_,_,eq,at_⟩ := H.own ev
  cases eq
  rw [ownAt,hr,Option.bind_some] at at_
  obtain ⟨st,mem,item⟩ := Option.bind_eq_some_iff.mp at_
  refine ⟨rfl,j,pt,?_⟩
  have fired : Index.Fires y := ⟨_,_,shape,busy,a,b,ws,
    List.mem_flatten.mpr ⟨_,List.mem_of_getElem? mem,List.mem_of_getElem? item⟩⟩
  simpa only [Nat.zero_add] using Index.all_slots site fired

theorem Gave.completed (post : R.Gave k e) {a b ws}
    (pt : Combine.Point R.path i (base c p t B.b+j))
    (ev : H.X.ev z=.own t (t,i) 0 (.issue (.mma a b ws)))
    (edge : H.X.IssueEdge z w) (lt : j < giveKV (Soft.size B-1) k) :
    H.X.CompletedBy w e := by
  obtain ⟨done,_,q,sig⟩ := post
  have sent : Combine.Point R.path (R.pos (giveKV (Soft.size B-1) k))
      (base c p t B.b+giveKV (Soft.size B-1) k) := .inl ⟨done,rfl⟩
  have before := (pt.order sent).mpr (Nat.add_lt_add_left lt _)
  exact Issued.reported (a:=.mma a b ws) ⟨edge.2,by rw [asyncOp,ev]⟩ edge.1 rfl
    (H.po ev sig.issuer (.inl before)) (by rw [asyncOp,sig.issuer]) (by rw [issueOf,sig.event])

end Lachesis.FA4SplitContext.Tile.Matrix.Reader
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Reader.locate
