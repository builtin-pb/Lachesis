import Kernels.FA4SplitContext.InputUnitRead
import Kernels.FA4SplitContext.InputUnitByte

/-! # Global inputs of asynchronous units -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}
  (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
  (ht : t.1.val=1) {r z : H.E} {b : Access Location H.E .unit} {l : Location}
include F D G R U ht

theorem unit_source (ev : H.X.ev r = .unit z b) (who : H.X.thOf r = some t)
    (hit : H.X.In r l) (sp : H.X.space l = .global) :
    Async.Source c p t.2.1.val b ∧ ∃ i, H.X.ev z=.own t (t,i) 0 (.issue .bulkMb) := by
  obtain ⟨_,_,_,mark,_⟩ := Async.issued ev who
  exact Async.loader_source F D G R U ht ev who
    (fun w => Tile.unit_not_global H ht ev mark w hit sp) (Async.loader_step F ht ev who hit sp)

theorem unit (ev : H.X.ev r = .unit z b) (who : H.X.thOf r = some t)
    (_rd : H.X.Reads r) (hit : H.X.In r l) (sp : H.X.space l = .global) :
    (∃ x ∈ [Buffer.q,.k,.v], ∃ j<c.bytes x, AtByte f.ℓ (c.base x+j) l) ∨
    ∃ j<c.bytes .maps, AtByte f.ℓ (c.base .maps+j) l :=
  (unit_source F D G R U ht ev who hit sp).1.byte ht ev hit

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.unit
