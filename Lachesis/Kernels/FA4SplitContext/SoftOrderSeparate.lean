import Kernels.FA4SplitContext.SoftOrderPair
import Kernels.FA4SplitContext.SoftOrderTransfer
import Kernels.FA4SplitContext.SoftFeedReady
import Kernels.FA4SplitContext.CorrUnitTrace

/-! # All conflicts in the first 128 columns at an arbitrary cut

The lane and matrix paths use the same physical cell and the same
generation count. The sole same-instruction exception is the model's
ordinary accumulator dependency. -/
namespace Lachesis.FA4SplitContext.Soft.Order
open Front Flow Exec Prepare Tile Matrix
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}
  {i j x u row col : Nat} {e r z w : H.E}
  {o v : Access Location H.E .unit} {y : Ev Location}

private theorem high (C : Corr.Fix.Certified H) (U : H.Units)
    (ht : t.1.val=1) (hw : t.2.2.val/128=2)
    (issue : H.X.ev z=.own t (t,i) 0 y) (unit : H.X.ev e=.unit z o)
    (hit : H.X.In e (some 1,.cell t.2.1.val row col)) : 128≤col := by
  obtain ⟨_,_,_,_,_,site⟩ := C.locate U ht hw issue unit
  cases site <;> have here := Corr.Fix.Guard.raw_cell unit hit <;>
    simp only [Corr.Fix.Block.cell,List.mem_singleton,Prod.mk.injEq,Loc.cell.injEq] at here <;> omega

theorem identify (C : Corr.Fix.Certified H)
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (U : H.Units) (K : Soft.Certified H) (N : Numeric H) (hcol : col<128)
    (unit : H.X.ev e=.unit z o) (hit : H.X.In e (some 1,.cell x row col))
    (law : (Feed.plan H x (col/64)).Rules H.X) :
    UnitCell H x row col e ∧
      (Route.Window H x (col/64) col e ∧ (Route.QK H x (col/64) e ∨ Route.PV H x (col/64) e) ∨
        Row H x (col/64) row e ∧ Slice H x (col/64) col e) := by
  obtain ⟨hr,_,_,t,i,ht,rfl,(⟨lim,_,issue,_⟩|⟨warp,_,_,_,issue⟩)⟩ :=
    Tensor.Seat.source F unit hit
  · by_cases low : t.2.2.val<256
    · exact (transfer F D G R K N U ht low issue unit hit law).imp_right Or.inr
    exact (hcol.not_ge (high C U ht (by omega) issue unit hit)).elim
  exact (Route.matrix F D G R U ht warp issue unit hcol hit hr).imp_right Or.inl

theorem units_ordered (C : Corr.Fix.Certified H)
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (U : H.Units) (K : Soft.Certified H) (N : Numeric H) (hcol : col<128)
    (ev1 : H.X.ev e=.unit z o) (ev2 : H.X.ev r=.unit w v)
    (hit1 : H.X.In e (some 1,.cell x row col)) (hit2 : H.X.In r (some 1,.cell x row col))
    (writes : H.X.Writes e) :
    H.X.Cause e r ∨ H.X.Cause r e ∨
    (H.X.SameUnit e r ∧ ¬(H.X.operand? r).any (· != .acc)) := by
  by_cases diff : H.X.SameUnit e r → (H.X.operand? r).any (· != .acc)
  case neg =>
    push Not at diff
    exact .inr (.inr diff)
  have ne : e≠r := by
    rintro rfl
    have bad := diff ⟨z,by rw [issueOf,ev1],by rw [issueOf,ev1]⟩
    obtain ⟨_,op⟩ := o
    cases op <;> simp [Exec.operand?,acc?,ev1,Op.operand?,Writes,Op.writes] at bad writes
  have hu : col/64<2 := by omega
  have law := Feed.protocol (x:=x) F D G R K C hu
  obtain ⟨a,left⟩ := identify C F D G R U K N hcol ev1 hit1 law
  obtain ⟨b,right⟩ := identify C F D G R U K N hcol ev2 hit2 law
  have order : H.X.BaseCause e r ∨ H.X.BaseCause r e := by
    rcases left with ⟨w1,prod⟩|⟨lane,window⟩ <;> rcases right with ⟨w2,next⟩|⟨other,stage⟩
    · exact Route.pair F K hu law prod next writes diff
    · exact compare w1 stage
    · exact (compare w2 window).symm
    exact lane.pair other writes diff
  rcases order with before|after
  · exact .inl (a.cause b before ne)
  exact .inr (.inl (b.cause a after ne.symm))

end Lachesis.FA4SplitContext.Soft.Order
#print axioms Lachesis.FA4SplitContext.Soft.Order.units_ordered
