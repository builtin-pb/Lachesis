import Kernels.FA4SplitContext.CorrUnitTrace

/-! # A correction store cannot write the score or probability columns
The issue alone suffices, including in a prefix ending at the transfer. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread}
  {i row col : Nat} {e z : H.E} {op : Access Dispatch.Location H.E .unit}

theorem store_range (C : Certified H) (U : H.Units)
    (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val)
    (ht : t.1.val=1) (hw : t.2.2.val/128=2)
    (iss : H.X.ev z=.own t (t,i) 0 (.issue .tcSt))
    (ev : H.X.ev e=.unit z op)
    (hit : H.X.In e (some 1,.cell t.2.1.val row col)) : 128 ≤ col := by
  obtain ⟨_,_,ok⟩ := C.active ht hw B owner
  obtain ⟨_,_,_,_,hr,busy,issue⟩ := H.issuer ev
  cases iss.symm.trans issue
  cases Block.locate U hw ok iss ev hr busy with
  | @store j u d _ _ _ _ _ =>
    rw [In,fp_unit ev,List.map_singleton,List.mem_singleton] at hit
    change (some 1,Loc.cell t.2.1.val row col) = Block.cell t u d at hit
    simp only [Block.cell,Prod.mk.injEq,Loc.cell.injEq] at hit
    omega

end Lachesis.FA4SplitContext.Corr.Fix
#print axioms Lachesis.FA4SplitContext.Corr.Fix.store_range
