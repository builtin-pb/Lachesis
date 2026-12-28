import Kernels.FA4SplitContext.CorrUnitTrace

/-! # Correction transfers of a cell are ordered in their issuing thread
The Tensor Memory pipeline orders a load against a later store and a
store against either kind of transfer. Different correction lanes have
different rows. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Exec
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {s t : S.Thread} {st : State}
  {i j u v d k n : Nat} {z w e r : H.E} {x y : Ev Location}
  {b a' : Access Location H.E .unit} {P : Combine.Path H t (itinerary H B t) st n}

theorem same_cell (hs : s.1.val=1) (ht : t.1.val=1)
    (gs : s.2.2.val/128=2) (gt : t.2.2.val/128=2)
    (hd : d<128) (hk : k<128) (eq : cell s u d=cell t v k) :
    s=t ∧ u=v ∧ d=k := by
  simp only [cell,Prod.mk.injEq,Loc.cell.injEq] at eq
  exact ⟨Combine.same_thread (hs.trans ht.symm) eq.2.1 (by omega),by omega,by omega⟩

private theorem UnitAt.kind (p : UnitAt P i x b) :
    (x=.issue .tcLd ∧ ∃ v, b.op=.read .weak (.feed .tmem) v) ∨
    (x=.issue .tcSt ∧ ∃ v, b.op=.write .weak v) := by
  cases p with
  | load _ _ _ _ _ v | final _ _ _ v => exact .inl ⟨rfl,v,rfl⟩
  | store _ _ _ _ _ => exact .inr ⟨rfl,_,rfl⟩

theorem UnitAt.pipeline (p : UnitAt P i x b) (q : UnitAt P j y a')
    (left : H.X.ev z=.own t (t,i) 0 x) (right : H.X.ev w=.own t (t,j) 0 y)
    (first : H.X.ev e=.unit z b) (last : H.X.ev r=.unit w a')
    (lt : i<j) (writes : H.X.Writes e ∨ H.X.Writes r) : H.X.BasePath e r := by
  cases b
  cases a'
  rcases p.kind with ⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩ <;>
    rcases q.kind with ⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩
  · simp [Writes,acc?,first,last,Op.writes] at writes
  all_goals
    exact Pipe.base ⟨z,w,_,_,⟨by rw [issueOf,first],by rw [asyncOp,left]⟩,
      ⟨by rw [issueOf,last],by rw [asyncOp,right]⟩,H.po left right (.inl lt),
      by rw [Exec.operand?,Exec.operand?,acc?,acc?,first,last]; rfl,by intro bad; cases bad⟩

end Lachesis.FA4SplitContext.Corr.Fix.Block
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.UnitAt.pipeline
