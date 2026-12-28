import Kernels.FA4SplitContext.CorrFeedEnd
import Kernels.FA4SplitContext.CorrColumns
import Kernels.FA4SplitContext.SoftPartner

/-! # Crossing into Tensor Memory at the two correction fences

The rescale sweep follows a 64-lane gate. The final load follows the
half's last commit instead. Both are ordered by their own tcAfter,
including when the issued unit is at the end of the visible prefix. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Exec
open Dispatch (Location Record)
open Soft.Link (Stage)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread} {st : State}
  {i j g k u h n q w pc : Nat} {v : Val} {op : AsyncOp}
  {r e z : H.E} {b : Access Location H.E .unit}
  {P : Combine.Path H t (itinerary H B t) st n}

private theorem crossing {fp cond}
    (issue : H.X.ev z=.own t (t,i) 0 (.issue op)) (tc : op.tcgen05)
    (unit : H.X.ev r=.unit z b) (plain : b.op.obj=false)
    (pt : Combine.Point P i j)
    (wait : Stage H t q k fp (.read (.strong .acquire .cta) (.wait cond) v) e)
    (before : q<P.along.pos h)
    (at_ : (itinerary H B t)[h]? = some (fenceAt pc .tcAfter)) (lt : h<j) :
    H.X.BasePath e r := by
  obtain ⟨le,_,hr,rfl,_⟩ := pt.prior lt at_
  obtain ⟨y,fence⟩ := H.earlier issue (.inl le) (n:=0) (j:=0) (by rw [ownAt,hr]; rfl)
  have wake : H.X.CausalPo e y :=
    .of (H.po wait.event fence (.inl before))
      (.inr (.inr (.inl (by rw [tcAfterFence,fence])))) (allocator_read wait.event)
  have send : H.X.CausalPo y z :=
    .of (H.po fence issue (.inl le)) (.inl (by rw [tcgen05,tcgen05,fence,issue]; exact tc.symm))
      (allocator_fence fence)
  have body : H.X.IssueEdge z r :=
    ⟨by rw [obj,acc?,unit];exact plain,by rw [issueOf,unit]⟩
  exact wake.base.trans (send.base.trans body.base)

theorem after_get (H : History c S p f a) (B : Block c) (t : S.Thread)
    (hj : j < turns c B.b B.s) (hu : u<2)
    (run : (factors H B t (turns c B.b B.s-(j+1)) u).mask u ≠ 0) :
    (itinerary H B t)[cursor H B (2*j+u) t+3]?=
      some (fenceAt (3580+232*u) .tcAfter) := by
  obtain ⟨tail,drop⟩ := phase_drop H B t hj hu
  rw [show turns c B.b B.s-1-j=turns c B.b B.s-(j+1) by omega,one,stage,if_neg run] at drop
  rw [← List.getElem?_drop,drop]
  rfl

theorem entered (ht : t.1.val=1) (hw : t.2.2.val/128=2)
    (hj : j < turns c B.b B.s) (hu : u<2)
    (run : (factors H B t (turns c B.b B.s-(j+1)) u).mask u ≠ 0)
    (issue : H.X.ev z=.own t (t,i) 0 (.issue op)) (tc : op.tcgen05)
    (unit : H.X.ev r=.unit z b) (plain : b.op.obj=false)
    (pt : Combine.Point P i w) (after : cursor H B (2*j+u) t+3<w) :
    ∃ q, Soft.Link.accepted H t.2.1.val u (Soft.Link.sub t) (j+2) q ∧ H.X.BasePath q r := by
  let m := j+1
  have lt : m < turns c B.b B.s+2 := by unfold m; omega
  have lead : slotAt H B t m u < cursor H B (2*j+u) t+3 := by
    rw [slotAt,if_neg (by unfold m; omega),if_pos (by unfold m; omega)]
    unfold m
    rw [Nat.add_sub_cancel]
    omega
  obtain ⟨le,x,hr,shape,reply⟩ := pt.prior (lead.trans after) (B.slot_get H t lt hu)
  obtain ⟨s,V,_,_,rfl⟩ := Prepare.named_done shape reply
  rw [Soft.Link.row_id ht] at hr
  obtain ⟨w,W⟩ := Soft.Link.earlier_stage (k:=2) issue (.inl le) hr rfl
  obtain ⟨q,Q⟩ := Soft.Link.earlier_stage (k:=3) issue (.inl le) hr rfl
  have num := (Soft.Link.slots ht hw hu).number lt (Soft.Link.prior_step pt (lead.trans after))
  exact ⟨q,⟨t,_,w,_,_,⟨ht,rfl,hw⟩,rfl,congrArg Nat.succ num,W,Q⟩,
    crossing issue tc unit plain pt Q (P.along.strict lead) (after_get H B t hj hu run) after⟩

theorem final_entry (hu : u<2)
    (issue : H.X.ev z=.own t (t,i) 0 (.issue .tcLd))
    (unit : H.X.ev r=.unit z b) (plain : b.op.obj=false)
    (pt : Combine.Point P i (finalAt H B t u g)) :
    ∃ q k v, Stage H t k 1 (shared t.2.1.val (160+8*u) 8)
      (.read (.strong .acquire .cta) (.wait (.parity false)) v) q ∧ H.X.BasePath q r := by
  have fence : (itinerary H B t)[outIndex H B t u+6]?=some (fenceAt (4044+609*u+1) .tcAfter) := by
    obtain ⟨tail,drop⟩ := out_drop H B t hu
    rw [← List.getElem?_drop,drop]
    rfl
  have lt : outIndex H B t u+6<finalAt H B t u g := by unfold finalAt;omega
  have back : outIndex H B t u+5 < outIndex H B t u+6 := by omega
  obtain ⟨le,_,hr,⟨_,v,rfl⟩,_⟩ := pt.prior (back.trans lt) (final_wait_get H B t hu)
  obtain ⟨q,Q⟩ := Soft.Link.earlier_stage (k:=1) issue (.inl le) hr rfl
  exact ⟨q,_,v,Q,crossing issue rfl unit plain pt Q (P.along.strict back) fence lt⟩

end Lachesis.FA4SplitContext.Corr.Fix.Block
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.entered
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.final_entry
