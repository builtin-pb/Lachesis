import Kernels.FA4SplitContext.CorrIngress
import Kernels.FA4SplitContext.CorrFeedTerminal

/-! # A sweep returns its credit after both waits and the tcBefore fence
The no-sweep branch has no units to complete. In the other branch these
three instruction positions are fixed relative to the turn's cursor. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Exec
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread} {st : State}
  {i j g k u h n d m pc : Nat} {v : Val} {op : AsyncOp} {store : Bool}
  {r e z : H.E} {b : Access Location H.E .unit}
  {P : Combine.Path H t (itinerary H B t) st n}

private theorem done_wait {env : Env Reg Location} {s : Record}
    (shape : (tensorWait env pc store).shape m s)
    (ok : (tensorWait env pc store).reply s) :
    s.own[2]? = some [.asyncWait (.tc store)] := by
  obtain ⟨x,w,hp,_,rfl|⟨rfl,failed⟩⟩ := shape
  · rfl
  have got := ok _ _ w.ins rfl
  have valid : MeetOk x w.ins = true := by
    simp only [MeetOk,Offers.all,List.all_eq_true]
    intro j _; simp [got,hp]
  cases valid.symm.trans failed

theorem close_get (H : History c S p f a) (B : Block c) (t : S.Thread)
    (hj : j<turns c B.b B.s) (hu : u<2)
    (run : (factors H B t (turns c B.b B.s-(j+1)) u).mask u ≠ 0) (store : Bool) :
    let i := cursor H B (2*j+u) t
    let pc := 3790+232*u
    (itinerary H B t)[i+(20+store.toNat)]? =
      some (tensorWait (S.prog.env t) (pc+store.toNat) store) ∧
    (itinerary H B t)[i+22]? = some (fenceAt (pc+2) .tcBefore) ∧
    lowerAt H B t u (j+1) = i+23 := by
  obtain ⟨tail,drop⟩ := phase_drop H B t hj hu
  rw [show turns c B.b B.s-1-j=turns c B.b B.s-(j+1) by omega,one,stage,if_neg run] at drop
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [← List.getElem?_drop,drop]
    cases store <;> rfl
  · rw [← List.getElem?_drop,drop]; rfl
  rw [lowerAt,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel]
  let rem := turns c B.b B.s-(j+1)
  have inc := advance H B t rem hu
  rw [show B.roundIndex rem u=2*j+u by unfold roundIndex rem; omega,one,stage,if_neg run] at inc
  rw [inc]
  change cursor H B (2*j+u) t + 25 - 2 = _
  omega

theorem returned (ok : Combine.Checked P (itinerary H B t).length)
    (hj : j<turns c B.b B.s) (hu : u<2)
    (run : (factors H B t (turns c B.b B.s-(j+1)) u).mask u ≠ 0)
    (issue : H.X.ev z=.own t (t,i) 0 (.issue op))
    (tc : op = if store then .tcSt else .tcLd)
    (unit : H.X.ev r=.unit z b) (plain : b.op.obj=false)
    (pt : Combine.Point P i d)
    (early : d<cursor H B (2*j+u) t+20)
    (post : Soft.Feed.CorrPost H t u (j+1) e) : H.X.BaseCause r e := by
  obtain ⟨get,guard,end_⟩ := close_get H B t hj hu run store
  obtain ⟨k,v,num,sent⟩ := post
  obtain ⟨_,atPost⟩ := sent.at_position (Soft.Link.indexed_update _) ok
    (Feed.numbers H B t hu) num
  rw [end_] at atPost
  have small : store.toNat≤1 := by cases store <;> decide
  let j0 := cursor H B (2*j+u) t
  have lt : j0+(20+store.toNat)<j0+23 := by omega
  obtain ⟨le,_,hr,shape,reply⟩ := atPost.prior lt get
  obtain ⟨y,wait⟩ := H.earlier sent.event (.inl le) (n:=2) (j:=0) (by
    rw [ownAt,hr,Option.bind_some,done_wait shape reply]; rfl)
  have before : i<P.along.pos (j0+(20+store.toNat)) :=
    (pt.order (Soft.Link.prior_step atPost lt)).mpr (by unfold j0; omega)
  have complete : H.X.CompletedBy r y := by
    refine ⟨by rw [obj,acc?,unit]; exact plain,.inr ⟨z,op,⟨by rw [issueOf,unit],
      by rw [asyncOp,issue]⟩,?_⟩⟩
    rw [TrackedByArm,wait]
    exact ⟨H.po issue wait (.inl before),tc⟩
  obtain ⟨le',_,hf,rfl,_⟩ := atPost.prior (by change j0+22<j0+23; omega) guard
  obtain ⟨y',guard'⟩ := H.earlier sent.event (.inl le') (n:=0) (j:=0) (by rw [ownAt,hf];rfl)
  have wait_lt : P.along.pos (j0+(20+store.toNat)) < P.along.pos (j0+22) :=
    P.along.strict (by omega)
  have first : H.X.CausalPo y y' := .of (H.po wait guard' (.inl wait_lt))
    (.inl (by rw [tcgen05,tcgen05,wait,guard'])) (allocator_wait wait)
  have last : H.X.CausalPo y' e := .of (H.po guard' sent.event (.inl le'))
    (.inr (.inl (by simp [tcBeforeFence,guard']))) (allocator_fence guard')
  exact complete.reach.path (first.base.trans last.base)

end Lachesis.FA4SplitContext.Corr.Fix.Block
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.returned
