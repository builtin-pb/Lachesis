import Kernels.FA4SplitContext.CorrChainSeed

/-! # Any accumulating product follows the initializing product
The first issue has no accumulator operand. This is checked against all
its unit events, including a cut immediately after issue. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Guard
open Front Flow Exec Prepare Tile Matrix
open Dispatch (Location Record)
open Soft.Feed (MatrixLane)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}
  {i j k l n u pc b row col : Nat} {z e : H.E} {st : State} {y : Entry Location}
  {Q : Combine.Path H t (Matrix.working c p f t b) st n} {P : ProductEvents H}
  {o : Access Location H.E .unit}

private theorem prior_issue (U : H.Units) (lane : MatrixLane t.2.1.val t)
    (won : Soft.lead f t=(S.prog.env t).lane) (hu : u<2)
    (pt : Combine.Point Q i j) (get : (Matrix.working c p f t b)[j]?=some y)
    (ev : H.X.ev P.issue=.own t (t,i) 0 (.issue (.mma (128+128*u) (128,128) false)))
    (acc : Accumulated H t.2.1.val (128+128*u) 128 P) :
    ∃ A : ProductEvents H, ProductAt H t.2.1.val (128+128*u) 128 A ∧ H.X.po A.issue P.issue := by
  obtain ⟨k,pc,at_,free⟩ := First.working (c:=c) (p:=p) (b:=b) hu won
  unfold Accumulated at acc
  obtain ⟨_,_,r,_,hr,busy,issue⟩ := H.issuer acc
  cases issue.symm.trans ev
  apply seed U lane ev pt at_
  rcases lt_trichotomy k j with lt|eq|gt
  · exact lt
  · subst j
    have sh := pt.shape at_ hr
    unfold Matrix.sum at sh
    obtain ⟨A,eq,prod⟩ := emitted U ev lane hr sh
    rw [← eq] at acc
    rcases prod.cover _ _ acc with h|h|⟨bad,_⟩|h
    · rw [h] at acc
      cases congrArg Access.op (Event.unit.inj (prod.left.symm.trans acc)).2
    · rw [h] at acc
      cases congrArg Access.op (Event.unit.inj (prod.right.symm.trans acc)).2
    · contradiction
    rw [h] at acc
    cases congrArg Access.op (Event.unit.inj (prod.atCell.stored.symm.trans acc)).2
  refine ((free.at_index gt get (pt.shape get hr)).2 busy ?_).elim
  obtain ⟨_,_,eq,raw⟩ := H.own ev
  cases eq
  rw [ownAt,hr,Option.bind_some] at raw
  obtain ⟨_,a,hit⟩ := Option.bind_eq_some_iff.mp raw
  exact List.mem_flatten.mpr ⟨_,List.mem_of_getElem? a,List.mem_of_getElem? hit⟩

theorem running
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (U : H.Units) (ht : t.1.val=1) (warp : t.2.2.val/32=12)
    {c0 dims ws} (ev : H.X.ev z=.own t (t,i) 0 (.issue (.mma c0 dims ws)))
    (unit : H.X.ev e=.unit z o) (hcol : 128≤col)
    (hit : H.X.In e (some 1,.cell t.2.1.val row col)) (read : H.X.Reads e) :
    ∃ u, 128+128*u≤col ∧ col < 128+128*u+128 ∧ ¬ H.X.Writes e ∧
      ∃ A : ProductEvents H, ProductAt H t.2.1.val (128+128*u) 128 A ∧ H.X.BaseCause A.write e := by
  obtain ⟨won,_,_,_,Q,_,j,pt,P,hp,
    ⟨_,u,_,_,hu,_,prod⟩|⟨_,u,k,d,ac,hu,hd,get,prod,_⟩⟩ := origin F D G R U ht warp ev unit
  · rw [← hp] at unit
    obtain ⟨⟨_,hi⟩,_⟩ := result prod bytes_only bytes_only unit hit
    omega
  rw [← hp] at unit
  have left : (some 1,Loc.cell t.2.1.val row col) ∉ cells t.2.1.val (32+64*u+8*d) 8 := by
    intro mem
    have hi := (Tensor.Seat.seat_mem mem).2.2.2
    omega
  obtain ⟨⟨lo,hi⟩,_,rfl|⟨rfl,acc⟩⟩ := result prod left bytes_only unit hit
  · rw [Exec.Reads,acc?,prod.atCell.stored] at read; contradiction
  obtain ⟨A,pa,po⟩ := prior_issue U ⟨ht,rfl,warp⟩ won hu pt get prod.issue acc
  exact ⟨u,lo,hi,acc.pure,A,pa,(pa.write_read prod.atCell acc po).reach⟩

end Lachesis.FA4SplitContext.Corr.Fix.Guard
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Guard.running
