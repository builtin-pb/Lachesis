import Kernels.FA4SplitContext.SoftOrderFirst
import Kernels.FA4SplitContext.SoftOrderReturn
import Kernels.FA4SplitContext.CorrChainOrigin

/-! # An actual first writer in the matrix prefix

Recover the unit from the earlier issue and its event graph. A
commit reports it. A later score accumulation is pipelined with it. -/
namespace Lachesis.FA4SplitContext.Soft.Order.Route
open Front Flow Prepare Tile Exec Matrix Feed
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {x u i j k b v n m pc off : Nat} {st : State}
  {Q : Combine.Path H t (Matrix.working c p f t b) st n}
  {y : Entry Location} {r : Record} {P : ProductEvents H} {e z : H.E}

private theorem first_issue (U : H.Units) (lane : MatrixLane t.2.1.val t)
    (won : lead f t=(S.prog.env t).lane) (hu : u<2) (pt : Combine.Point Q i j)
    {op} (event : H.X.ev z=.own t (t,i) 0 op)
    (site : (Matrix.working c p f t b)[j]?=some y) (want : Needs t.2.1.val u y) :
    ∃ P, ProductAt H t.2.1.val (64*u) 64 P ∧ H.X.po P.issue z := by
  obtain ⟨l,lt,pc,get⟩ := before_first won hu site want
  obtain ⟨earlier,_,hr,shape,_⟩ := pt.prior lt get
  have signal : ownAt H.runs t (Q.along.pos l) 0 0 =
      some (.issue (.mma (64*u) (128,64) false)) := by
    obtain ⟨_,_,_,_,rfl⟩ := shape
    rw [ownAt,hr] <;> rfl
  obtain ⟨w,issued⟩ := H.earlier event (.inl earlier) signal
  unfold Matrix.score at shape
  obtain ⟨P,hp,prod⟩ := Matrix.emitted U issued lane hr shape
  exact ⟨P,prod.atCell,by rw [hp]; exact H.po issued event (.inl earlier)⟩

theorem before_commit (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (U : H.Units) (hu : u<2) (post : Commit H x u j e) :
    ∃ P, ProductAt H x (64*u) 64 P ∧ H.X.CompletedBy P.write e := by
  obtain ⟨t,i,v,z,⟨ht,hx,hw⟩,won,index,A⟩ := post
  subst x
  obtain ⟨xs,st,n,Q,exact_,mode⟩ :=
    Matrix.visible F D G R ht hw (Matrix.handles F t.2.1.val)
  obtain ⟨idx,y,pt,get,shape⟩ :=
    Combine.at_point Q (exact_.checked.seen A.issuer) A.source (by simp)
  have want : Needs t.2.1.val u y := .inl ⟨_,v,shape⟩
  rcases mode with ⟨_,rfl⟩|⟨b,_,_,_,rfl⟩
  · exact (show False by
      have silent := Corr.Fix.Guard.rest _ (List.mem_of_getElem? get) shape
      contradiction).elim
  have lane : MatrixLane t.2.1.val t := ⟨ht,rfl,hw⟩
  obtain ⟨P,prod,po⟩ := first_issue U lane won hu pt A.issuer get want
  exact ⟨P,prod,prod.reported (u:=u) (j:=j) prod.issue_write ⟨t,i,v,z,lane,won,index,A⟩
    (by rw [issueOf,A.event]) po⟩

private theorem carried_in {k d : Nat}
    (acc : Accumulated H t.2.1.val (64*u) 64 P)
    {W : ProductEvents H} (issue : W.issue=P.issue)
    (prod : Product H t i false (decide (d ≠ 0)) (64*u) 64
      (qBytes t.2.1.val u d) (kBytes t.2.1.val k d) W) :
    d≠0 := by
  unfold Accumulated at acc
  rw [←issue] at acc
  rcases prod.cover P.acc _ acc with left|right|⟨yes,_⟩|last
  · have eq := congrArg H.X.operand? left
    rw [Exec.operand?,acc?,acc,Exec.operand?,acc?,prod.left] at eq
    cases eq
  · have eq := congrArg H.X.operand? right
    rw [Exec.operand?,acc?,acc,Exec.operand?,acc?,prod.right] at eq
    cases eq
  · exact of_decide_eq_true yes
  have eq := congrArg H.X.operand? last
  rw [Exec.operand?,acc?,acc,Exec.operand?,acc?,prod.atCell.stored] at eq
  cases eq

theorem before_acc (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (U : H.Units) (lane : MatrixLane x t) (hu : u<2)
    (ev : H.X.ev P.issue=.own t (t,i) 0 (.issue (.mma (64*u) (128,64) false)))
    (acc : Accumulated H x (64*u) 64 P) :
    ∃ W, ProductAt H x (64*u) 64 W ∧ H.X.po W.issue P.issue := by
  obtain ⟨ht,rfl,hw⟩ := lane
  obtain ⟨_,_,_,_,raw,_,received⟩ := H.issuer acc
  cases received.symm.trans ev
  obtain ⟨won,_,_,_,Q,_,j,pt,W,hp,
    ⟨_,v,_,d,_,site,prod⟩|⟨_,_,_,_,_,_,_,_,prod,_⟩⟩ :=
    Corr.Fix.Guard.origin F D G R U ht hw ev acc
  · have same := prod.issue
    rw [hp,ev] at same
    simp at same
    have equal : v=u := by omega
    subst v
    have nonzero := carried_in acc hp prod
    refine first_issue U ⟨ht,rfl,hw⟩ won hu pt ev site (.inr ⟨_,_,pt.shape site raw,?_⟩)
    obtain ⟨_,_,_,_,rfl⟩ := pt.shape site raw
    cases d with
    | zero => contradiction
    | succ d => exact ⟨rfl,rfl⟩
  have same := prod.issue
  rw [hp,ev] at same
  simp at same

end Lachesis.FA4SplitContext.Soft.Order.Route
#print axioms Lachesis.FA4SplitContext.Soft.Order.Route.before_acc
