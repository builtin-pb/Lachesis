import Kernels.FA4SplitContext.SoftOrderCut
import Kernels.FA4SplitContext.SoftOrderSignals
import Kernels.FA4SplitContext.CorrChainOrder

/-! # From a score write to a later PV read

There is no hardware pipeline edge in this direction. The lower wait
before PV follows every earlier QK instruction. Its generation needs
a softmax release, which needs that generation's score commit. If the
QK came after the commit, it would already follow a lower wait of this
generation or later, which is impossible before this wait. -/
namespace Lachesis.FA4SplitContext.Soft.Order.Route
open Front Flow Exec Prepare Tile Feed Matrix
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x i j m n k u b l h pc pc' : Nat} {st : State}
  {e z q : H.E} {Q : Combine.Path H t (Matrix.working c p f t b) st n}
  {P : ProductEvents H}

def LastWait (H : History c S p f a) (t : S.Thread) (u i : Nat) (z : H.E) :=
  ∃ l, Saw H t u .lower i z l ∧
    ∀ ⦃k w d⦄, k < i → H.X.ev w=.own t (t,k) 0 (.issue (.mma (64*u) (128,64) false)) →
      H.X.IssueEdge w d → k<l

theorem last_wait (A : Schedule H t.2.1.val u .lower)
    (lane : MatrixLane t.2.1.val t) (pt : Combine.Point Q i j)
    {col dims ws} (ev : H.X.ev z=.own t (t,i) 0 (.issue (.mma col dims ws)))
    (watch : Corr.Fix.Guard.Watched t.2.1.val u j (Matrix.working c p f t b)) :
    LastWait H t u i z := by
  obtain ⟨l,h,pc,odd,pc',lh,hj,wait,fence,pack⟩ := watch
  refine ⟨_,receive A lane pt ev lh hj wait fence,?_⟩
  intro k w d lt issue unit
  obtain ⟨_,event⟩ := unitOf_some unit.2
  obtain ⟨_,_,_,_,hr,busy,issued⟩ := H.issuer event
  cases issued.symm.trans issue
  obtain ⟨s,y,here,get,shape⟩ := Combine.at_point Q (lt.le.trans pt.upper) hr
    (by rintro rfl; exact busy rfl)
  have seen : Combine.Point Q (Q.along.pos l) l :=
    .inl ⟨by unfold Combine.Point at pt; omega,rfl⟩
  apply (here.order seen).mpr
  by_contra! later
  rcases pack later ((here.order pt).mp lt) get with no|⟨_,_,_,_,_,rfl⟩
  · exact busy (no shape)
  obtain ⟨_,_,_,_,rfl⟩ := shape
  obtain ⟨_,d,eq,raw⟩ := H.own issue
  cases eq
  cases d <;> simp [ownAt,hr,Mma.issue,Matrix.op] at raw

theorem after_score (F : Frame H) (C : Soft.Certified H) (hu : u<2)
    (law : (plan H t.2.1.val u).Rules H.X)
    (lane : MatrixLane t.2.1.val t) (last : LastWait H t u i z)
    (prior : H.X.ev P.issue=.own t (t,k) 0 (.issue (.mma (64*u) (128,64) false)))
    (prod : ProductAt H t.2.1.val (64*u) 64 P) (lt : k < i)
    (cross : Cross H t u .lower k P.issue) :
    H.X.BaseCause P.write z := by
  obtain ⟨l,seen,first⟩ := last
  obtain ⟨q,got,send⟩ := seen.take lane
  obtain ⟨s,post,path⟩ := returned F C hu law got
  rcases cross post with ⟨r,who,before⟩|⟨d,bound,_,_,stage,lt',_⟩
  · exact (prod.reported prod.issue_write post who before).reach.path (path.trans send)
  exact (bound.not_gt (stage.earlier rfl (lt'.trans (first lt prior prod.issue_write)))).elim

end Lachesis.FA4SplitContext.Soft.Order.Route
#print axioms Lachesis.FA4SplitContext.Soft.Order.Route.after_score
