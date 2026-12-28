import Proofs.Kit.Matrix.Handoff
import Kernels.FA4SplitContext.CorrChainOrigin
import Kernels.FA4SplitContext.CorrIngress
import Kernels.FA4SplitContext.SoftFeedSchedule

/-! # Locating a product relative to an arbitrary score commit
Either the commit reports the product, or the matrix lane has crossed
a lower wait with ordinal at least that of the earlier commit. -/
namespace Lachesis.FA4SplitContext.Soft.Order.Route
open Front Flow Exec Prepare Tile Feed
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x i j m n k u b l h pc pc' : Nat} {st : State}
  {e z : H.E} {Q : Combine.Path H t (Matrix.working c p f t b) st n}
  {odd : Bool} {w : Feed.Port}

def Saw (H : History c S p f a) (t : S.Thread) (u : Nat) (w : Feed.Port)
    (i : Nat) (z : H.E) (l : Nat) :=
  ∃ q v, Link.Stage H t l 1 (w.fp t.2.1.val u)
    (Link.listen (Link.sequence H t 1 (w.fp t.2.1.val u) l+1) v) q ∧
    l < i ∧ H.X.BasePath q z

theorem Saw.take (lane : MatrixLane t.2.1.val t) (seen : Saw H t u w i z l) :
    ∃ q, Received H t.2.1.val u w (Link.sequence H t 1 (w.fp t.2.1.val u) l) q ∧ H.X.BasePath q z := by
  obtain ⟨q,v,at_,_,sent⟩ := seen
  exact ⟨q,⟨t,l,v,lane,rfl,at_⟩,sent⟩

theorem receive (A : Schedule H t.2.1.val u w)
    (lane : MatrixLane t.2.1.val t) (pt : Combine.Point Q i j)
    {col dims ws} (ev : H.X.ev z=.own t (t,i) 0 (.issue (.mma col dims ws)))
    (lh : l<h) (hj : h<j)
    (wait : (Matrix.working c p f t b)[l]?=some (observe pc (w.fp t.2.1.val u) odd))
    (fence : (Matrix.working c p f t b)[h]?=some (fenceAt pc' .tcAfter)) :
    Saw H t u w i z (Q.along.pos l) := by
  obtain ⟨le,r,hr,sh,_⟩ := pt.prior (lh.trans hj) wait
  have mark : Link.mark 1 (w.fp t.2.1.val u) r = true := by
    obtain ⟨_,_,rfl⟩ := sh
    simp [Link.mark,Link.indexed]
  obtain ⟨v,one⟩ := (A lane ev le.le hr (Link.marked_nonempty mark)).choose_spec.1.wait mark
  obtain ⟨q,stage⟩ := Link.earlier_stage ev (.inl le) hr one
  refine ⟨q,v,stage,le,?_⟩
  obtain ⟨lt,_,hf,rfl,_⟩ := pt.prior hj fence
  obtain ⟨d,fe⟩ := H.earlier ev (.inl lt) (n:=0) (j:=0) (by rw [ownAt,hf]; rfl)
  exact path_after fe (H.po stage.event fe (.inl (Q.along.strict lh)))
    (H.po fe ev (.inl lt)) (by rw [tcgen05,ev];rfl) (allocator_read stage.event)

def Cross (H : History c S p f a) (t : S.Thread) (u : Nat) (w : Feed.Port) (i : Nat) (z : H.E) :=
  ∀ ⦃m e⦄, Commit H t.2.1.val u m e →
    (∃ q, H.X.issueOf e=some q ∧ H.X.po z q) ∨
      ∃ l, m≤Link.sequence H t 1 (w.fp t.2.1.val u) l ∧ Saw H t u w i z l

set_option maxHeartbeats 700000 in
theorem cross (A : Schedule H t.2.1.val u w)
    (lane : MatrixLane t.2.1.val t) (won : lead f t=(S.prog.env t).lane)
    (ok : Combine.Checked Q (Matrix.working c p f t b).length)
    (pt : Combine.Point Q i j)
    {col dims ws} (ev : H.X.ev z=.own t (t,i) 0 (.issue (.mma col dims ws)))
    (between : ∀ d (y : Entry Location) (v : Val),
      (Matrix.working c p f t b)[d]?=some y →
      y.shape (meetings ((Matrix.working c p f t b).take d))
        ⟨[[.issue .commit]],[[.signal (shared t.2.1.val (96+8*u) 8) (.mb 1 0) v]]⟩ →
      d<j → ∃ l h pc odd pc', d<l ∧ l<h ∧ h<j ∧
        (Matrix.working c p f t b)[l]?=some (observe pc (w.fp t.2.1.val u) odd) ∧
        (Matrix.working c p f t b)[h]?=some (fenceAt pc' .tcAfter)) :
    Cross H t u w i z := by
  rintro m e ⟨s,k,v,r,⟨hs,hx,hw⟩,winner,num,post⟩
  have same := Corr.Fix.Overlay.elected hs lane.1 hx hw lane.2.2 winner won
  subst s
  by_cases after : i < k
  · exact .inl ⟨r,by rw [issueOf,post.event],H.po ev post.issuer (.inl after)⟩
  have earlier : k < i := by
    refine lt_of_le_of_ne (Nat.le_of_not_lt after) ?_
    rintro rfl
    obtain ⟨_,d,eq,raw⟩ := H.own ev
    cases eq
    cases d <;> simp [ownAt,post.source] at raw
  right
  obtain ⟨d,y,prev,get,shape⟩ := Combine.at_point Q (ok.seen post.issuer) post.source (by simp)
  obtain ⟨l,h,pc,odd,pc',dl,lh,hj,wait,fence⟩ :=
    between d y v get shape ((prev.order pt).mp earlier)
  have prev_wait : k<Q.along.pos l :=
    (prev.order (show Combine.Point Q (Q.along.pos l) l from
      .inl ⟨by unfold Combine.Point at pt; omega,rfl⟩)).mpr dl
  have bound := (A lane post.issuer le_rfl post.source (by simp)).choose_spec.1.commit
    (by simp [commits,Feed.Port.fp,Feed.Port.base,Access.signal])
  change Feed.number H t (shared t.2.1.val (96+8*u) 8) k ≤
    Link.sequence H t 1 (w.fp t.2.1.val u) k at bound
  rw [num] at bound
  exact ⟨_,bound.trans (Link.monotone _ _ _ _ prev_wait.le),receive A lane pt ev lh hj wait fence⟩

end Lachesis.FA4SplitContext.Soft.Order.Route

namespace Lachesis.FA4SplitContext.Corr.Fix.Guard
open Front Flow Exec Prepare Tile Soft Soft.Feed
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {i j m n k u b : Nat} {st : State}
  {e z : H.E} {Q : Combine.Path H t (Matrix.working c p f t b) st n}

set_option maxHeartbeats 700000 in
theorem early (A : Schedule H t.2.1.val u .lower)
    (lane : MatrixLane t.2.1.val t) (won : Soft.lead f t=(S.prog.env t).lane)
    (ok : Combine.Checked Q (Matrix.working c p f t b).length)
    (pt : Combine.Point Q i j)
    {col dims ws} (ev : H.X.ev z=.own t (t,i) 0 (.issue (.mma col dims ws)))
    (watch : Watched t.2.1.val u j (Matrix.working c p f t b))
    (posted : Commit H t.2.1.val u m e) :
    (∃ q, H.X.issueOf e=some q ∧ H.X.po z q) ∨
    ∃ k q, m≤k ∧ Received H t.2.1.val u .lower k q ∧ H.X.BasePath q z := by
  have order := Soft.Order.Route.cross A lane won ok pt ev (by
    intro l y v get shape lt
    obtain ⟨a,h,pc,odd,pc',ah,hj,wait,fence,pack⟩ := watch
    refine ⟨a,h,pc,odd,pc',?_,ah,hj,wait,fence⟩
    by_contra! bad
    exact (pack bad lt get).no_commit shape (by simp) (by simp))
  rcases order posted with before|⟨k,le,seen⟩
  · exact .inl before
  obtain ⟨q,got,path⟩ := seen.take lane
  exact .inr ⟨_,q,le,got,path⟩

end Lachesis.FA4SplitContext.Corr.Fix.Guard
#print axioms Lachesis.FA4SplitContext.Soft.Order.Route.cross
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Guard.early
