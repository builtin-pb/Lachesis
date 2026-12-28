import Kernels.FA4SplitContext.CorrChainFirst
import Kernels.FA4SplitContext.CorrChainHigh

/-! # A visible upper wait already has a preceding accumulator write
The wait may be unfinished. We use the earlier issued multiplication,
not the result of the wait. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Guard
open Front Flow Exec Prepare Tile Matrix
open Dispatch (Location Record)
open Soft.Feed (MatrixLane)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}
  {i j k l n u pc b : Nat} {z : H.E} {st : State} {y : Entry Location}
  {Q : Combine.Path H t (Matrix.working c p f t b) st n}

theorem Free.at_index (blank : Free t.2.1.val u ((Matrix.working c p f t b).take k))
    (lt : l<k) (get : (Matrix.working c p f t b)[l]?=some y) : Blank t.2.1.val u y := by
  apply blank
  exact List.mem_of_getElem? (i:=l) (by rwa [List.getElem?_take_of_lt lt])

theorem seed (U : H.Units) (lane : MatrixLane t.2.1.val t)
    {op} (ev : H.X.ev z=.own t (t,i) 0 (.issue op))
    (pt : Combine.Point Q i j)
    (get : (Matrix.working c p f t b)[k]?=some (Matrix.sum pc t.2.1.val u 1 0 false))
    (lt : k<j) :
    ∃ P : ProductEvents H, ProductAt H t.2.1.val (128+128*u) 128 P ∧ H.X.po P.issue z := by
  obtain ⟨le,r,hr,shape,_⟩ := pt.prior lt get
  obtain ⟨q,issue⟩ := H.earlier ev (.inl le) (n:=0) (j:=0)
    (z:=.issue (.mma (128+128*u) (128,128) false)) (by
      obtain ⟨_,_,_,_,rfl⟩ := shape
      rw [ownAt,hr]
      rfl)
  unfold Matrix.sum at shape
  obtain ⟨P,hp,prod⟩ := emitted U issue lane hr shape
  exact ⟨_,prod.atCell,H.po prod.issue ev (.inl le)⟩

theorem before_commit (U : H.Units) (hu : u<2)
    (lane : MatrixLane t.2.1.val t) (won : Soft.lead f t=(S.prog.env t).lane)
    (ok : Combine.Checked Q (Matrix.working c p f t b).length)
    (ev : H.X.ev z=.own t (t,i) 0 (.issue .commit))
    {s : Record} (record : (H.runs t)[i]?=some s) (active : s ≠ ⟨[],[]⟩)
    (mark : 0 < Soft.Link.sequence H t 1 (shared t.2.1.val (128+8*u) 8) i) :
    ∃ P : ProductEvents H, ProductAt H t.2.1.val (128+128*u) 128 P ∧ H.X.po P.issue z := by
  obtain ⟨m,mi,_,r,hr,marked⟩ := Soft.Feed.counted mark
  obtain ⟨l,y,stage,get,shape⟩ := Combine.at_point Q (mi.le.trans (ok.seen ev)) hr
    (Soft.Link.marked_nonempty marked)
  obtain ⟨k,pc,hit,free⟩ := First.working (c:=c) (p:=p) (b:=b) hu won
  have less : k<l := by
    rcases lt_trichotomy k l with lt|eq|gt
    · exact lt
    · subst l
      cases Option.some.inj (get.symm.trans hit)
      obtain ⟨_,_,_,_,rfl⟩ := shape
      cases marked
    exact Bool.noConfusion (marked.symm.trans ((free.at_index gt get shape).1))
  obtain ⟨_,_,pt,_,_⟩ := Combine.at_point Q (ok.seen ev) record active
  exact seed U lane ev pt hit (less.trans ((stage.order pt).mp mi))

end Lachesis.FA4SplitContext.Corr.Fix.Guard
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Guard.before_commit
