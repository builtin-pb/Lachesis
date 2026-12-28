import Kernels.FA4SplitContext.MatrixRingProduct
import Kernels.FA4SplitContext.MatrixProduct

/-! # The exact tensor and shared operands at a visible matrix issue -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Reader
open Front Flow Exec Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)
open Leader (base)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t l : S.Thread} {B : Block c} {i : Nat}
  {z w : H.E}

private theorem issued {tag code}
    (ev : H.X.ev z=.own t (t,i) 0 (.issue tag))
    (head : ((H.runs t)[i]?).bind (·.own[0]?)=some [.issue code]) :
    H.X.ev z=.own t (t,i) 0 (.issue code) := by
  obtain ⟨_,j,eq,at_⟩ := H.own ev
  cases eq
  obtain ⟨r,hr,hs⟩ := Option.bind_eq_some_iff.mp head
  cases j <;> simp [ownAt,hr,hs] at at_
  rwa [at_]

theorem product (R : Reader H B t) (U : H.Units)
    (ht : l.1.val=1) (hx : l.2.1.val=t.2.1.val)
    (hw : l.2.2.val/32=12) {a b ws op}
    (ev : H.X.ev z=.own l (l,i) 0 (.issue (.mma a b ws)))
    (unit : H.X.ev w=.unit z op) :
    l=t ∧ ∃ u<2, ∃ j<Soft.size B, ∃ P : ProductEvents H, P.issue=z ∧
      ((∃ d<12, Combine.Point R.path i (base c p t B.b+Index.q u j d) ∧
        Product H t i false (decide (d≠0)) (64*u) 64
          (qBytes t.2.1.val u d) (kBytes t.2.1.val ((2*j)%4) d) P) ∨
       (∃ d<4, Combine.Point R.path i (base c p t B.b+Index.v (Soft.size B-1) u j d) ∧
        Product H t i true (decide (j+d≠0)) (128+128*u) 128
          (cells t.2.1.val (32+64*u+8*d) 8) (vBytes t.2.1.val ((2*j+1)%4) d) P)) := by
  obtain ⟨same,n,pt,u,hu,j,hj,which⟩ := R.locate ht hx hw ev unit
  subst l
  obtain ⟨_,_,_,_,hr,_,issuer⟩ := H.issuer unit
  cases issuer.symm.trans ev
  refine ⟨rfl,u,hu,j,by have := R.length;omega,?_⟩
  rcases which with ⟨d,hd,rfl⟩|⟨d,hd,rfl⟩
  · obtain ⟨_,get⟩ := Index.q_at (S.prog.env t) t.2.1.val hu hj hd
    have shape := pt.shape (R.get get) hr
    unfold score at shape
    have tag := issued ev (code:=.mma (64*u) (128,64) false)
      (by obtain ⟨_,_,_,_,rfl⟩ := shape;rw [hr] <;> rfl)
    obtain ⟨P,hp,prod⟩ := Matrix.emitted U tag R.lane hr shape
    exact ⟨P,hp,.inl ⟨d,hd,pt,prod⟩⟩
  obtain ⟨_,get⟩ := Index.v_at (S.prog.env t) t.2.1.val hu hj hd
  have shape := pt.shape (R.get get) hr
  unfold sum at shape
  have tag := issued ev (code:=.mma (128+128*u) (128,128) false)
    (by obtain ⟨_,_,_,_,rfl⟩ := shape;rw [hr] <;> rfl)
  obtain ⟨P,hp,prod⟩ := Matrix.emitted U tag R.lane hr shape
  exact ⟨P,hp,.inr ⟨d,hd,pt,prod⟩⟩

end Lachesis.FA4SplitContext.Tile.Matrix.Reader
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Reader.product
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Reader.score_before
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Reader.Gave.completed
