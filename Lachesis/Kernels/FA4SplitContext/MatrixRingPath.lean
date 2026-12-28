import Kernels.FA4SplitContext.MatrixRingOrder
import Proofs.Kit.Matrix.Handoff

/-! # Passing a full acquisition to the actual matrix instruction

Each half uses its own after-fence. The earlier wait and fence both
exist once an operand's issue is visible, even if no later issue is. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Reader
open Front Flow Exec Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)
open Index (takeKV giveKV)
open Leader (base)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {x u j k i d l m n pc : Nat}
  {R : Reader H B t} {e z w : H.E}

private theorem passed {a b ws}
    (pt : Combine.Point R.path i (base c p t B.b+j))
    (ev : H.X.ev z=.own t (t,i) 0 (.issue (.mma a b ws)))
    (hk : k<2*Soft.size B)
    (fence : (working c p f t B.b)[base c p t B.b+l]?=some (fenceAt pc .tcAfter))
    (lt : takeKV (Soft.size B-1) k < l) (use : l<j) :
    ∃ e, R.Took k e ∧ H.X.BasePath e z := by
  obtain ⟨e,observed⟩ := prior_take pt ev hk (lt.trans use)
  obtain ⟨before,_,hr,rfl,_⟩ := pt.prior (Nat.add_lt_add_left use _) fence
  obtain ⟨q,fe⟩ := H.earlier ev (.inl before) (n:=0) (j:=0) (z:=.fence .tcAfter)
    (by rw [ownAt,hr] <;> rfl)
  refine ⟨e,observed,?_⟩
  obtain ⟨_,_,st⟩ := observed
  exact path_after fe (H.po st.event fe (.inl (R.strict lt))) (H.po fe ev (.inl before))
    (by rw [tcgen05,ev] <;> rfl) (Exec.not_allocator (by rw [tcgen05,st.event] <;> rfl))

theorem score_before (R : Reader H B t) (hu : u<2) (hj : j<Soft.size B) {a b ws}
    (pt : Combine.Point R.path i (base c p t B.b+Index.q u j d))
    (ev : H.X.ev z=.own t (t,i) 0 (.issue (.mma a b ws))) :
    ∃ e, R.Took (2*j) e ∧ H.X.BasePath e z := by
  obtain ⟨_,ft⟩ := Index.score_fence (S.prog.env t) t.2.1.val hu
    (n:=Soft.size B-1) (by omega : j≤Soft.size B-1)
  exact passed pt ev (by omega) (R.get ft) (Index.take_score _ hu) (by unfold Index.q;split <;> omega)

theorem value_before (R : Reader H B t) (hu : u<2) (hj : j<Soft.size B) {a b ws}
    (pt : Combine.Point R.path i (base c p t B.b+Index.v (Soft.size B-1) u j d))
    (ev : H.X.ev z=.own t (t,i) 0 (.issue (.mma a b ws))) :
    ∃ e, R.Took (2*j+1) e ∧ H.X.BasePath e z := by
  obtain ⟨_,ft⟩ := Index.after_at (S.prog.env t) t.2.1.val hu
    (n:=Soft.size B-1) (by omega : j≤Soft.size B-1) false
  exact passed pt ev (by omega) (R.get ft) (Index.take_value hu) (Index.after_v (by nofun))

end Lachesis.FA4SplitContext.Tile.Matrix.Reader
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Reader.value_before
