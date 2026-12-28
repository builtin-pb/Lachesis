import Kernels.FA4SplitContext.CorrFeedPaths
import Kernels.FA4SplitContext.CorrEgress
import Kernels.FA4SplitContext.CorrUnitTrace

/-! # The rescale lies between two matrix products
A visible transfer already implies the next score commit. Any receipt
of the corrected accumulator requires the issuing lane's own credit,
even when the execution stops before other warps finish their scripts. -/
namespace Lachesis.FA4SplitContext
open Front Flow Prepare Tile Exec Ring2
open Corr.Fix (Block turns)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread} {g : Fin 4}
  {e r q z : H.E} {x j u k i w d n : Nat}

namespace Soft.Feed

theorem contributor (A : (plan H x u).Rules H.X)
    (lane : Link.Lane x 2 t) (wait : Received H x u .lower k q) (le : j≤k) :
    ∃ e, CorrPost H t u j e := by
  have seen : Take H x u (k+1) q .lower := .matrix (by intro h; cases h) rfl wait
  have heard := ((A.good H.ok q).wait (w:=.lower) (m:=k+1) seen).reached
  obtain ⟨a,give,_,_⟩ := heard j (Nat.lt_succ_of_le le) (128+t.2.2.val%128)
    (by rw [Port.slots];change _<256;omega)
  change Offer _ _ _ _ _ _ _ at give
  cases give with
  | low _ seat _ => omega
  | @corrected s h seat post =>
    have same : t=s :=
      Combine.same_thread (lane.launch.trans h.launch.symm) (lane.cta.trans h.cta.symm)
        (by have := lane.group; have := h.group; omega)
    subst s
    exact ⟨a,post⟩

theorem prior_commit (F : Frame H) (C : Certified H) (hu : u<2)
    (A : (Link.plan H x u).Rules H.X) (law : (plan H x u).Rules H.X)
    (owner : c.owner B.b (256*B.m) B.h B.s=x)
    (hj : j<size B) (slot : Link.accepted H x u g (j+1) q) :
    ∃ e, Commit H x u j e ∧ H.X.BasePath e q := by
  obtain ⟨s,seen,_⟩ := score_gate C hu A owner hj slot
  have heard := ((law.good H.ok s).wait (w:=.score) (m:=j+1) seen).reached
  obtain ⟨e,give,_,_⟩ := heard j (Nat.lt_succ_self _) 0
    (by rw [Port.slots]; exact Nat.zero_lt_succ 0)
  change Offer _ _ _ _ _ _ _ at give
  cases give with
  | commit _ post => exact ⟨e,post,incoming F C hu A law owner hj slot post le_rfl⟩

end Soft.Feed

namespace Corr.Fix.Block
open Soft.Feed (Received CorrPost Commit)
variable {st : State} {op : AsyncOp} {b : Access Dispatch.Location H.E .unit}
  {P : Combine.Path H t (itinerary H B t) st n}

theorem between (F : Frame H) (C : Soft.Certified H) (R : Certified H)
    (ok : Combine.Checked P (itinerary H B t).length)
    (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val)
    (ht : t.1.val=1) (hw : t.2.2.val/128=2)
    (hj : j<turns c B.b B.s) (hu : u<2)
    (law : (Soft.Feed.plan H t.2.1.val u).Rules H.X)
    (run : (factors H B t (turns c B.b B.s-(j+1)) u).mask u ≠ 0)
    (issue : H.X.ev z=.own t (t,i) 0 (.issue op))
    (tc : op = .tcLd ∨ op = .tcSt)
    (unit : H.X.ev r=.unit z b) (plain : b.op.obj=false)
    (pt : Combine.Point P i w)
    (lo : cursor H B (2*j+u) t+3<w) (hi : w<cursor H B (2*j+u) t+20) :
    (∃ e, Commit H t.2.1.val u (j+1) e ∧ H.X.BasePath e r) ∧
    ∀ ⦃k q⦄, j<k → Received H t.2.1.val u .lower k q → H.X.BaseCause r q := by
  have gate := Soft.Link.exchange_rules F C R t.2.1.val hu
  obtain ⟨a,ob,tail⟩ := entered ht hw hj hu run issue
    (by rcases tc with rfl|rfl <;> rfl) unit plain pt lo
  obtain ⟨e,post,start⟩ := Soft.Feed.prior_commit F C hu gate law owner
    (j:=j+1) (by change j<Soft.size B-1 at hj; omega) ob
  refine ⟨⟨e,post,start.trans tail⟩,?_⟩
  intro k q lt wait
  have who : Soft.Link.Lane t.2.1.val 2 t := ⟨ht,rfl,hw⟩
  obtain ⟨a,send⟩ := Soft.Feed.contributor law who wait (j:=j+1) lt
  have path := Soft.Feed.outgoing F hu law who send wait lt
  rcases tc with rfl|rfl
  · exact (returned (store:=false) ok hj hu run issue rfl unit plain pt hi send).path path
  exact (returned (store:=true) ok hj hu run issue rfl unit plain pt hi send).path path

end Corr.Fix.Block
end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.between
