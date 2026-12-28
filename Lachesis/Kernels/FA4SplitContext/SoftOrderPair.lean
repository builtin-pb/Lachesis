import Kernels.FA4SplitContext.SoftOrderProduct
import Kernels.FA4SplitContext.CorrChainAligned

/-! # Two visible W12 accesses to a score cell

Within QK the accumulator pipeline orders every cross-instruction
conflict. PV can only read this cell. A PV read before a QK write
uses the pipeline, and the reverse order uses the two handoffs. -/
namespace Lachesis.FA4SplitContext.Soft.Order.Route
open Front Flow Exec Prepare Tile Feed Matrix
open Corr.Fix.Guard (single_issue)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {x u : Nat} {e r : H.E}

private theorem scores (A : QK H x u e) (B : QK H x u r)
    (writes : H.X.Writes e)
    (diff : H.X.SameUnit e r → (H.X.operand? r).any (· != .acc)) :
    H.X.BaseCause e r ∨ H.X.BaseCause r e := by
  obtain ⟨s,i,P,⟨hs,hx,hw⟩,won,first,single,pa,left,ka,_⟩ := A
  obtain ⟨t,j,Q,⟨ht,hy,hv⟩,win,second,_,pb,right,kb,_⟩ := B
  have same := Corr.Fix.Overlay.elected hs ht (hx.trans hy.symm) hw hv won win
  subst s
  exact Corr.Fix.Guard.aligned first second single pa pb left right ka kb writes diff

private theorem mixed (F : Frame H) (C : Soft.Certified H) (hu : u<2)
    (law : (plan H x u).Rules H.X) (A : QK H x u e) (B : PV H x u r)
    (writes : H.X.Writes e) :
    H.X.BaseCause e r ∨ H.X.BaseCause r e := by
  obtain ⟨s,i,P,⟨hs,hx,hw⟩,won,first,single,pa,left,ka,cross⟩ := A
  obtain ⟨t,j,Q,_,⟨ht,hy,hv⟩,win,second,pv,last⟩ := B
  have same := Corr.Fix.Overlay.elected hs ht (hx.trans hy.symm) hw hv won win
  subst s x
  rcases ka with rfl|⟨rfl,acc⟩
  case inr => exact (acc.pure writes).elim
  rcases lt_trichotomy i j with lt|eq|gt
  · have before := after_score F C hu law ⟨ht,rfl,hv⟩ last first pa lt cross
    have edge : H.X.IssueEdge Q.issue r :=
      ⟨by rw [obj,acc?,pv] <;> rfl,by rw [issueOf,pv]⟩
    exact .inl (before.path edge.base)
  · subst j
    have key := single_issue single first second
    rw [key] at first
    have clash := first.symm.trans second
    simp at clash
  right
  refine Pipe.toBase ⟨Q.issue,P.issue,_,_,⟨by rw [issueOf,pv],by rw [asyncOp,second]⟩,
    ⟨left.2,pa.async⟩,H.po second first (.inl gt),?_,by nofun⟩
  simp [pipes,Exec.operand?,acc?,pv,pa.stored,Op.operand?]

theorem pair (F : Frame H) (C : Soft.Certified H) (hu : u<2)
    (law : (plan H x u).Rules H.X) (A : QK H x u e ∨ PV H x u e)
    (B : QK H x u r ∨ PV H x u r)
    (writes : H.X.Writes e)
    (diff : H.X.SameUnit e r → (H.X.operand? r).any (· != .acc)) :
    H.X.BaseCause e r ∨ H.X.BaseCause r e := by
  rcases A with Q|⟨_,_,_,_,_,_,_,load,_⟩
  · exact B.elim (fun D => scores Q D writes diff) (fun D => mixed F C hu law Q D writes)
  rw [Writes,acc?,load] at writes
  contradiction

end Lachesis.FA4SplitContext.Soft.Order.Route
#print axioms Lachesis.FA4SplitContext.Soft.Order.Route.pair
