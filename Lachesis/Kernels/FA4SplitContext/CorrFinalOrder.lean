import Kernels.FA4SplitContext.CorrTerminalSums

/-! # The final load follows all products updating its accumulator -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Exec Overlay
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread} {st : State}
  {i g u n : Nat} {z r : H.E} {b : Access Dispatch.Location H.E .unit}
  {P : Combine.Path H t (itinerary H B t) st n}

/-- No matrix participation or completion assumption for the correction
lane. Both the issue and its contents can come from a visible prefix. -/
def FinishedProducts (H : History c S p f a) (x u : Nat) (r : H.E) : Prop :=
  ∀ ⦃s : S.Thread⦄ ⦃i e z b⦄, s.1.val=1 → s.2.1.val=x → s.2.2.val/32=12 →
    H.X.ev z = .own s (s,i) 0 (.issue (.mma (128+128*u) (128,128) false)) →
    H.X.ev e = .unit z b → b.op.obj=false → H.X.BaseCause e r

theorem final_order (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val) (hu : u<2)
    (issue : H.X.ev z=.own t (t,i) 0 (.issue .tcLd))
    (unit : H.X.ev r=.unit z b) (plain : b.op.obj=false)
    (pt : Combine.Point P i (finalAt H B t u g)) :
    FinishedProducts H t.2.1.val u r := by
  obtain ⟨w,post,after⟩ := final_gate F D G R owner hu issue unit plain pt
  intro s k e v a hs hx hw ev h na
  refine after (a:=v) (op:=.mma (128+128*u) (128,128))
    ⟨by rw [issueOf,h],by rw [asyncOp,ev]⟩ (by rw [obj,acc?,h]; exact na) rfl ?_
  obtain ⟨_,_,q,_,hr,busy,issued⟩ := H.issuer h
  cases issued.symm.trans ev
  have use : Ev.issue (.mma (128+128*u) (128,128) false) ∈ q.own.flatten := by
    obtain ⟨_,_,eq,at_⟩ := H.own ev
    cases eq
    rw [ownAt,hr,Option.bind_some] at at_
    obtain ⟨_,hs,hj⟩ := Option.bind_eq_some_iff.mp at_
    exact List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  have live := (H.contract.decode_owner B.hb B.hm B.hh B.hs).2.1.trans_le (c.tickets_mono B.hb)
  rw [owner,← hx] at live
  obtain ⟨_,_,_,Q,ok⟩ := active_matrix F D G R hs hw live
  have ne : q ≠ ⟨[],[]⟩ := by rintro rfl; exact busy rfl
  obtain ⟨_,_,_,get,shape⟩ := Combine.at_point Q (ok.seen ev) hr ne
  obtain ⟨s',_,_,_,hs',hx',commit,sched,hw',_,_,U,valid,pos⟩ := post
  have win : elect f s' = (S.prog.env s').lane := by
    obtain ⟨_,_,entry,tag,_,_,mem⟩ := scheduled sched hu
    exact winner entry tag (by intro bad; simp [bad] at mem)
  obtain rfl := elected hs' hs (hx'.trans hx.symm) hw' hw win (winner get shape busy)
  obtain ⟨_,_,loc,get,shape⟩ := Combine.at_point U (valid.seen ev) hr ne
  exact H.po ev commit (.inl ((loc.order pos).mpr (sum_before sched hu get shape busy use)))

end Lachesis.FA4SplitContext.Corr.Fix.Block
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.final_order
