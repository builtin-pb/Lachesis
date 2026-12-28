import Kernels.FA4SplitContext.CorrOverlayWord

/-! # The matrix lane's CTA release protects the entire output region -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Flow Prepare Tile Exec Classical
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {u g d i q v : Nat} {t : S.Thread} {w e : H.E}

set_option maxHeartbeats 1100000 in
theorem QueryFill.before (fill : QueryFill H t.2.1.val e)
    {A : Finset H.E} {y : H.E} (last : FinalWord H t.2.1.val u A y)
    (ht : t.1.val=1) (touched : ∃ l, H.X.In e l)
    (plain : H.X.tcgen05 w=false) (generic : H.X.proxy w=.generic) (addr : H.X.address w=some 0)
    (protect : Protects H t u w) : H.X.Cause e w := by
  obtain ⟨r,_,_,_,_,wait,_,_,_,po⟩ := protect
  obtain ⟨same,e',ea,j,_,post,signal⟩ := last.witness wait
  obtain ⟨stage,hs,C,⟨D,init,da,dt,obj,fp,arr,bytes,four,one,extra⟩,
    _,_,_,_,_,_,ls,op,load,copied,kind,bytes_,done,member⟩ := fill
  obtain ⟨_,_,qe,_,_,_,_,hm,cta,commit,read,lead,fence,after⟩ := post.order hs
  have atQ : H.X.SameFp qe init := by
    intro l; rw [In,In,W15.shared_fp read,fp]
  have nonsignal : op.obj = false := by
    rcases kind with ⟨_,rfl⟩|rfl <;> rfl
  have data : ∀ b, op.operand? ≠ some (.map b) := by
    rcases kind with ⟨_,rfl⟩|rfl <;> simp [Op.operand?]
  have shared_ : ∀ l ∈ ls, H.X.space l = .shared := by
    intro l hl
    obtain ⟨_,rfl⟩ := bytes_ l hl
    simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches]
    rfl
  have address : H.X.address e = H.X.address w := by
    obtain ⟨l,hl⟩ := touched
    cases ls with
    | nil => simp [In,fp_unit copied] at hl
    | cons a tail =>
      obtain ⟨_,rfl⟩ := bytes_ a (by simp)
      rw [addr,Exec.address,copied]
      rfl
  have onCta := (W15.on_cta fence hm cta).trans (W15.on_cta wait ht rfl).symm
  exact (q_overwrite H.ok obj arr bytes four one extra last.1 last.2.2.1
    load copied nonsignal shared_ done member read atQ lead fence after commit signal ea
    onCta wait same po plain generic data address).2.2

theorem prior (R : Certified H)
    (final : ∀ x, x<c.tickets c.batch → ∀ u, u<2 →
      (∃ r, H.X.fp r = shared x (160+8*u) 8 ∧ H.X.Reads r ∧ H.X.obj r) →
      ∃ A i, FinalWord H x u A i)
    (classify : ∀ x, x<c.tickets c.batch → ∀ e j b, H.X.ev e = .unit j b → H.X.Writes e →
      ∀ o, 3072 ≤ o → o < 134144 →
      H.X.In e (some 1,.byte "__dynamic_shmem__0" (some (x,none)) o) → QueryFill H x e) :
    PriorFills H := by
  intro t u g d i q v w e h b ht warp hu hg hd hi ev he wr ov guard
  obtain ⟨B,owner⟩ := R.busy ht warp ev
  have active : t.2.1.val<c.tickets c.batch := by
    rw [← owner]
    exact (H.contract.decode_owner B.hb B.hm B.hh B.hs).2.1.trans_le (c.tickets_mono B.hb)
  have waited : ∃ r, H.X.fp r = shared t.2.1.val (160+8*u) 8 ∧ H.X.Reads r ∧ H.X.obj r := by
    obtain ⟨r,_,_,_,_,wait,_⟩ := guard
    exact ⟨r,W15.shared_fp wait,by rw [Exec.Reads,acc?,wait]; rfl,by rw [obj,acc?,wait]; rfl⟩
  obtain ⟨A,k,last⟩ := final _ active u hu waited
  obtain ⟨l,hit,occupied⟩ := ov
  rw [In,W15.shared_fp ev] at occupied
  obtain ⟨j,hj,rfl⟩ := W15.shared_byte occupied
  have top := (pad_bound hu (r:=t.2.2.val%128) (v:=2*g+d) (by omega) (by omega)).2
  have fill := classify _ active e h b he wr _ (by unfold pad; omega) (by omega) hit
  exact fill.before last ht ⟨_,hit⟩ (by rw [tcgen05,ev]) (by rw [proxy,ev])
    (by rw [Exec.address,ev];rfl) guard

end Lachesis.FA4SplitContext.Corr.Fix.Overlay

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.prior
