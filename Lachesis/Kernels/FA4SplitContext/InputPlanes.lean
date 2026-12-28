import Kernels.FA4SplitContext.InputOperand

/-! # Position and exact shared bytes read by each active matrix unit -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Reader
open Front Flow Exec Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)
local notation "byte" => Corr.Fix.Output.atByte
open Leader (base)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t l : S.Thread} {B : Block c} {x i j m ob u k n pc : Nat}
  {R : Reader H B t} {r : Record} {e z : H.E} {b : Access Location H.E .unit}

theorem plane (R : Reader H B t) (U : H.Units) (ht : l.1.val=1) (hx : l.2.1.val=t.2.1.val)
    (hw : l.2.2.val/32=12) {d dims ws}
    (ev : H.X.ev z=.own l (l,i) 0 (.issue (.mma d dims ws)))
    (unit : H.X.ev e=.unit z b) (hit : H.X.In e (byte x ob)) :
    l=t ∧ ∃ u<2, ∃ j<Soft.size B, (∃ v, b.op=.read .weak (.feed .src) v) ∧
      ((∃ d<12, H.X.ev z=.own t (t,i) 0 (.issue (.mma (64*u) (128,64) false)) ∧
        Combine.Point R.path i (base c p t B.b+Index.q u j d) ∧
        (b.fp=qBytes t.2.1.val u d ∨ b.fp=kBytes t.2.1.val ((2*j)%4) d)) ∨
       ∃ d<4, Combine.Point R.path i (base c p t B.b+Index.v (Soft.size B-1) u j d) ∧
        b.fp=vBytes t.2.1.val ((2*j+1)%4) d) := by
  obtain ⟨same,u,hu,j,hj,P,hp,which⟩ := R.product U ht hx hw ev unit
  subst l
  obtain ⟨_,_,_,_,hr,_,issuer⟩ := H.issuer unit
  cases issuer.symm.trans ev
  refine ⟨rfl,u,hu,j,hj,?_⟩
  have small : j≤Soft.size B-1 := by omega
  rcases which with ⟨d,hd,pt,prod⟩|⟨d,hd,pt,prod⟩
  · obtain ⟨_,get⟩ := Index.q_at (S.prog.env t) t.2.1.val hu small hd
    have shape := pt.shape (R.get get) hr
    unfold score at shape
    rcases addresses hit unit shape hr ev with ⟨eq,_,read⟩|⟨eq,read⟩|⟨_,no⟩
    · exact ⟨read,.inl ⟨_,hd,hp ▸ prod.issue,pt,.inl eq⟩⟩
    · exact ⟨read,.inl ⟨_,hd,hp ▸ prod.issue,pt,.inr eq⟩⟩
    contradiction
  obtain ⟨_,get⟩ := Index.v_at (S.prog.env t) t.2.1.val hu small hd
  have shape := pt.shape (R.get get) hr
  unfold sum at shape
  rcases addresses hit unit shape hr ev with ⟨_,no,_⟩|⟨eq,read⟩|⟨eq,_⟩
  · exact (no rfl).elim
  · exact ⟨read,.inr ⟨_,hd,pt,eq⟩⟩
  exact (not_cell hit unit eq).elim

theorem available (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (A : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (ht : l.1.val=1) (hw : l.2.2.val/32=12) {d dims ws}
    (ev : H.X.ev z=.own l (l,i) 0 (.issue (.mma d dims ws)))
    (unit : H.X.ev e=.unit z b) : ∃ B : Block c, Nonempty (Reader H B l) := by
  rcases lt_or_ge l.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨q,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
    obtain ⟨hm,hh,hs,own⟩ := H.contract.ticket_owner hb lo hi
    let B : Block c := ⟨q,_,_,_,hb,hm,hh,hs,(H.contract.count_bounds q).2,H.contract.splits_bounds.2⟩
    obtain ⟨t,same,⟨M⟩⟩ := reader (B:=B) F D G A ht own
    obtain ⟨rfl,_⟩ := M.locate ht same.symm hw ev unit
    exact ⟨_,⟨M⟩⟩
  obtain ⟨_,_,_,P,ok,⟨_,rfl⟩|⟨_,hb,_,hi,_⟩⟩ := Matrix.visible F D G A ht hw (handles F _)
  · obtain ⟨_,_,_,_,hr,busy,issuer⟩ := H.issuer unit
    cases issuer.symm.trans ev
    obtain ⟨_,_,_,get,shape⟩ := Combine.at_point P (ok.checked.seen ev) hr
      (by rintro rfl; exact busy rfl)
    exact (busy (Corr.Fix.Guard.rest _ (List.mem_of_getElem? get) shape)).elim
  exact (idle.not_gt (hi.trans_le (c.tickets_mono hb))).elim

end Lachesis.FA4SplitContext.Tile.Matrix.Reader
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Reader.plane
