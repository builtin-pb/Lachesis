import Kernels.FA4SplitContext.MatrixLifetimeLast
import Kernels.FA4SplitContext.MatrixLifetimeWait
import Kernels.FA4SplitContext.CorrColumns
import Kernels.FA4SplitContext.CorrFinalGate

/-! # The correction warp waits for the final signal before leaving -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat
open Corr.Fix

private theorem last_mark (F : Frame H) (ht : t.1.val=1) (id : t.2.2.val=256)
    (site : Gate.At H x t 1 i) {v : Val}
    (ev : H.X.ev e=.own t (t,i) 2 (Gate.inc x v)) :
    ∃ s u b, (H.runs t)[i]?=some (Gate.mark (S.prog.env t) s u b) ∧ s.pc=5306 := by
  obtain ⟨s,u,b,hr,_⟩ := site.hit
  have nonempty := site.hit.used hr ht
  obtain ⟨a,z,pos,next⟩ := Gate.standing F ht ev hr (fun q => nonempty (Gate.clean q))
  obtain ⟨w,v,where_,eq⟩ := (Gate.step H ht pos.body pos.regs next).resolve_left nonempty
  rw [eq] at hr
  refine ⟨a,v,w,hr,?_⟩
  have rank := site.hit.pc hr
  have ok := pos.ok
  have visit := (Gate.selected ok where_).2.1
  simp [Gate.visiting,Gate.retired,Gate.syncPC,Nat.beq_eq] at visit
  rcases visit with (h|h)|h|h|h|h <;> rw [id,h] at rank ok <;>
    first | exact h | contradiction

variable {B : Block c}

private theorem late {y : Entry Location}
    (last : meetings (Block.itinerary H B t) ≤ meetings ((Block.itinerary H B t).take i)+1)
    (get : (Block.itinerary H B t)[i]?=some y) :
    Block.outIndex H B t 1+5 < i := by
  by_contra! le
  have fst := Block.final_get H B t (u:=1) (g:=0) (by decide) (by decide)
  have snd := Block.final_get H B t (u:=1) (g:=1) (by decide) (by decide)
  have h := W15.before_meet get (j:=Block.finalAt H B t 1 0) (by unfold Block.finalAt;omega)
  have h' := W15.before_meet fst (j:=Block.finalAt H B t 1 1) (by unfold Block.finalAt;omega)
  have h'' := W15.before_meet snd (List.getElem?_eq_some_iff.mp snd).1
  rw [List.take_length] at h''
  change _ + 1 ≤ _ at h' h''
  omega

theorem release_wait (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (U : H.Units) (C : Corr.Fix.Certified H)
    (ht : t.1.val=1) (tid : t.2.2.val=256) (live : t.2.1.val<c.tickets c.batch)
    (site : Gate.At H t.2.1.val t 1 i) {v : Val}
    (ev : H.X.ev e=.own t (t,i) 2 (Gate.inc t.2.1.val v)) :
    ∃ q j w, H.X.ev q=.own t (t,j) 1
        (.acc ⟨shared t.2.1.val (160+8*1) 8,.read (.strong .acquire .cta) (.wait (.parity false)) w⟩) ∧
      H.X.po q e := by
  obtain ⟨B,owner⟩ := Soft.live_block H live
  have group : t.2.2.val/128=2 := by omega
  obtain ⟨_,P,ok⟩ := C.active ht group B owner
  have V : Playback H t (Block.itinerary H B t) :=
    ⟨numeric F,U,ht,fun _ h => Block.trace_active group h⟩
  obtain ⟨s,u,b,hr,pc⟩ := last_mark F ht tid site ev
  obtain ⟨k,y,pt,get,shape⟩ := Combine.at_point P (ok.seen ev) hr (by intro h; cases h)
  have rule := Block.offer_table (P:=P) F D G R ht live V rfl get
  rw [Nat.zero_add,Nat.zero_add] at rule
  have mem : Ev.meet ((S.prog.env t).meet full s.meets) ⟨s.pc,2⟩ u.ins ∈
      (Gate.mark (S.prog.env t) s u b).own.flatten :=
    List.mem_flatten.mpr ⟨_,.head _,.head _⟩
  have eq := congrArg Offer.site (rule.predict _ shape _ _ _ mem).2
  have bound := at_last (H:=H) (B:=B) (m:=meetings ((Block.itinerary H B t).take k))
    tid (eq.symm.trans pc)
  rw [←length_offers F D G R ht live P V] at bound
  obtain ⟨le,_,hw,⟨_,w,rfl⟩,_⟩ := pt.prior (late bound get)
    (Block.final_wait_get H B t (u:=1) (by decide))
  obtain ⟨q,Q⟩ := Soft.Link.earlier_stage (k:=1) ev (.inl le) hw rfl
  exact ⟨q,_,w,Q.event,H.po Q.event ev (.inl le)⟩

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.release_wait
