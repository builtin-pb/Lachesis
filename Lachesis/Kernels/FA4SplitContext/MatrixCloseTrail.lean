import Kernels.FA4SplitContext.MatrixCloseOrder
import Kernels.FA4SplitContext.SoftNumber

/-! # No skipped operation along the allocator history -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat
variable {B : Book H t}

theorem Posting.prior (tid : t.2.2.val=384) (post : Posting B (n+1) e) :
    ∃ w, Posting B n w := by
  have bound := post.limit
  have lead : (S.prog.env t).leads := (leads H B.launch).mpr (by omega)
  obtain ⟨i,b,ev,_,pt⟩ := post
  rcases show n=0 ∨ n=1 by omega with rfl|rfl
  · have le := B.head.length_le
    rw [List.length_append,List.length_singleton] at le
    have lt : (requesting c t).length < slot B (0+1) := le
    obtain ⟨before,r,hr,hs,ok⟩ := pt.prior lt B.grant_get
    obtain ⟨s,u,d,rest,_,_,step,rfl⟩ := collective_done hs ok
    unfold grant at step
    simp only [if_pos lead] at step
    obtain ⟨_,fit,restEq⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp restEq
    cases eq
    have priorSeen := H.visible_before ev before hr
    obtain ⟨w,hw⟩ := priorSeen (k:=2) (j:=0) rfl
    simp only [Option.guard_eq_some'] at fit
    exact ⟨w,_,_,hw,.enter fit,Soft.Link.prior_step pt lt⟩
  have lt : B.rest.length < slot B (1+1) := by change _ < B.rest.length+2; omega
  obtain ⟨before,r,hr,hs,ok⟩ := pt.prior lt B.hand_get
  obtain ⟨s,u,d,rest,_,_,step,rfl⟩ := collective_done hs ok
  simp only [relinquish,if_pos lead,Option.some.injEq] at step
  subst rest
  have priorSeen := H.visible_before ev before hr
  obtain ⟨w,hw⟩ := priorSeen (k:=2) (j:=0) rfl
  exact ⟨w,_,_,hw,.give,Soft.Link.prior_step pt lt⟩

theorem release (B : Book H t) (tid : t.2.2.val=384)
    (exit : ∃ q k e, H.X.ev e=.own t q k .exit) :
    ∃ e, Posting B 2 e := by
  obtain ⟨_,_,_,ev⟩ := exit
  obtain ⟨vis,ex⟩ := H.exit_last ev
  have issued := B.ok.checked.issued vis
  obtain ⟨along⟩ := B.ok.checked.complete vis (ex issued.2.1.issues)
  obtain ⟨r,hr,hs,ok⟩ := along.visit B.free_get
  obtain ⟨s,u,d,rest,_,_,step,rfl⟩ := collective_done hs ok
  have lead : (S.prog.env t).leads := (leads H B.launch).mpr (by omega)
  simp only [Matrix.free,if_pos lead,Option.some.injEq] at step
  subst rest
  obtain ⟨w,hw⟩ := vis.visible H hr (k:=2) (j:=0) rfl
  obtain ⟨_,_,n,tag,pt⟩ := operation B hw (j:=0) (by rw [ownAt,hr];rfl) (.head _)
  cases tag
  exact ⟨w,_,_,hw,.leave,pt⟩

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.release
