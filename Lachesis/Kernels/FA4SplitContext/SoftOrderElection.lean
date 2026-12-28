import Kernels.FA4SplitContext.W15All
import Kernels.FA4SplitContext.SoftOrderWarp
import Kernels.FA4SplitContext.SoftOrderWait
import Kernels.FA4SplitContext.SoftRank

/-! # The elected lane hears every contributor
All 32 arrivals on the upper release path use the eighth offset in
this iteration's ten warp meetings. -/
namespace Lachesis.FA4SplitContext.Soft.Order.Book
open Front Flow Prepare Tile Exec
open Corr.Fix (Block)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {x u j i k : Nat} {t s : S.Thread}
  {A : Book H B x u} {h : Link.Lane x u t} {e q : H.E} {D : Transcript}

theorem warp_site (hj : j<size B) :
    (trace p f t B D)[atBlock p f t B j+15]? =
      some (warpSync (S.prog.env t) (if j=0 then 2886 else 3223)) := by
  apply in_turn hj
  cases j <;> rfl

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem warp_rank (H : History c S p f a) (ht : t.1.val=1) (hj : j<size B) :
    meetings ((trace p f t B D).take (atBlock p f t B j+15)) = ordinal t B j+8 := by
  rw [List.take_add,W15.meetings_append,block_rank H ht hj.le,
    strip hj (le_trans (by decide : 15 ≤ 18) width_le)]
  cases j <;> rfl

private theorem warp_step (A : Book H B x u) (h : Link.Lane x u t) (hj : j<size B) :
    let i := (A.script h).pos (atBlock p f t B j+15)
    let l := (some 1,Loc.meet x (t.2.2.val/32) full (ordinal t B j+8))
    ∃ e q v w, W15.Early H x (t.2.2.val/32) (ordinal t B j+8) e ∧
      H.X.ev e = .own t (t,i) 0
        (.acc ⟨[l],.rmw (.strong (.relaxed,.release) .cta) .rendezvousArrive none v⟩) ∧
      H.X.ev q = .own t (t,i) 1
        (.acc ⟨[l],.read (.strong .acquire .cta) (.wait (.reached 32)) w⟩) := by
  let P := A.script h
  let i := P.pos (atBlock p f t B j+15)
  let l := (some 1,Loc.meet x (t.2.2.val/32) full (ordinal t B j+8))
  obtain ⟨_,hr,⟨s,y,hs,hm,ok⟩,reply⟩ := P.visit (warp_site hj)
  rcases ok with rfl|⟨rfl,bad⟩
  · have loc : (S.prog.env t).meet full s.meets = l := by
      rw [hm,Nat.zero_add,warp_rank H h.launch hj,History.meet,h.launch,h.cta]
    rw [syncEvs,meetEv] at hr
    simp only [loc,(Tile.units H h.launch).1] at hr
    obtain ⟨a,ha⟩ := (show H.Present t from A.present t) (i:=i) (k:=0) (j:=1) (x:=.acc ⟨[l],
      .rmw (.strong (.relaxed,.release) .cta) .rendezvousArrive none (y.own 0)⟩)
      (by rw [ownAt,hr] <;> rfl)
    obtain ⟨b,hb⟩ := (show H.Present t from A.present t) (i:=i) (k:=1) (j:=0) (x:=.acc ⟨[l],
      .read (.strong .acquire .cta) (.wait (.reached 32)) (y.own 1)⟩)
      (by rw [ownAt,hr] <;> rfl)
    exact ⟨a,b,_,_,⟨t,i,0,_,_,⟨s.pc,0⟩,y.ins,ha,h.launch,h.cta,rfl,
      by rw [ownAt,hr] <;> rfl⟩,ha,hb⟩
  cases bad.symm.trans (succeeded hs reply)

theorem elected (A : Book H B x u) (h : Link.Lane x u t) :
    ∃ s : S.Thread, Link.Lane x u s ∧ s.2.2.val/32=t.2.2.val/32 ∧
      lead f s=(S.prog.env s).lane := by
  have small := A.bound h
  have bound := (lead f t).isLt
  obtain ⟨s,hs,sx,sl⟩ := W15.at_lane H h.launch
    (l:=32*(t.2.2.val/32)+(lead f t).val) (by omega)
  have eq : s.2.2.val/32=t.2.2.val/32 := by omega
  have := h.group
  refine ⟨s,⟨hs,sx.trans h.cta,by omega⟩,eq,?_⟩
  have same : lead f s=lead f t := by rw [lead,lead,sx,eq]
  apply Fin.ext
  rw [Tile.lane,same]
  omega

theorem across (A : Book H B x u) (h : Link.Lane x u t) (hs : Link.Lane x u s)
    (same : s.2.2.val/32=t.2.2.val/32) (hj : j<size B)
    (before : H.X.ev e = .own t (t,(A.script h).pos (atBlock p f t B j+14)) 0
        (.fence .tcBefore)) {v : Val}
    (post : H.X.ev q = .own s (s,(A.script hs).pos (atBlock p f s B j+17)) 0
        (.acc ⟨event s 128,Link.update v⟩)) : H.X.BasePath e q := by
  obtain ⟨a,_,_,_,first,ea,_⟩ := A.warp_step h hj
  obtain ⟨_,b,_,_,_,_,eb⟩ := A.warp_step hs hj
  have num : ordinal s B j=ordinal t B j := by rw [ordinal,ordinal,same]
  rw [num,same] at eb
  have strong := MorallyStrong.of_cta ea eb
    (by rw [ctaOf_own ea,ctaOf_own eb,H.cta_location,H.cta_location,h.launch,hs.launch,h.cta,hs.cta])
    rfl rfl
  have sync := warp_order first eb strong (by rw [rel,acc?,ea] <;> rfl)
  have left := path_plain (H.po before ea (.inl ((A.script h).strict (by omega))))
    (.inr ⟨_,_,_,before⟩) (by rw [tcgen05,ea] <;> rfl)
  have right := path_plain (H.po eb post (.inl ((A.script hs).strict (by omega))))
    (.inl (by rw [tcgen05,eb] <;> rfl)) (by rw [tcgen05,post] <;> rfl)
  exact (left.trans (sync.base (not_restrictedFence_acc ea) (not_restrictedFence_acc eb))).trans right

end Lachesis.FA4SplitContext.Soft.Order.Book
