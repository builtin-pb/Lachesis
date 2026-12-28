import Kernels.FA4SplitContext.SoftExchange
import Kernels.FA4SplitContext.SoftBell

/-! # The named handoff and return at a cut

Only the arrival used by the named wait has to exist on the sender.
Conversely a subsequent overwrite has already heard all 128 returns,
including the release from the reader of this particular row. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Stats
open Front Flow Prepare Exec Soft.Link
open Corr.Fix (Block shift)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t s : S.Thread} {B : Block c} {w r : H.E}
  {i j u d n m : Nat} {v : Val} {y : Nat} {D : Soft.Transcript} {z z' : State}
  {P : Combine.Path H s (Soft.trace p f s B D) z (Soft.fuel B)}
  {Q : Combine.Path H t (B.itinerary H t) z' B.fuel}

variable (A : (plan H t.2.1.val u).Rules H.X)
  (ht : t.1.val=1) (hw : t.2.2.val/128=2) (hu : u<2) (h : B.Word n d)
  (pt : Combine.Point Q i (B.wordAt H t n u d))
  (read : H.X.ev r=.own t (t,i) 0
    (.acc ⟨shared t.2.1.val (shift t.2.2.val u+1024*d) 4,.read .weak .ret v⟩))
include A ht hw hu h pt read

set_option maxHeartbeats 1100000 in
theorem gate_before :
    ∃ s : S.Thread, ∃ k e a, s.1.val=1 ∧ s.2.1.val=t.2.1.val ∧
      s.2.2.val=t.2.2.val%128+128*u ∧
      sequence H s 2 [row s.2.1.val (Soft.stage s.2.2.val) (sub s)] k=n ∧
      Stage H s k 2 [row s.2.1.val (Soft.stage s.2.2.val) (sub s)] (bar a) e ∧
      H.X.BasePath e r := by
  have lt := B.slot_lt_word (j:=n) (d:=d) (u:=u) H t
  obtain ⟨le,rec,hr,shape,reply⟩ := pt.prior lt (B.slot_get H t h.2.1 hu)
  obtain ⟨_,V,_,_,rfl⟩ := Prepare.named_done shape reply
  rw [row_id ht] at hr
  obtain ⟨a,W⟩ := earlier_stage (k:=2) (fp:=[row t.2.1.val u (sub t)]) (op:=bar (V.own 2))
    read (.inl le) hr rfl
  obtain ⟨q,L⟩ := earlier_stage (k:=3) (fp:=[row t.2.1.val u (sub t)]) (op:=check (V.own 2) (V.own 3))
    read (.inl le) hr rfl
  have num := (slots ht hw hu).number h.2.1 (prior_step pt lt)
  have got : accepted H t.2.1.val u (sub t) (n+1) q :=
    ⟨t,_,a,_,_,⟨ht,rfl,hw⟩,rfl,congrArg Nat.succ num,W,L⟩
  have heard := ((A.good H.ok q).wait (w:=some (sub t)) (m:=n+1) got).reached
  have place : t.2.2.val%32 < ((plan H t.2.1.val u).mode (some (sub t)) n).slots := by
    change _ < 64
    omega
  obtain ⟨e,arr,_,edge⟩ := heard n (Nat.lt_succ_self _) _ place
  obtain ⟨s,k,b,lane,subS,seatS,index,E⟩ := arr
  unfold seat at seatS
  have role : Lane t.2.1.val u s := by
    rcases lane with ok|wrong
    · exact ok
    rw [if_pos wrong.group] at seatS
    omega
  obtain ⟨hs,same,group⟩ := role
  have which : s.2.2.val/32%4=t.2.2.val/32%4 := congrArg Fin.val subS
  have who : s.2.2.val=t.2.2.val%128+128*u := by split_ifs at seatS <;> omega
  have strong : H.X.MorallyStrong e q := MorallyStrong.of_cta E.event L.event
    (by rw [ctaOf_own E.event,ctaOf_own L.event,H.cta_location,H.cta_location,hs,ht,same]) rfl rfl
  have sync := (edge strong).2 (by rw [rel,acc?,E.event]; rfl) (by rw [acq,acc?,L.event]; rfl)
  have transfer := sync.base (not_restrictedFence_acc E.event) (not_restrictedFence_acc L.event)
  have right := CausalPo.ordinary (H.po L.event read (.inl le))
    (by rw [tcgen05,L.event]; rfl) (by rw [tcgen05,read])
  refine ⟨s,k,e,b,hs,same,who,?_,?_,transfer.trans right.base⟩
  · rwa [same,(Soft.Link.same_lane who).1,subS]
  rwa [same,(Soft.Link.same_lane who).1,subS]

set_option maxHeartbeats 1200000 in
theorem back_before (ok : Combine.Checked Q (B.itinerary H t).length)
    (hs : s.1.val=1) (same : s.2.1.val=t.2.1.val)
    (who : s.2.2.val=t.2.2.val%128+128*u) (word : B.Word m d) (lt : n < m)
    (pnt : Combine.Point P j (Block.offerWordAt p f s B m d))
    (write : H.X.ev w=.own s (s,j) 0 (.acc ⟨Soft.laneWord s (316+1024*d),.write .weak y⟩)) :
    H.X.BasePath r w := by
  have pos := (Soft.extent B H.contract).1
  have le := (Block.word_le pos word).1
  obtain ⟨q,wait,po,_⟩ := prior_wake hs (by omega) write pnt (m:=m) (by omega)
    (Block.wake_lt_offer pos word)
  rw [same,(Soft.Link.same_lane who).1] at wait
  have heard := ((A.good H.ok q).wait (w:=none) (m:=m) wait).reached
  have place : t.2.2.val%128 < ((plan H t.2.1.val u).mode none n).slots := by
    rw [bell_slots]
    omega
  obtain ⟨e,arr,_,edge⟩ := heard n lt _ place
  obtain ⟨t',k,b,⟨ht',cta,warp⟩,seatT,num,E⟩ := arr
  have eq : t'=t := Combine.same_thread (ht'.trans ht.symm) cta (by omega)
  subst t'
  obtain ⟨_,ack⟩ := E.at_position (indexed_update _) ok (returns hw hu) num
  have before := (pt.order ack).mpr (B.word_lt_ack H t hu h)
  obtain ⟨s',l,b',⟨hs',same',_⟩,_,L⟩ := wait
  have strong : H.X.MorallyStrong e q := MorallyStrong.of_cta E.event L.event
    (by rw [ctaOf_own E.event,ctaOf_own L.event,H.cta_location,H.cta_location,ht,hs',same']) rfl rfl
  have sync := (edge strong).2 (by rw [rel,acc?,E.event]; rfl) (by rw [acq,acc?,L.event]; rfl)
  have transfer := sync.base (not_restrictedFence_acc E.event) (not_restrictedFence_acc L.event)
  have left := CausalPo.ordinary (H.po read E.event (.inl before))
    (by rw [tcgen05,read]) (by rw [tcgen05,E.event]; rfl)
  have right := CausalPo.ordinary po (by rw [tcgen05,L.event]; rfl) (by rw [tcgen05,write])
  exact (left.base.trans transfer).trans right.base

end Lachesis.FA4SplitContext.Tile.Input.Stats
#print axioms Lachesis.FA4SplitContext.Tile.Input.Stats.gate_before
#print axioms Lachesis.FA4SplitContext.Tile.Input.Stats.back_before
