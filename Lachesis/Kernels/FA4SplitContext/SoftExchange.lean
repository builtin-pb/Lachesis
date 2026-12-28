import Kernels.FA4SplitContext.SoftBack
import Kernels.FA4SplitContext.CorrWordEvents

/-! # The shared scalar passes to a correction lane and back

The named barrier publishes the value. The return word prevents a later
softmax iteration from overwriting that location before its last read.
Both directions include the final reference and sum. -/
namespace Lachesis.FA4SplitContext.Soft.Link
open Front Flow Prepare Exec Ring2 Tile
open Dispatch (Location)
open Corr.Fix (Block turns shift)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t s : S.Thread} {D : Transcript}
  {i j u d v : Nat} {w r : H.E}

variable (A : (plan H t.2.1.val u).Rules H.X)
  (P : Along 0 (trace p f s B D) (H.runs s))
  (Q : Along 0 (B.itinerary H t) (H.runs t)) (ps : H.Present s) (pt : H.Present t)
  (hs : s.1.val=1) (ht : t.1.val=1) (hw : t.2.2.val/128=2) (hu : u<2)
  (same : t.2.1.val=s.2.1.val) (who : s.2.2.val=t.2.2.val%128 + 128*u) (h : B.Word j d)
include A P Q ps pt hs ht hw hu same who h
set_option maxHeartbeats 1500000

theorem delivered
    (write : H.X.ev w = .own s (s,P.pos (Block.offerWordAt p f s B j d)) 0
        (.acc ⟨laneWord s (316+1024*d),.write .weak v⟩))
    (read : H.X.ev r = .own t (t,Q.pos (B.wordAt H t j u d)) 0
        (.acc ⟨shared t.2.1.val (shift t.2.2.val u + 1024*d) 4,
          .read .weak .ret (.num (B.wordValue H t j u d))⟩)) : H.X.Cause w r := by
  have le := (Block.word_le (extent B H.contract).1 h).1
  obtain ⟨e,_,E,give⟩ := post_gate P ps hs hu same who (Nat.lt_succ_of_le le)
  obtain ⟨q,_,_,W,get⟩ := get_gate Q pt ht hw hu h.2.1
  have strong : H.X.MorallyStrong e q := MorallyStrong.of_cta E.event W.event
    (by rw [ctaOf_own E.event,ctaOf_own W.event,H.cta_location,H.cta_location,hs,ht,same]) rfl rfl
  have sync := carries A give get (Nat.lt_succ_self _) strong
    (by rw [rel,acc?,E.event]; rfl) (by rw [acq,acc?,W.event]; rfl)
  have edge := sync.base (not_restrictedFence_acc E.event) (not_restrictedFence_acc W.event)
  have left := CausalPo.ordinary (H.po write E.event (.inl (P.strict (Block.offer_lt_gate h))))
    (by rw [tcgen05,write]) (by rw [tcgen05,E.event]; rfl)
  have right := CausalPo.ordinary (H.po W.event read (.inl (Q.strict (B.slot_lt_word H t))))
    (by rw [tcgen05,W.event]; rfl) (by rw [tcgen05,read])
  exact H.ok.base_cause ((left.base.trans edge).trans right.base)
    (by rw [proxy,write]) (by rw [proxy,read])
    (by rw [Exec.address,write,Exec.address,read,Block.same_word same who]; rfl)

theorem cleared (h' : B.Word i d) (lt : j < i)
    (write : H.X.ev w = .own s (s,P.pos (Block.offerWordAt p f s B i d)) 0
        (.acc ⟨laneWord s (316+1024*d),.write .weak v⟩))
    (read : H.X.ev r = .own t (t,Q.pos (B.wordAt H t j u d)) 0
        (.acc ⟨shared t.2.1.val (shift t.2.2.val u + 1024*d) 4,
          .read .weak .ret (.num (B.wordValue H t j u d))⟩)) : H.X.Cause r w := by
  have pos := (extent B H.contract).1
  have le := (Block.word_le pos h').1
  obtain ⟨e,_,E,give⟩ := post_ack Q pt ht hw hu h.2.1
  obtain ⟨q,_,W,get⟩ := get_ack P ps hs hu same who (j:=i) (by omega)
  have strong : H.X.MorallyStrong e q := MorallyStrong.of_cta E.event W.event
    (by rw [ctaOf_own E.event,ctaOf_own W.event,H.cta_location,H.cta_location,ht,hs,same]) rfl rfl
  have sync := carries A give get lt strong
    (by rw [rel,acc?,E.event]; rfl) (by rw [acq,acc?,W.event]; rfl)
  have edge := sync.base (not_restrictedFence_acc E.event) (not_restrictedFence_acc W.event)
  have left := CausalPo.ordinary (H.po read E.event (.inl (Q.strict (B.word_lt_ack H t hu h))))
    (by rw [tcgen05,read]) (by rw [tcgen05,E.event]; rfl)
  have right := CausalPo.ordinary (H.po W.event write (.inl (P.strict (Block.wake_lt_offer pos h'))))
    (by rw [tcgen05,W.event]; rfl) (by rw [tcgen05,write])
  exact H.ok.base_cause ((left.base.trans edge).trans right.base)
    (by rw [proxy,read]) (by rw [proxy,write])
    (by rw [Exec.address,read,Exec.address,write,Block.same_word same who]; rfl)

end Lachesis.FA4SplitContext.Soft.Link
#print axioms Lachesis.FA4SplitContext.Soft.Link.delivered
#print axioms Lachesis.FA4SplitContext.Soft.Link.cleared
