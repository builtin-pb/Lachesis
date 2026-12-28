import Kernels.FA4SplitContext.CorrScalar
import Kernels.FA4SplitContext.SoftExchange
import Proofs.Kit.Answer

/-! # Every consumed scalar comes from the right visit

One named barrier transmits the current value. The acknowledgment
keeps the following visit from contributing a byte. Earlier visits
are excluded by coherence and the current store. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Exec
open Dispatch (Location)
open Soft (Transcript)
variable {S : Launches} {t s : S.Thread} {c : FA4SplitContext.Call}
  {p f a : Launched} {H : History c S p f a} {B : Block c}
  {D : Transcript} {j d u : Nat}

set_option maxHeartbeats 1650000 in
theorem transferred_word (F : Frame H) (C : Soft.Certified H)
    (A : (Soft.Link.plan H t.2.1.val u).Rules H.X)
    (P : Along 0 (Soft.trace p f s B D) (H.runs s))
    (Q : Along 0 (B.itinerary H t) (H.runs t)) (ps : H.Present s) (pt : H.Present t)
    (hs : s.1.val=1) (ht : t.1.val=1) (hw : t.2.2.val/128=2) (hu : u<2)
    (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val)
    (same : t.2.1.val=s.2.1.val) (who : s.2.2.val=t.2.2.val%128+128*u) (h : B.Word j d) :
    B.wordClaim D j d (B.wordValue H t j u d) := by
  obtain ⟨w,v,store,small,ok⟩ := issued_word P ps h
  obtain ⟨r,read⟩ := accepted_word Q pt hu h
  have ordered := Soft.Link.delivered A P Q ps pt hs ht hw hu same who h store read
  have rd : H.X.Reads r := by rw [Exec.Reads,acc?,read]; rfl
  have wr : H.X.Writes w := by rw [Writes,acc?,store]; rfl
  have ne : w≠r := by rintro rfl; rw [Writes,acc?,read] at wr; cases wr
  have fp : H.X.fp r = Soft.laneWord s (316+1024*d) := by
    rw [W15.shared_fp read,same_word same who]
  have pos := (Soft.extent B H.contract).1
  have source : ∀ b l, H.X.rf b l r → b=w := by
    intro b l rf
    obtain ⟨write,_,wb,at_⟩ := H.ok.wf.rf_wf _ _ _ rf
    rw [In,fp] at at_
    have hit : H.X.In w l := by rw [In,W15.shared_fp store]; exact at_
    have noninit : ¬H.X.IsInit b := fun h =>
      H.ok.no_read_init rf h wr hit (not_init_own store) ne ordered
    obtain ⟨k,y,word,ev⟩ := scalar_owner F C P hs (by omega) (owner.trans same)
      (word_le pos h).2 at_ write noninit wb
    rcases lt_trichotomy k j with earlier|rfl|later
    · by_contra neq
      have first := H.ok.po_acc_cause (H.po ev store (.inl (P.strict (offer_sorted pos word h earlier))))
        ev store (by rw [proxy,ev]) (by rw [proxy,store]) (by rw [Exec.address,Exec.address,ev,store]; rfl)
      exact H.ok.no_read_overwritten rf wr hit (Ne.symm neq) ne ordered
        (H.ok.co_of_cause write wr ⟨l,wb,hit⟩ neq first)
    · exact scalar_unique P h ev store
    exact (H.ok.not_cause_rf rf (Soft.Link.cleared A P Q ps pt hs ht hw hu same who h word later ev read)).elim
  have all : ∀ l ∈ H.X.fp r, H.X.rf w l r := by
    intro l hl
    obtain ⟨b,rf⟩ := H.ok.wf.rf_total r l rd hl
    rwa [source b l rf] at rf
  have num : H.X.rv r = .num v := by
    refine last_num ((W15.shared_fp store).trans fp.symm)
      (by rw [wv,acc?,store]; rfl) ?_ ?_ all source (H.ok.wf.rv_wf _ rd)
    · rw [fp]
      exact W15.shared_bits H
    rw [fp,Soft.laneWord,shared,List.length_map,List.length_range]
    exact small
  have value : H.X.rv r = .num (B.wordValue H t j u d) := by rw [rv,acc?,read]; rfl
  cases Val.num.inj (num.symm.trans value)
  exact ok

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.transferred_word
