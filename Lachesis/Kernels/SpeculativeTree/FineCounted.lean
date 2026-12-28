import Kernels.SpeculativeTree.FineOrder
import Kernels.MoeDispatch.Done.Index

/-! # The word's coherence order starts with the vocabulary sentinel -/

namespace Lachesis.SpeculativeTree.History
open Front Exec Classical
open FinalShared (dynName)
open Fine (index index_le)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {x : Batch} {z r a : H.E}

noncomputable def mins (H : History S programs n calls) (t : S.Thread) :=
  (MinAction.finite H t).toFinset

theorem mem_mins : a ∈ H.mins t ↔ ∃ i, H.MinAction t a i := Set.Finite.mem_toFinset _

/-- The reset and the updates already issued. The optional condition
on each proposal records the upper ordering edge when proving a load. -/
structure Updates (H : History S programs n calls) (t : S.Thread) (x : Batch)
    (z : H.E) (after : H.E → Prop) : Prop where
  reset : ∃ u q k, H.X.ev z = .own u q k (.acc ⟨FinalShared.bytes t dynName 2048,.write .weak x.vocab⟩)
  writes : ∀ w l, H.X.Writes w → ¬H.X.IsInit w → l ∈ FinalShared.bytes t dynName 2048 → H.X.In w l →
    w = z ∨ ∃ i, H.MinAction t w i ∧ index x t.2.1.val ≤ i ∧ i < 2^31 ∧
      H.X.Cause z w ∧ after w

theorem Minimum.updates (p : H.Minimum t x z r) : H.Updates t x z (H.X.Cause · r) :=
  ⟨p.reset,p.writes⟩

namespace Updates
variable {after : H.E → Prop} (p : H.Updates t x z after)
include p

theorem reset_facts :
    H.X.Writes z ∧ ¬H.X.IsInit z ∧ H.X.fp z = FinalShared.bytes t dynName 2048 ∧
    H.X.wv z = .num x.vocab ∧ ¬H.X.Reads z := by
  obtain ⟨_,_,_,hz⟩ := p.reset
  refine ⟨by rw [Exec.Writes,acc?,hz]; rfl,?_,?_,?_,?_⟩
  · rintro ⟨_,_,e⟩;rw [hz] at e; contradiction
  · rw [fp_own hz];rfl
  · rw [wv,acc?,hz];rfl
  · rw [Reads,acc?,hz];exact Bool.false_ne_true

theorem facts (ha : a ∈ H.mins t) :
    ∃ i, H.MinAction t a i ∧ index x t.2.1.val ≤ i ∧ i < 2^31 ∧
      H.X.Cause z a ∧ after a := by
  obtain ⟨i,h⟩ := mem_mins.mp ha
  have ⟨hr,hw,hf,hni⟩ := h.facts
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil (FinalShared.bytes t dynName 2048) (by simp [FinalShared.bytes,AllReduce.sharedBytes])
  exact (p.writes _ _ hw hni hl (by rwa [In,hf])).resolve_left
    fun e => p.reset_facts.2.2.2.2 (e ▸ hr)

theorem prior (ha : a ∈ H.mins t) : z ≠ a ∧ H.X.Cause z a := by
  obtain ⟨_,h,_,_,ca,_⟩ := p.facts ha
  exact ⟨fun e => p.reset_facts.2.2.2.2 (e.symm ▸ h.facts.1),ca⟩

theorem counted (ht : t.1.val%3 = 2) : H.X.CountedOver (FinalShared.bytes t dynName 2048) (H.mins t) := by
  refine ⟨by simp [FinalShared.bytes,AllReduce.sharedBytes],?_,?_,?_,⟨8,H.min_bits ht⟩⟩
  · intro w l hw hl hit
    by_cases init : H.X.IsInit w
    · left
      intro a ha
      obtain ⟨_,g⟩ := mem_mins.mp ha
      obtain ⟨_,wa,fp,ni⟩ := g.facts
      exact H.ok.wf.co_init _ _ init wa ⟨_,hit,by rwa [In,fp]⟩ (fun e => ni (e ▸ init))
    rcases p.writes w l hw init hl hit with rfl|⟨i,h,_⟩
    · left
      intro a ha
      obtain ⟨_,g⟩ := mem_mins.mp ha
      obtain ⟨_,wa,fp,_⟩ := g.facts
      exact H.ok.co_of_cause hw wa ⟨_,hit,by rwa [In,fp]⟩ (p.prior ha).1 (p.prior ha).2
    exact .inr (.inl (mem_mins.mpr ⟨i,h⟩))
  · intro a ha
    obtain ⟨_,h⟩ := mem_mins.mp ha
    exact h.facts
  · intro a ha b hb
    obtain ⟨_,h⟩ := mem_mins.mp ha
    obtain ⟨_,g⟩ := mem_mins.mp hb
    exact h.atomic g

theorem first (ht : t.1.val%3 = 2) (hv : x.vocab ≤ 2097152)
    (ha : a ∈ H.mins t) (old : ∀ l w, H.X.rf w l a → w ∉ H.mins t) :
    H.X.rv a = .num x.vocab := by
  obtain ⟨wz,nz,fz,vz,_⟩ := p.reset_facts
  obtain ⟨read,_,fa,_⟩ := (p.counted ht).rmw _ ha
  obtain ⟨ne,ca⟩ := p.prior ha
  rw [← vz]
  refine H.ok.rv_eq read ?_ (fz.trans fa.symm) (.inr ⟨_,8,vz,by rw [fa];exact H.min_bits ht,?_⟩)
  · intro l hl
    obtain ⟨w,hw⟩ := H.ok.wf.rf_total _ _ read hl
    obtain ⟨wf,_,hit,_⟩ := H.ok.wf.rf_wf _ _ _ hw
    have hz : H.X.In z l := by rwa [In,fz,←fa]
    have ini : ¬H.X.IsInit w := fun ini => H.ok.no_read_init hw ini wz hz nz ne ca
    rw [In,fa] at hl
    rcases p.writes _ _ wf ini hl hit with e|⟨i,h,_⟩
    · rwa [e] at hw
    exact (old l w hw (mem_mins.mpr ⟨i,h⟩)).elim
  rw [fa]
  change x.vocab < 2^32
  omega

end Updates
end Lachesis.SpeculativeTree.History
