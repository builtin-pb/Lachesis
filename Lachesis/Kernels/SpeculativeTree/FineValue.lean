import Kernels.SpeculativeTree.FineCounted

/-! # Atomic minimum selects the first hit, even for a nonmonotone scan -/

namespace Lachesis.SpeculativeTree.History.Minimum
open Front Exec Classical
open FinalShared (dynName)
open Fine (index index_le)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {x : Batch} {z r a : H.E}
  {after : H.E → Prop} (p : H.Updates t x z after) (plan : H.Minimum t x z r) (ht : t.1.val%3 = 2) (hv : x.vocab ≤ 2097152)

/-- Until the first hit's update, the word stays between its index and V.
From then on it is the index. -/
def Seen (H : History S programs n calls) (t : S.Thread) (x : Batch) (F : Finset H.E)
    (v : Val) : Prop :=
  ∃ i, v = .num i ∧ index x t.2.1.val ≤ i ∧ i ≤ x.vocab ∧
    (∀ e ∈ F, H.MinAction t e (index x t.2.1.val) → i = index x t.2.1.val)

section
include p hv in
private theorem step (a) (ha : a ∈ H.mins t)
    (h : Seen H t x ((H.mins t).filter (H.X.co · a)) (H.X.rv a)) :
    Seen H t x (insert a ((H.mins t).filter (H.X.co · a))) (H.X.wv a) := by
  obtain ⟨i,act,lo,hi,_⟩ := p.facts ha
  obtain ⟨v,read,hlo,hhi,win⟩ := h
  refine ⟨min v i,act.step hi (by omega) read,le_min hlo lo,by omega,?_⟩
  intro e he g
  rcases Finset.mem_insert.mp he with rfl|mem
  · have := act.unique g
    omega
  · have := win e mem g
    omega

include p ht hv

theorem invariant (a : H.E) (ha : a ∈ H.mins t) :
    Seen H t x (insert a ((H.mins t).filter (H.X.co · a))) (H.X.wv a) := by
  have read := CountedOver.count H.ok (p.counted ht)
    (P:=Seen H t x)
    (fun _ _ ⟨i,h,_,hi,_⟩ => ⟨i,h,by
      rw [width_sum (H.min_bits ht)]
      change i < 2^32
      omega⟩)
    (fun a ha old => ⟨_,p.first ht hv ha old,index_le ..,le_rfl,by simp⟩)
    (step p hv)
  exact step p hv a ha (read a ha)

end

include plan ht hv

private theorem last :
    ∃ f, H.X.Writes f ∧ H.X.fp f = FinalShared.bytes t dynName 2048 ∧
      H.X.wv f = .num (index x t.2.1.val) ∧ (f = z ∨ f ∈ H.mins t) ∧
      ∀ b, b = z ∨ b ∈ H.mins t → b ≠ f → H.X.co b f := by
  have C := plan.updates.counted ht
  obtain ⟨wz,_,fz,vz,_⟩ := plan.updates.reset_facts
  by_cases nil : H.mins t = ∅
  · have no : index x t.2.1.val = x.vocab := by
      by_contra h
      obtain ⟨a,h⟩ := plan.winner h
      have : a ∈ H.mins t := mem_mins.mpr ⟨_,h⟩
      rw [nil] at this
      exact Finset.notMem_empty a this
    exact ⟨z,wz,fz,by rw [no];exact vz,.inl rfl,by simp [nil]⟩
  have pos := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp nil)
  obtain ⟨f,hf,idx⟩ := CountedOver.card_surj H.ok C
    (show (H.mins t).card - 1 < (H.mins t).card by omega)
  obtain ⟨_,wf,ff,_⟩ := C.rmw f hf
  have prev (b) (hb : b ∈ H.mins t) (ne : b ≠ f) : H.X.co b f := by
    rcases CountedOver.compare H.ok C hb hf with yes|eq|no
    · exact yes
    · exact (ne eq).elim
    have := CountedOver.increasing H.ok C hf hb no
    have := CountedFp.card_lt H.ok hb
    omega
  refine ⟨f,wf,ff,?_,.inr hf,?_⟩
  · obtain ⟨v,eq,lo,hi,won⟩ := invariant plan.updates ht hv f hf
    rw [eq]
    by_cases h : index x t.2.1.val = x.vocab
    · rw [show v = index x t.2.1.val by omega]
    obtain ⟨a,g⟩ := plan.winner h
    have ha : a ∈ H.mins t := mem_mins.mpr ⟨_,g⟩
    rw [won a (by
      rw [Finset.mem_insert,Finset.mem_filter]
      exact or_iff_not_imp_left.mpr (fun ne => ⟨ha,prev _ ha ne⟩)) g]
  · rintro b (rfl|hb) ne
    · obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ C.ne
      exact H.ok.co_of_cause wz wf ⟨l,by rwa [In,fz],by rwa [In,ff]⟩ ne (plan.updates.prior hf).2
    · exact prev b hb ne

theorem value : H.X.rv r = .num (index x t.2.1.val) := by
  obtain ⟨f,wf,ff,vf,hf,last⟩ := last plan ht hv
  obtain ⟨hr,nw,fr⟩ := plan.load
  have ne : f ≠ r := fun he => nw (he ▸ wf)
  have ni : ¬ H.X.IsInit f := by
    rcases hf with rfl|hf
    · exact plan.updates.reset_facts.2.1
    · exact ((plan.updates.counted ht).rmw _ hf).2.2.2
  have cf : H.X.Cause f r := by
    rcases hf with rfl|hf
    · exact plan.ready
    · obtain ⟨_,_,_,_,_,h⟩ := plan.updates.facts hf
      exact h
  rw [←vf]
  refine H.ok.rv_eq hr ?_ (ff.trans fr.symm) (.inr ⟨_,8,vf,by rw [fr];exact H.min_bits ht,?_⟩)
  · intro l hl
    obtain ⟨b,rf⟩ := H.ok.wf.rf_total _ _ hr hl
    obtain ⟨wb,_,hit,_⟩ := H.ok.wf.rf_wf _ _ _ rf
    have loc : H.X.In f l := by rwa [In,ff,←fr]
    have init : ¬ H.X.IsInit b := fun ini => H.ok.no_read_init rf ini wf loc ni ne cf
    rw [In,fr] at hl
    by_cases eq : b = f
    · rwa [eq] at rf
    have mem : b = z ∨ b ∈ H.mins t := by
      rcases plan.writes b l wb init hl hit with h|⟨i,h,_⟩
      · exact .inl h
      · exact .inr (mem_mins.mpr ⟨i,h⟩)
    exact (H.ok.no_read_overwritten rf wf loc (Ne.symm eq) ne cf (last b mem eq)).elim
  rw [fr]
  change index x t.2.1.val < 2^32
  exact (index_le x t.2.1.val).trans_lt (by omega)

end Lachesis.SpeculativeTree.History.Minimum
#print axioms Lachesis.SpeculativeTree.History.Minimum.value
