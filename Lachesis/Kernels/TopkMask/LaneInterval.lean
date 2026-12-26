import Kernels.TopkMask.LaneGroup

/-! # A coherent interval of counter increments

Take any initial segment whose other writes in this call follow it.
A source of the first add is a byte outside this call. In particular
a current reset cannot provide the baseline even if it writes zero.
-/

namespace Lachesis.TopkMask.History.Group
open Front Exec Classical
variable {S : Launches} {H : History S} {κ : Fin S.launches.length}
    {raw word : List (Option Nat × Loc)} {A B : Finset H.E} {phase cta : H.E → Nat}
    {N : Nat} {a b w : H.E} {l : Option Nat × Loc}
    (P : H.Group κ raw word A phase cta N)

include P

theorem card : A.card ≤ 3*N := by
  rw [←Finset.card_range (3*N)]
  refine Finset.card_le_card_of_injOn (fun a => 3 * phase a + cta a) ?_ ?_
  · intro a ha
    obtain ⟨_,_⟩ := P.tag a ha
    exact Finset.mem_range.mpr (by change 3 * phase a + cta a < 3*N; omega)
  · intro a ha b hb eq
    obtain ⟨_,_⟩ := P.tag a ha
    obtain ⟨_,_⟩ := P.tag b hb
    change 3 * phase a + cta a = 3 * phase b + cta b at eq
    exact P.once a ha b hb (by omega) (by omega)

theorem bytes (l) (hl : l ∈ word) : (H.X.space l).bits = 8 := by
  obtain ⟨_,_,rfl⟩ := P.loc l hl
  rw [H.heap_global]
  rfl

theorem rmw (ha : a ∈ A) :
    H.X.Reads a ∧ H.X.Writes a ∧ H.X.fp a = word ∧ ¬H.X.IsInit a := by
  obtain ⟨fp,_,_,_,_,_,_,he⟩ := P.mark a ha
  obtain ⟨rd,wr,_⟩ := Radix.add_word he
  exact ⟨rd,wr,fp,by simp [IsInit,he]⟩

theorem atomic (ha : a ∈ A) (hb : b ∈ A) : H.X.AtomicWith a b := by
  obtain ⟨_,_,hl,_,_,_,_,he⟩ := P.mark a ha
  obtain ⟨_,_,hr,_,_,_,_,hf⟩ := P.mark b hb
  exact (H.gpu_strong he hf (hl.trans hr.symm)).atomic

theorem store (ha : a ∈ A) (hl : l ∈ word) : Store H.X κ.val a l := by
  obtain ⟨fp,t,ht,_,_,_,_,he⟩ := P.mark a ha
  exact ⟨(P.rmw ha).2.1,by rwa [In,fp],t,by simp [thOf,he],by rw [H.launch,ht]⟩

theorem outside_call (hw : H.X.Writes w) (hl : l ∈ word) (hit : H.X.In w l)
    (no : ¬Store H.X κ.val w l) :
    (∀ a ∈ A, H.X.co w a) ∨ (∃ t : S.Thread, κ.val < t.1.val ∧ H.X.thOf w = some t ∧
      ∀ a ∈ A, H.X.co a w) := by
  by_cases hi : H.X.IsInit w
  · left
    intro a ha
    obtain ⟨_,wr,_,ni⟩ := P.rmw ha
    exact H.ok.wf.co_init w a hi wr ⟨l,hit,(P.store ha hl).2.1⟩ (fun eq => ni (eq ▸ hi))
  obtain ⟨t,_,_,_,he⟩ := H.mem hi (.inr hw)
  have th : H.X.thOf w = some t := by simp [thOf,he]
  have store : Store H.X t.1.val w l := ⟨hw,hit,t,th,H.launch t⟩
  have ne : t.1.val ≠ κ.val := fun eq => no (eq ▸ store)
  have hs : H.X.space l ≠ .res := by
    obtain ⟨_,_,rfl⟩ := P.loc l hl
    rw [H.heap_global]
    decide
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · left
    intro a ha
    obtain ⟨wr,la,u,hu,hj⟩ := P.store ha hl
    rw [H.launch] at hj
    obtain ⟨ne,ca⟩ := H.ordered_store store hu (.inr wr) la hs (by omega)
    exact H.ok.co_of_cause hw wr ⟨l,hit,la⟩ ne ca
  · right
    refine ⟨t,gt,th,?_⟩
    intro a ha
    have st := P.store ha hl
    obtain ⟨ne,ca⟩ := H.ordered_store st th (.inr hw) hit hs gt
    exact H.ok.co_of_cause st.1 hw ⟨l,st.2.1,hit⟩ ne ca

theorem interval (sub : B ⊆ A)
    (after : ∀ w l, Store H.X κ.val w l → l ∈ word → w ∉ B → ∀ a ∈ B, H.X.co a w) :
    Counter H.X word B where
  ne := by have := P.length; rintro rfl; simp at this
  writes w l hw hl hit := by
    by_cases cur : Store H.X κ.val w l
    · by_cases hb : w ∈ B
      · exact .inr (.inl hb)
      · exact .inr (.inr (after w l cur hl hb))
    rcases P.outside_call hw hl hit cur with early|⟨_,_,_,late⟩
    · exact .inl fun a ha => early _ (sub ha)
    · exact .inr (.inr fun a ha => late _ (sub ha))
  rmw _ ha := P.rmw (sub ha)
  atomic _ ha _ hb := P.atomic (sub ha) (sub hb)
  uniform := ⟨8,P.bytes⟩
  width := by rw [width_sum P.bytes,P.length]
  small := (Finset.card_le_card sub).trans (P.card.trans P.small)
  start a ha first := by
    obtain ⟨fp,t,ht,_,_,_,_,he⟩ := P.mark a (sub ha)
    obtain ⟨read,wr,_⟩ := P.rmw (sub ha)
    refine Radix.read_zero H.ok read (fp.symm ▸ P.bytes) ?_
    intro w l hrf
    have hl : l ∈ word := fp ▸ (show l ∈ H.X.fp a from (H.ok.wf.rf_wf _ _ _ hrf).2.2.2)
    have ready : ∀ j < t.1.val, Ready H.X j := by rw [ht]; exact P.ready
    have no : ¬Store H.X t.1.val w l := by
      rw [ht]
      intro st
      exact H.ok.co_cycle (after w l st hl (first _ _ hrf) a ha)
        (H.ok.rmw_source hrf wr).1
    exact (H.state_source ready (by simp [thOf,he]) (P.loc _ hl) hrf no).2
  inc a ha := by
    obtain ⟨_,_,_,_,_,_,_,he⟩ := P.mark a (sub ha)
    exact (Radix.add_word he).2.2

end Lachesis.TopkMask.History.Group
#print axioms Lachesis.TopkMask.History.Group.interval
