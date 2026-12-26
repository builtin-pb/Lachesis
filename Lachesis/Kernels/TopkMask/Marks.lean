import Proofs.Kit.Counter

/-! # Three marks per meeting

Within one group, number a mark by three times its meeting plus its
block's lane in the group. The ticket returned by the atomic need
not be that number. Counting the lower tickets shows that the two
agree on the meeting even for an incomplete set of marks. -/

namespace Lachesis.TopkMask
open Classical

/-- A ticket counts earlier increments of a single counter in coherence.
The first mark needs no poll. Every subsequent one follows the poll
for the preceding multiple of three. -/
structure Marks {E : Type} (A : Finset E) (ticket phase cta : E → Nat) : Prop where
  three : ∀ a ∈ A, cta a < 3
  once : ∀ a ∈ A, ∀ b ∈ A, phase a = phase b → cta a = cta b → a = b
  lower : ∀ a ∈ A, 3 * phase a ≤ ticket a
  tickets : ∀ i < A.card, ∃ a ∈ A, ticket a = i
  bounded : ∀ a ∈ A, ticket a < A.card

namespace Marks

variable {E : Type} {A : Finset E} {ticket phase cta : E → Nat}
    (H : Marks A ticket phase cta)
include H

/-- For each full triple covered by the poll, all three marks are present
among the covered tickets. -/
theorem heard {m : Nat} (hm : 3 * m ≤ A.card) {u c : Nat} (hu : u < m) (hc : c < 3) :
    ∃ a ∈ A, ticket a < 3 * m ∧ phase a = u ∧ cta a = c := by
  let P := A.filter fun a => ticket a < 3 * m
  have full : Finset.range (3 * m) ⊆ P.image ticket := by
    intro i hi
    have hi := Finset.mem_range.mp hi
    obtain ⟨a, ha, rfl⟩ := H.tickets i (hi.trans_le hm)
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hi⟩, rfl⟩
  let slot := fun a => 3 * phase a + cta a
  have sub : P.image slot ⊆ Finset.range (3 * m) := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨ha, ht⟩ := Finset.mem_filter.mp ha
    have := H.lower a ha
    have := H.three a ha
    apply Finset.mem_range.mpr
    unfold slot
    omega
  have inj : Set.InjOn slot (P : Set E) := by
    intro a ha b hb eq
    have ha := (Finset.mem_filter.mp ha).1
    have hb := (Finset.mem_filter.mp hb).1
    have := H.three a ha
    have := H.three b hb
    unfold slot at eq
    exact H.once a ha b hb (by omega) (by omega)
  have same : P.image slot = Finset.range (3 * m) :=
    Finset.eq_of_subset_of_card_le sub ((Finset.card_le_card full).trans
      (Finset.card_image_le.trans (Finset.card_image_of_injOn inj).ge))
  have mem : 3 * u + c ∈ P.image slot := same.symm ▸ Finset.mem_range.mpr (by omega)
  obtain ⟨a, ha, hslot⟩ := Finset.mem_image.mp mem
  obtain ⟨ha, ht⟩ := Finset.mem_filter.mp ha
  have := H.three a ha
  unfold slot at hslot
  exact ⟨a, ha, ht, by omega, by omega⟩

theorem upper {a : E} (ha : a ∈ A) : ticket a < 3 * (phase a + 1) := by
  by_contra! h
  obtain ⟨b, hb, ht, hp, hc⟩ := H.heard (h.trans (H.bounded _ ha).le)
    (Nat.lt_succ_self _) (H.three _ ha)
  obtain rfl := H.once _ hb _ ha hp hc
  omega

theorem phase_of {a : E} (ha : a ∈ A) : ticket a / 3 = phase a := by
  have := H.lower _ ha
  have := H.upper ha
  omega

end Marks
end Lachesis.TopkMask
