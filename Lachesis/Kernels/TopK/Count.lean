import Kernels.TopK.M2b

/-! # Counting a row's scores by bin -/

namespace Lachesis.TopK
open Front
set_option linter.constructorNameAsVariable false
variable {R : Nat → Nat → Nat} {L : Nat}

/-- The row's scores: thread and place. -/
def slots (L : Nat) : Finset (Nat × Nat) := (Finset.range 1024 ×ˢ Finset.range 16).filter fun p => ix p.1 p.2 < L
theorem mem_slots {p : Nat × Nat} : p ∈ slots L ↔ p.1 < 1024 ∧ p.2 < 16 ∧ ix p.1 p.2 < L := by
  unfold slots; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_assoc]
noncomputable def bin (R : Nat → Nat → Nat) (p : Nat × Nat) : Nat := bn (R p.1) p.2

theorem slots_card (hL : L ≤ 16384) : (slots L).card = L := by
  have : (slots L).image (fun p => ix p.1 p.2) = Finset.range L := by
    ext x
    simp only [Finset.mem_image, mem_slots, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨q, i, ⟨-, -, h⟩, rfl⟩; exact h
    · intro hx
      exact ⟨x % 4096 / 4, 4 * (x / 4096) + x % 4, ⟨by omega, by omega, by unfold ix; omega⟩, by unfold ix; omega⟩
  have inj : Set.InjOn (fun p : Nat × Nat => ix p.1 p.2) (slots L) := by
    rintro ⟨q, i⟩ h1 ⟨q', i'⟩ h2 h
    rw [Finset.mem_coe, mem_slots] at h1 h2
    simp only at h h1 h2
    unfold ix at h
    ext <;> simp only <;> omega
  rw [← Finset.card_image_of_injOn inj, this, Finset.card_range]

theorem hst_card (b : Nat) : hst R L b = ((slots L).filter fun p => bin R p = b).card := by
  unfold hst cnt slots
  rw [Finset.filter_filter, Finset.card_filter, Finset.sum_product, ← List.sum_toFinset _ (List.nodup_range (n := 1024))]
  rw [show (List.range 1024).toFinset = Finset.range 1024 by ext; simp]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.card_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1; ext i; simp only [bin, List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
  exact ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_range.2 h.1, h.2⟩, fun h => ⟨Finset.mem_range.1 (Finset.mem_filter.1 h).1, (Finset.mem_filter.1 h).2⟩⟩

attribute [irreducible] slots

/-- How many scores lie in bins below `n`. -/
noncomputable def cum (R : Nat → Nat → Nat) (L n : Nat) : Nat := ((slots L).filter fun p => bin R p < n).card
theorem cum_zero : cum R L 0 = 0 := by simp [cum]
theorem cum_succ (n : Nat) : cum R L (n + 1) = cum R L n + hst R L n := by
  rw [hst_card, cum, cum, ← Finset.card_union_of_disjoint]
  · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h <;> simp [h1, h]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
  · rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
theorem cum_mono {m n : Nat} (h : m ≤ n) : cum R L m ≤ cum R L n :=
  Finset.card_le_card fun p hp => by simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, by omega⟩
theorem cum_all (hL : L ≤ 16384) {n : Nat} (hn : 4096 ≤ n) : cum R L n = L := by
  rw [cum, Finset.filter_true_of_mem (p := fun p => bin R p < n) fun p _ => (bn_lt _ _).trans_le hn, slots_card hL]
theorem cum_le (hL : L ≤ 16384) (n : Nat) : cum R L n ≤ L := (Finset.card_filter_le _ _).trans (slots_card hL).le
/-- How many lie above the bin `b`. -/
theorem above_card (hL : L ≤ 16384) (b : Nat) : ((slots L).filter fun p => b < bin R p).card = L - cum R L (b + 1) := by
  have := Finset.card_filter_add_card_filter_not (s := slots L) (p := fun p => bin R p < b + 1)
  rw [slots_card hL] at this
  rw [cum, ← Nat.eq_sub_of_add_eq' this]
  congr 1; ext p; simp only [Finset.mem_filter]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
end Lachesis.TopK
