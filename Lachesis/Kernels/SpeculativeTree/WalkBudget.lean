import Kernels.SpeculativeTree.Walk

/-! The suffix charged at a node comprises the edges whose parents have
at least its rank. Every accepted step removes all the current siblings. -/

namespace Lachesis.SpeculativeTree

def remaining (t : Tree) (rank : Nat → Nat) (n p : Nat) : Nat :=
  ∑ q ∈ (List.range n).toFinset.filter (fun q => rank p ≤ rank q), (t.children q).length

variable {n p i v : Nat} {t : Tree} {rank : Nat → Nat}

theorem remaining_le (ht : t.Valid n v) : remaining t rank n p ≤ n - 1 := by
  let edges := (List.range n).flatMap t.children
  have h : edges.toFinset ⊆ Finset.Ico 1 n := by
    obtain ⟨r, hr⟩ := ht.acyclic
    intro j hj
    obtain ⟨q, hq, hj⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hj)
    obtain ⟨hl, hu, _⟩ := hr q (List.mem_range.mp hq) j hj
    exact Finset.mem_Ico.mpr ⟨hl,hu⟩
  have hlen := Finset.card_le_card h
  rw [List.toFinset_card_of_nodup ht.once, Nat.card_Ico] at hlen
  rw [List.length_flatMap, ← List.sum_toFinset _ List.nodup_range] at hlen
  exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hlen

theorem remaining_here (hp : p < n) : (t.children p).length ≤ remaining t rank n p :=
  Finset.single_le_sum (f := fun q => (t.children q).length) (fun _ _ => Nat.zero_le _)
    (by simp [hp])

theorem remaining_step (hp : p < n) (hpi : rank p < rank i) :
    (t.children p).length + remaining t rank n i ≤ remaining t rank n p := by
  unfold remaining
  rw [← Finset.sum_insert (a := p) (f := fun q => (t.children q).length) (by simp [hp, hpi.not_ge])]
  apply Finset.sum_le_sum_of_subset
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · simp [hp]
  · exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hq).1, hpi.le.trans (Finset.mem_filter.mp hq).2⟩

end Lachesis.SpeculativeTree
