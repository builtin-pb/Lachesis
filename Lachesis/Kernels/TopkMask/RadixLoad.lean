import Kernels.TopkMask.RadixAtoms
import Kernels.TopkMask.RadixCount

/-! # The sums seen at the two histogram loads

A shared update is identified by the local index of a key. A global
update is identified by the block which counted the keys. No thread or
block order is assumed. -/

namespace Lachesis.TopkMask.Radix.Phase
open Front

variable {I : Ids} {E : Type} {G : Exec I E} {fp : List I.Loc} {A : Finset E}
  {y : E → Nat} {r : E} {g : Launched} {state j c n d p m t : Nat} {x : Nat → Nat}

private theorem sum_by {k : Nat} (q : Nat → Bool) (f : Nat → Nat) (index : E → Nat)
    (hit : ∀ a ∈ A, index a < k ∧ q (index a))
    (unique : ∀ a ∈ A, ∀ b ∈ A, index a = index b → a = b)
    (all : ∀ i < k, q i → ∃ a ∈ A, index a = i)
    (value : ∀ a ∈ A, y a = f (index a)) :
    (∑ a ∈ A, y a) = (((List.range k).filter q).map f).sum := by
  rw [← List.sum_toFinset f ((List.nodup_range (n := k)).filter q)]
  refine Finset.sum_bij (fun a _ => index a) ?_ unique ?_ value
  · intro a ha
    simpa only [List.mem_toFinset, List.mem_filter, List.mem_range] using hit a ha
  · intro i hi
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hi
    obtain ⟨a, ha, eq⟩ := all _ hi.1 hi.2
    exact ⟨a, ha, eq⟩

/-- K536. The visit with cursor i contributes once if the key passes
the prefix test and its byte is t. -/
theorem read_local (P : Phase G fp A (fun _ => 1) r) (h : G.Admitted)
    (call : Call state j g) (hc : c < 3) (index : E → Nat)
    (hit : ∀ a ∈ A, index a < span g.ℓ c ∧ hits x d p t (c * chunk g.ℓ + index a))
    (unique : ∀ a ∈ A, ∀ b ∈ A, index a = index b → a = b)
    (all : ∀ i < span g.ℓ c, hits x d p t (c * chunk g.ℓ + i) → ∃ a ∈ A, index a = i) :
    G.rv r = .num (blockCount g.ℓ x d p t c) := by
  have count : (∑ _a ∈ A, (1 : Nat)) = blockCount g.ℓ x d p t c := by
    rw [sum_by (y := fun _ => 1) (fun i => hits x d p t (c * chunk g.ℓ + i)) (fun _ => 1)
      index hit unique all (fun _ _ => rfl)]
    simp [blockCount, List.map_const']
  rw [P.read_sum h, count, Nat.mod_eq_of_lt ((blockCount_le call hc).trans_lt (by decide))]

/-- K580. Only blocks with a positive count contribute. -/
theorem read_global (P : Phase G fp A y r) (h : G.Admitted)
    (call : Call state j g) (inv : Prefix (vocab g.ℓ) x n d p m) (hd : d < 4) (ht : t < 256)
    (block : E → Nat)
    (hit : ∀ a ∈ A, block a < 3 ∧ blockCount g.ℓ x d p t (block a) ≠ 0)
    (unique : ∀ a ∈ A, ∀ b ∈ A, block a = block b → a = b)
    (all : ∀ c < 3, blockCount g.ℓ x d p t c ≠ 0 → ∃ a ∈ A, block a = c)
    (value : ∀ a ∈ A, y a = blockCount g.ℓ x d p t (block a)) :
    G.rv r = .num (window (vocab g.ℓ) x d p t 1) := by
  have count := sum_by (k := 3) (fun c => blockCount g.ℓ x d p t c != 0)
    (blockCount g.ℓ x d p t) block (fun a ha => ⟨(hit a ha).1, bne_iff_ne.mpr (hit a ha).2⟩)
    unique (fun c hc ne => all c hc (bne_iff_ne.mp ne)) value
  have lim : window (vocab g.ℓ) x d p t 1 < 2 ^ 32 :=
    window_le.trans_lt (call.width.2.2.trans_lt (by decide))
  rw [P.read_sum h, count, inv.positive_sum call hd ht, Nat.mod_eq_of_lt lim]

end Lachesis.TopkMask.Radix.Phase

#print axioms Lachesis.TopkMask.Radix.Prefix.kth
#print axioms Lachesis.TopkMask.Radix.Prefix.pass
#print axioms Lachesis.TopkMask.Radix.Phase.read_local
#print axioms Lachesis.TopkMask.Radix.Phase.read_global
