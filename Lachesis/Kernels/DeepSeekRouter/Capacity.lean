import Kernels.DeepSeekRouter.Cluster.Values

/-! # Rounding each bucket still fits the host workspace

The two bounds on a prefix charge at least one slot per tile and at most
T−1 padding rows per expert. The prefix may omit any number of slots,
since an arbitrary halfword need not name an expert. -/

namespace Lachesis.Router
open Front

variable {k : KLaunch} {expert : Nat → Nat}

theorem count_eq (k : KLaunch) (expert : Nat → Nat) (e : Nat) :
    count k expert e = Nat.count (expert · = e) (8 * rows k) := by
  unfold count
  generalize 8 * rows k = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ,List.range_succ,List.filter_append,List.length_append,ih]
    by_cases h : expert n = e <;> simp [h]

/-- Split at expert n, as in Llama4Routing.Tiles. -/
theorem count_total (k : KLaunch) (expert : Nat → Nat) (n : Nat) :
    ((List.range n).map (count k expert)).sum + Nat.count (fun i => n ≤ expert i) (8 * rows k) =
      8 * rows k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have split : Nat.count (fun i => n ≤ expert i) (8 * rows k) =
        count k expert n + Nat.count (fun i => n + 1 ≤ expert i) (8 * rows k) := by
      rw [count_eq]
      generalize 8 * rows k = m
      induction m with
      | zero => simp
      | succ m ih =>
        simp only [Nat.count_succ, ih]
        split <;> split <;> split <;> omega
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    omega

theorem fits (expert : Nat → Nat) (ht : 0 < tile k) : upTo k expert 256 ≤ capacity k := by
  have prefixBound (n : Nat) :
      upTo k expert n ≤ ((List.range n).map (count k expert)).sum ∧
      upTo k expert n * tile k ≤ ((List.range n).map (count k expert)).sum + n * (tile k - 1) := by
    induction n with
    | zero => simp [upTo]
    | succ n ih =>
      have add : upTo k expert (n + 1) = upTo k expert n + tilesOf k expert n := by
        simp [upTo,List.range_succ]
      rw [add,Nat.add_mul,Nat.succ_mul,List.range_succ,List.map_append,List.sum_append,
        List.map_singleton,List.sum_singleton]
      have mul : tilesOf k expert n * tile k ≤ count k expert n + tile k - 1 :=
        Nat.div_mul_le_self _ _
      have one : tilesOf k expert n ≤ count k expert n := by
        by_contra! h
        have x := Nat.mul_le_mul_right (tile k) h
        rw [Nat.succ_mul] at x
        have := Nat.le_mul_of_pos_right (count k expert n) ht
        omega
      omega
  obtain ⟨one,pad⟩ := prefixBound 256
  have total := count_total k expert 256
  unfold capacity
  dsimp only
  by_cases small : 8 * rows k ≤ 256
  · rw [min_eq_left small, Nat.sub_self, Nat.zero_div, Nat.add_zero]
    omega
  rw [min_eq_right (by omega : 256 ≤ 8 * rows k)]
  suffices upTo k expert 256 - 256 ≤ (8 * rows k - 256) / tile k by omega
  rw [Nat.le_div_iff_mul_le ht,Nat.sub_mul]
  omega

/-- The set of slots which increment one particular shared counter. -/
def bucket (k : KLaunch) (expert : Nat → Nat) (r e : Nat) : Finset Nat :=
  (Finset.range (8 * rows k)).filter fun i => i/256 = r ∧ expert i = e

@[simp] theorem mem_bucket {r e i : Nat} :
    i ∈ bucket k expert r e ↔ i < 8 * rows k ∧ i/256 = r ∧ expert i = e := by simp [bucket]

theorem bucket_total (expert : Nat → Nat) (hn : rows k ≤ 256) (e : Nat) :
    ((List.range 8).map fun r => (bucket k expert r e).card).sum = count k expert e := by
  have split (n : Nat) :
      ((List.range n).map fun r => (bucket k expert r e).card).sum =
        ((Finset.range (8 * rows k)).filter fun i => i/256 < n ∧ expert i = e).card := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,ih,
        ← Finset.card_union_of_disjoint]
      · congr 1
        ext i
        simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_range,mem_bucket]
        omega
      · rw [Finset.disjoint_left]
        intro i h h'
        exact (Finset.mem_filter.mp h).2.1.ne (mem_bucket.mp h').2.1
  rw [split,count_eq,Nat.count_eq_card_filter_range]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

/-- Distinct old values inside each bucket are all that is required of coherence. -/
structure Tickets (k : KLaunch) (expert ticket : Nat → Nat) : Prop where
  bound : ∀ i < 8 * rows k, expert i < 256 → ticket i < (bucket k expert (i/256) (expert i)).card
  different : ∀ r < 8, ∀ e < 256, Set.InjOn ticket ↑(bucket k expert r e)

namespace Tickets
variable {ticket : Nat → Nat}

def values (t : Tickets k expert ticket) (hn : rows k ≤ 256) (ht : 0 < tile k) : Cluster.Values k where
  expert := expert
  ticket := ticket
  hist r e := (bucket k expert r e).card
  issued := t.bound
  empty := by
    intro r _ e _ h
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_iff_forall_notMem.mpr fun i hmem => by
      obtain ⟨hi,hr,_⟩ := mem_bucket.mp hmem
      omega
  total := fun e _ => bucket_total expert hn e
  fits := fits expert ht

end Tickets
end Lachesis.Router
#print axioms Lachesis.Router.Tickets.values
