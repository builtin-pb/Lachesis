import Kernels.FA4SplitContext.Quota

/-! # The scheduler cannot ask for an empty last piece

The count is bounded using the actual integer divisor at P146. Forward
rounds up *again* for the common width of all pieces. The product of the
smaller last index and this width still falls strictly below the key count.
-/

namespace Lachesis.FA4SplitContext
open Front

variable {c : Call} {p f a : Launched}

namespace Call

theorem longest_le {g : Nat → Nat} {u : Nat} :
    c.longest g ≤ u ↔ ∀ b < c.batch, g b ≤ u := by
  have fold (xs : List Nat) (i : Nat) :
      xs.foldl max i ≤ u ↔ i ≤ u ∧ ∀ x ∈ xs, x ≤ u := by
    induction xs generalizing i with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons, ih, max_le_iff, List.forall_mem_cons, and_assoc]
  simp only [longest, fold, Nat.zero_le, true_and, List.forall_mem_map, List.mem_range]

theorem le_longest (g : Nat → Nat) {b : Nat} (hb : b < c.batch) : g b ≤ c.longest g :=
  (longest_le (c := c) (g := g)).mp le_rfl b hb

theorem tickets_succ (b : Nat) :
    c.tickets (b+1) = c.tickets b + 16 * c.count b * ((c.nq b + 255) / 256) := by
  simp [tickets, List.range_succ]

theorem grid_le_slots (c : Call) : c.grid ≤ c.slots := by
  unfold grid slots
  omega

end Call

namespace Host
variable (H : Host c p f a)
include H

theorem prefix_mono {i j : Nat} (h : i ≤ j) (hj : j ≤ c.batch) :
    c.q i ≤ c.q j ∧ c.k i ≤ c.k j := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ j h ih =>
    obtain ⟨q,k⟩ := ih (by omega)
    obtain ⟨q',k'⟩ := H.lengths.2.2 j hj
    exact ⟨q.trans q'.le, k.trans k'.le⟩

theorem splits_bounds : 2 ≤ c.splits ∧ c.splits ≤ 9 := by
  obtain ⟨hb,hq,_,ht,_⟩ := H.selection
  have pos : 0 < c.tiles := Nat.mul_pos hb (show 0 < (c.longest c.nq + 255) / 256 by omega)
  have hp : 0 < 16 * c.tiles := by omega
  exact ⟨(Nat.le_div_iff_mul_le hp).mpr (by omega),
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (by omega))⟩

/-- The largest live product sum is attained by a single request of
1024 queries and 65536 keys. -/
theorem work_bounds : 127 ≤ c.work ∧ c.work ≤ 8192 := by
  constructor
  · have bound : c.longest c.nk ≤ 64 * c.work := by
      refine Call.longest_le.mpr fun b hb => ?_
      have m : 0 < c.m b := by
        have := (H.lengths.2.2 b hb).1
        unfold Call.m Call.nq
        omega
      have prod : c.m b * c.n b ≤ c.work := by
        unfold Call.work
        apply List.le_sum_of_mem
        exact List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩
      have n := (Nat.le_mul_of_pos_left (c.n b) m).trans prod
      unfold Call.n at n
      omega
    have := H.selection.2.2.1
    omega
  · let u := (c.longest c.nq + 255) / 256
    have bound (i : Nat) (hi : i ≤ c.batch) :
        ((List.range i).map fun j => c.m j * c.n j).sum ≤ i * (2 * u * 1024) := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, Nat.succ_mul]
        refine Nat.add_le_add (ih (by omega)) (Nat.mul_le_mul ?_ ?_)
        · have := Call.le_longest (c := c) c.nq (b := i) hi
          unfold Call.m
          dsimp only [u]
          omega
        · have h := (H.prefix_mono hi le_rfl).2
          have he : c.k c.batch ≤ 65536 := H.selection.2.2.2.2
          unfold Call.n Call.nk
          omega
    calc
      c.work ≤ c.batch * (2 * u * 1024) := bound _ le_rfl
      _ = 2048 * c.tiles := by unfold Call.tiles; dsimp only [u]; ring
      _ ≤ 8192 := by have := H.selection.2.2.2.1; omega

theorem quota_bounds : 15 ≤ Call.quota c.work ∧ Call.quota c.work ≤ 1024 :=
  Call.quota_bounds H.work_bounds.1 H.work_bounds.2

theorem count_bounds (b : Nat) : 1 ≤ c.count b ∧ c.count b ≤ c.splits := by
  exact ⟨le_max_left _ _, max_le (le_trans (by decide : 1 ≤ 2) H.splits_bounds.1) (min_le_left _ _)⟩

/-- Both ends in 64-key blocks. Rounding to the common width cannot
strand an empty tail, even if the host had reserved all nine splits. -/
theorem cut {b : Nat} (hb : b < c.batch) :
    c.n b ≤ c.count b * c.width b (c.count b) ∧
    ∀ s < c.count b, s * c.width b (c.count b) < c.n b := by
  let t := Call.quota c.work
  let d := c.count b
  let w := c.width b d
  have hn : 0 < c.n b := by
    have := (H.lengths.2.2 b hb).2
    unfold Call.n Call.nk
    omega
  have ht : 15 ≤ t := H.quota_bounds.1
  have hd : 0 < d := (H.count_bounds b).1
  have cap : d ≤ 9 := (H.count_bounds b).2.trans H.splits_bounds.2
  have room : d ≤ (c.n b + t - 1) / t :=
    max_le ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega)) (min_le_right _ _)
  constructor
  · have cover : (c.n b + d - 1) < (w+1)*d :=
      (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    rw [Nat.succ_mul, Nat.mul_comm w d] at cover
    change c.n b ≤ d*w
    omega
  intro s hs
  have h : (s+1)*t ≤ c.n b + t - 1 :=
    (Nat.le_div_iff_mul_le (by omega : 0 < t)).mp (le_trans hs room)
  rw [Nat.succ_mul] at h
  have rem : s*(d-1) < c.n b :=
    lt_of_le_of_lt (Nat.mul_le_mul_left s (show d-1 ≤ t by omega)) (by omega)
  have ceil : d*w ≤ c.n b + (d-1) := by
    rw [Nat.mul_comm d w, show c.n b + (d-1) = c.n b + d - 1 by omega]
    exact Nat.div_mul_le_self _ _
  have strict : d*(s*w) < d*c.n b := calc
    d*(s*w) = s*(d*w) := by ac_rfl
    _ ≤ s*(c.n b+(d-1)) := Nat.mul_le_mul_left s ceil
    _ < (s+1)*c.n b := by rw [Nat.mul_add, Nat.succ_mul]; omega
    _ ≤ d*c.n b := Nat.mul_le_mul_right _ hs
  exact lt_of_not_ge fun bad => strict.not_ge (Nat.mul_le_mul_left _ bad)

/-- Every emitted piece is nonempty. Quotient by its padded width gives
the unique owner of each individual key, including the short last tile. -/
theorem partition {b : Nat} (hb : b < c.batch) :
    (∀ s < c.count b, (c.piece b (c.count b) s).Nonempty) ∧
    ∀ j < c.nk b, ∃! s, s < c.count b ∧ j ∈ c.piece b (c.count b) s := by
  let w := 64 * c.width b (c.count b)
  obtain ⟨cover,start⟩ := H.cut hb
  have full : c.nk b ≤ c.count b * w := by
    dsimp only [w]
    rw [Nat.mul_left_comm]
    unfold Call.n at cover
    omega
  have pos : 0 < w := by
    have := (H.lengths.2.2 b hb).2
    unfold Call.nk at full
    by_contra! bad
    rw [show w = 0 by omega, Nat.mul_zero] at full
    omega
  constructor
  · intro s hs
    refine ⟨s*w, Finset.mem_Ico.mpr ⟨le_rfl, lt_min ?_ ?_⟩⟩
    · specialize start s hs
      unfold Call.n at start
      dsimp only [w]
      rw [Nat.mul_left_comm]
      omega
    · change s*w < (s+1)*w
      rw [Nat.succ_mul]
      omega
  intro j hj
  refine ⟨j/w, ⟨(Nat.div_lt_iff_lt_mul pos).mpr (hj.trans_le full), ?_⟩, ?_⟩
  · exact Finset.mem_Ico.mpr ⟨Nat.div_mul_le_self _ _, lt_min hj
      ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _))⟩
  · intro s hs
    obtain ⟨low,high⟩ := Finset.mem_Ico.mp hs.2
    exact Nat.le_antisymm ((Nat.le_div_iff_mul_le pos).mpr low)
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr
        (high.trans_le (min_le_right _ _))))

/-- The host caps the grid by the SM count. Bound the prefix of tickets
twice, by the maximum used to select S and by the actual query sum. -/
theorem tickets_le_grid : c.tickets c.batch ≤ c.grid := by
  let u := (c.longest c.nq + 255) / 256
  have bound (i : Nat) (hi : i ≤ c.batch) :
      c.tickets i ≤ 16*c.splits*(i*u) ∧
      c.tickets i ≤ 16*c.splits*((c.q i + 255*i)/256) := by
    induction i with
    | zero => simp [Call.tickets]
    | succ i ih =>
      rw [Call.tickets_succ]
      obtain ⟨l,r⟩ := ih (by omega)
      have add := Nat.mul_le_mul_right ((c.nq i + 255) / 256)
        (Nat.mul_le_mul_left 16 (H.count_bounds i).2)
      constructor
      · refine (Nat.add_le_add l add).trans ?_
        rw [← Nat.mul_add, Nat.succ_mul i u]
        apply Nat.mul_le_mul_left
        have := Call.le_longest (c := c) c.nq (b := i) hi
        dsimp only [u]
        omega
      · refine (Nat.add_le_add r add).trans ?_
        rw [← Nat.mul_add]
        apply Nat.mul_le_mul_left
        have := (H.lengths.2.2 i hi).1
        unfold Call.nq
        omega
  obtain ⟨l,r⟩ := bound _ le_rfl
  refine le_min (l.trans ?_) r
  change 16*c.splits*c.tiles ≤ 148
  rw [Nat.mul_comm 16, Nat.mul_assoc]
  exact Nat.div_mul_le_self _ _

end Host
end Lachesis.FA4SplitContext
