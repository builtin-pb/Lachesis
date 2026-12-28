import Kernels.FA4SplitContext.Partition

/-! # The forward grid

The host counts pairs of 128-row stages for the grid, while prepare
counts individual stages. The inclusive scan in forward uses pairs.
A ticket picks a request, a head, an actual split and one pair.
-/

namespace Lachesis.FA4SplitContext
open Front

variable {c : Call} {p f a : Launched} {b i h s x : Nat}

namespace Call

/-- Number of pairs of stages visited by one head and one split. -/
def pairs (c : Call) (b : Nat) := (c.nq b + 255) / 256

theorem grid_le (c : Call) : c.grid ≤ 148 := min_le_left _ _

theorem tickets_mono (c : Call) : Monotone c.tickets :=
  monotone_nat_of_le_succ fun b => by rw [tickets_succ]; exact Nat.le_add_right _ _

/-- Exactly one interval contains each active ticket, regardless of how
large the successive intervals are. -/
theorem request_of_ticket (hx : x < c.tickets i) :
    ∃! b, b < i ∧ c.tickets b ≤ x ∧ x < c.tickets (b+1) := by
  have find : ∃ b, b < i ∧ c.tickets b ≤ x ∧ x < c.tickets (b+1) := by
    induction i with
    | zero => simp [tickets] at hx
    | succ i ih =>
      by_cases hi : x < c.tickets i
      · obtain ⟨b,hb,lo,up⟩ := ih hi
        exact ⟨b,Nat.lt_succ_of_lt hb,lo,up⟩
      · exact ⟨i, Nat.lt_succ_self _, le_of_not_gt hi, hx⟩
  obtain ⟨b,hb,lo,hi⟩ := find
  refine ⟨b,⟨hb,lo,hi⟩,?_⟩
  rintro j ⟨-,lj,hj⟩
  rcases lt_trichotomy j b with jb | eq | bj
  · exact absurd ((c.tickets_mono jb).trans lo) hj.not_ge
  · exact eq
  · exact absurd ((c.tickets_mono bj).trans lj) hi.not_ge

end Call

namespace Host
variable (H : Host c p f a)
include H

theorem batch_le : c.batch ≤ 4 := by
  have q := H.selection.2.1
  exact (Nat.le_mul_of_pos_right c.batch
    (show 0 < (c.longest c.nq + 255) / 256 by omega)).trans H.selection.2.2.2.1

theorem queries_le : c.queries ≤ 1024 := by
  let n := c.longest c.nq
  have bound (j : Nat) (hj : j ≤ c.batch) : c.q j ≤ j * n := by
    induction j with
    | zero => simp [H.lengths.1]
    | succ j ih =>
      have prev := ih (by omega)
      have next : c.q (j+1) - c.q j ≤ n := Call.le_longest (c := c) c.nq (b := j) hj
      rw [Nat.succ_mul]
      omega
  calc
    c.queries ≤ c.batch * n := bound _ le_rfl
    _ ≤ c.batch * (((n + 255) / 256) * 256) := Nat.mul_le_mul_left _ (by omega)
    _ = c.tiles * 256 := (Nat.mul_assoc _ _ _).symm
    _ ≤ 1024 := by have := H.selection.2.2.2.1; omega

theorem nq_bounds (hb : b < c.batch) : 0 < c.nq b ∧ c.nq b ≤ 1024 :=
  ⟨Nat.sub_pos_of_lt (H.lengths.2.2 b hb).1,
    (Nat.sub_le _ _).trans ((H.prefix_mono hb le_rfl).1.trans H.queries_le)⟩

theorem nk_bounds (hb : b < c.batch) : 0 < c.nk b ∧ c.nk b ≤ 65536 :=
  ⟨Nat.sub_pos_of_lt (H.lengths.2.2 b hb).2,
    (Nat.sub_le _ _).trans ((H.prefix_mono hb le_rfl).2.trans H.selection.2.2.2.2)⟩

theorem pairs_bounds (hb : b < c.batch) : 0 < c.pairs b ∧ c.pairs b ≤ 4 := by
  obtain ⟨lo,hi⟩ := H.nq_bounds hb
  unfold Call.pairs
  omega

theorem tickets_le (hi : i ≤ c.batch) : c.tickets i ≤ 148 :=
  (c.tickets_mono hi).trans (H.tickets_le_grid.trans c.grid_le)

/-- F402–419. The natural-division equations invert the linearization.
The high terms are the head and split, the remainder the tile index. -/
theorem decode_owner (hb : b < c.batch) (hi : i < c.nq b)
    (hh : h < 16) (hs : s < c.count b) :
    let x := c.owner b i h s
    let r := x - c.tickets b
    let z := r / c.pairs b
    c.tickets b ≤ x ∧ x < c.tickets (b+1) ∧
    r % c.pairs b = i / 256 ∧ z / c.count b = h ∧ z % c.count b = s := by
  have hp := (H.pairs_bounds hb).1
  have hd := (H.count_bounds b).1
  have hi' : i / 256 < c.pairs b := by unfold Call.pairs; omega
  have hz : h * c.count b + s < 16 * c.count b := calc
    _ < (h+1) * c.count b := by rw [Nat.succ_mul]; omega
    _ ≤ 16 * c.count b := Nat.mul_le_mul_right _ hh
  let z := h * c.count b + s
  have hr : c.owner b i h s - c.tickets b = i / 256 + z * c.pairs b := by
    change c.tickets b + z * c.pairs b + i / 256 - c.tickets b = _
    omega
  refine ⟨?_,?_,?_⟩
  · unfold Call.owner; omega
  · rw [Call.tickets_succ]
    change c.tickets b + z * c.pairs b + i / 256 < c.tickets b + 16 * c.count b * c.pairs b
    have m := Nat.mul_le_mul_right (c.pairs b) (show z+1 ≤ 16*c.count b from hz)
    rw [Nat.succ_mul] at m
    omega
  · rw [hr, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi', Nat.add_mul_div_right _ _ hp,
      Nat.div_eq_of_lt hi', Nat.zero_add, show z = s + h * c.count b by dsimp [z]; omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs, Nat.add_mul_div_right _ _ hd,
      Nat.div_eq_of_lt hs, Nat.zero_add]
    exact ⟨rfl,rfl,rfl⟩

theorem owner_lt_grid (hb : b < c.batch) (hi : i < c.nq b)
    (hh : h < 16) (hs : s < c.count b) : c.owner b i h s < c.grid :=
  (H.decode_owner hb hi hh hs).2.1.trans_le ((c.tickets_mono hb).trans H.tickets_le_grid)

/-- Every active CTA has a nonempty first stage. Starting at row 256m
gives back the originating CTA, including a short last pair. -/
theorem ticket_owner (hb : b < c.batch) (lo : c.tickets b ≤ x) (hi : x < c.tickets (b+1)) :
    let r := x - c.tickets b
    let m := r % c.pairs b
    let z := r / c.pairs b
    let h := z / c.count b
    let s := z % c.count b
    256*m < c.nq b ∧ h < 16 ∧ s < c.count b ∧ c.owner b (256*m) h s = x := by
  let r := x - c.tickets b
  let m := r % c.pairs b
  let z := r / c.pairs b
  have hp := (H.pairs_bounds hb).1
  have hd := (H.count_bounds b).1
  have hm : m < c.pairs b := Nat.mod_lt _ hp
  have hz : z < 16 * c.count b := by
    rw [Call.tickets_succ] at hi
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    unfold Call.pairs
    dsimp only [r]
    omega
  refine ⟨?_, (Nat.div_lt_iff_lt_mul hd).mpr hz, Nat.mod_lt _ hd, ?_⟩
  · change 256*m < c.nq b
    unfold Call.pairs at hm
    omega
  · change c.tickets b + (z / c.count b * c.count b + z % c.count b) * c.pairs b +
      256*m/256 = x
    rw [Nat.div_add_mod', Nat.mul_div_cancel_left _ (by decide : 0 < 256), Nat.add_assoc]
    change c.tickets b + (r / c.pairs b * c.pairs b + r % c.pairs b) = x
    rw [Nat.div_add_mod']
    exact Nat.add_sub_of_le lo

/-- F642–712. Even the first value of the counter is beyond the last
ticket once the grid width is added. Values from the first T increments
fit a signed word, including the follow-up increment at F706. -/
theorem no_next_ticket {j : Nat} (hj : j < c.tickets c.batch) :
    c.tickets c.batch ≤ j + c.grid ∧ j + c.grid + 1 ≤ 296 ∧
    ∀ b < c.batch, min (b+31) c.batch = c.batch := by
  have := H.batch_le
  have := H.tickets_le_grid
  have := c.grid_le
  exact ⟨by omega, by omega, fun _ _ => by omega⟩

end Host

end Lachesis.FA4SplitContext
