import Kernels.FA4SplitContext.Tile
import Proofs.Kit.Flow.Arith

/-! # The five butterfly pairs at P121–130

In layer k the lane holds the sum for the aligned group of size 2^k
containing it. Only up to four of the 32 lanes contribute anything. -/

namespace Lachesis.FA4SplitContext.Call
open Flow Front
variable {c : FA4SplitContext.Call} {p f a : Launched}

/-- The partial sum already held after k of the five additions. -/
def subtotal (c : FA4SplitContext.Call) (k l : Nat) :=
  ∑ b ∈ Finset.range c.batch, if b / 2^k = l / 2^k then c.m b * c.n b else 0

theorem subtotal_le (k l : Nat) : c.subtotal k l ≤ c.work := by
  rw [work, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_le_sum fun b _ => ?_
  split <;> omega

theorem subtotal_zero (c : FA4SplitContext.Call) (l : Nat) :
    c.subtotal 0 l = if l < c.batch then c.m l * c.n l else 0 := by
  simp [subtotal]

private theorem source : ∀ k < 5, ∀ l < 32, shflSrc .bfly l (2^k) 31 = (l ^^^ 2^k,true) ∧
    (l ^^^ 2^k) < 32 := by decide +kernel

theorem partner {k l : Nat} (hk : k < 5) (hl : l < 32) :
    shflSrc .bfly l (2^k) 31 = (l ^^^ 2^k,true) ∧ (l ^^^ 2^k) < 32 := source k hk l hl

private theorem groups : ∀ k < 5, ∀ l < 32, ∀ b < 4,
    ((b / 2^(k+1) = l / 2^(k+1)) ↔ b / 2^k = l / 2^k ∨ b / 2^k = (l ^^^ 2^k) / 2^k) ∧
      (b / 2^k = l / 2^k → b / 2^k ≠ (l ^^^ 2^k) / 2^k) := by decide +kernel

theorem subtotal_add (H : Host c p f a) {k l : Nat} (hk : k < 5) (hl : l < 32) :
    c.subtotal k l + c.subtotal k (l ^^^ 2^k) = c.subtotal (k+1) l := by
  unfold subtotal
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  have h := groups k hk l hl b ((Finset.mem_range.mp hb).trans_le H.batch_le)
  split_ifs <;> first | omega | tauto

theorem subtotal_done (H : Host c p f a) {l : Nat} (hl : l < 32) : c.subtotal 5 l = c.work := by
  rw [work, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun b hb => ?_
  have := (Finset.mem_range.mp hb).trans_le H.batch_le
  exact if_pos (by omega)

theorem subtotal_small (H : Host c p f a) (k l : Nat) : c.subtotal k l < 2^32 :=
  (subtotal_le k l).trans_lt (H.work_bounds.2.trans_lt (by decide))

/-- The actual input to the first shuffle, including the zeroed lanes. -/
theorem first_product (H : Host c p f a) {l r s : Nat}
    (hm : l < c.batch → r = c.m l) (hn : l < c.batch → s = c.n l) :
    AluOp.apply (.mulLo 32)
      [AluOp.apply .selp [s,0,ind (l < c.batch)], AluOp.apply .selp [r,0,ind (l < c.batch)]] =
    c.subtotal 0 l := by
  rw [a_mul, a_sel_ind, a_sel_ind, Nat.mul_comm]
  suffices (if l < c.batch then r else 0) * (if l < c.batch then s else 0) = c.subtotal 0 l by
    rw [this, Nat.mod_eq_of_lt (subtotal_small H _ _)]
  rw [subtotal_zero]
  split <;> simp_all

/-- The partner word is offered modulo 2^32. Both that truncation and
the addition's are exact. P122 alone uses the opposite operand order. -/
theorem butterfly (H : Host c p f a) {k l : Nat} (hk : k < 5) (hl : l < 32) :
    let x := c.subtotal k l
    let y := c.subtotal k (l ^^^ 2^k) % 2^32
    AluOp.apply (.add 32) [x,y] = c.subtotal (k+1) l ∧
    AluOp.apply (.add 32) [y,x] = c.subtotal (k+1) l := by
  dsimp only
  rw [Nat.mod_eq_of_lt (subtotal_small H _ _), a_add, a_add, Nat.add_comm _ (c.subtotal k l),
    subtotal_add H hk hl, Nat.mod_eq_of_lt (subtotal_small H _ _)]
  exact ⟨rfl,rfl⟩

end Lachesis.FA4SplitContext.Call
