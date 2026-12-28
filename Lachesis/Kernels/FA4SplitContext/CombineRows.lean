import Kernels.FA4SplitContext.Tile
import Kernels.FA4SplitContext.TileScan
import Proofs.Kit.Flow.Arith
import Proofs.Kit.Flow.Rules

/-! # The combine grid and the inverse used in Output.attention

For each request, the grid contains two blocks per query. Every active
block has exactly eight head/query pairs, even for an odd query count.
The transposed-log producer uses t%8 in place of the warp number t/32.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow

variable {c : Call} {p f a : Launched} {x b i h w : Nat}

/-- C74–76 select the contribution of each lane. -/
def contribution (c : Call) (i : Nat) :=
  if i < c.batch then 2 * c.nq i else 0

/-- The scan saturates at the end of the packed prefix array. -/
def endAt (c : Call) (i : Nat) := 2 * c.q (min (i+1) c.batch)

section
variable (H : Host c p f a)
include H

theorem grid :
    a.ℓ.grid.1 = 2*c.queries + 7*c.batch/8 ∧ a.ℓ.grid.1 ≤ 2051 := by
  rw [H.combine.1]
  have := H.queries_le
  have := H.batch_le
  dsimp only
  omega

theorem scan (hi : i < 32) :
    up 16 (up 8 (up 4 (up 2 (up 1 (contribution c))))) i = endAt c i := by
  refine scanFive (P := fun j => 2 * c.q (min j c.batch)) (v := contribution c) ?_ ?_ hi
  · simp [H.lengths.1]
  · intro j _
    dsimp only [contribution]
    by_cases hj : j < c.batch
    · rw [min_eq_left (show j+1 ≤ c.batch from hj), min_eq_left hj.le, if_pos hj]
      have := (H.lengths.2.2 j hj).1
      unfold Call.nq
      omega
    · rw [min_eq_right (show c.batch ≤ j+1 by omega), min_eq_right (le_of_not_gt hj), if_neg hj,
        Nat.add_zero]

/-- C97–111. The only possible iteration of the outer loop exits it. -/
theorem tail (hx : x < a.ℓ.grid.1) :
    endAt c 31 = 2*c.queries ∧ min 31 c.batch = c.batch ∧ x+1 < 2^31 := by
  have := (grid H).2
  have := H.batch_le
  unfold endAt Call.queries
  rw [min_eq_right (show c.batch ≤ 31+1 by omega)]
  exact ⟨rfl,by omega,by omega⟩

theorem request (hx : x < 2*c.queries) :
    ∃! b, b < c.batch ∧ 2*c.q b ≤ x ∧ x < 2*c.q (b+1) := by
  have aux (n : Nat) (hn : x < 2*c.q n) :
      ∃ b, b < n ∧ 2*c.q b ≤ x ∧ x < 2*c.q (b+1) := by
    induction n with
    | zero => rw [H.lengths.1] at hn; omega
    | succ n ih =>
      by_cases h : x < 2*c.q n
      · obtain ⟨b,hb,l,r⟩ := ih h
        exact ⟨b,by omega,l,r⟩
      exact ⟨n,by omega,le_of_not_gt h,hn⟩
  obtain ⟨b,hb,l,r⟩ := aux c.batch hx
  refine ⟨b,⟨hb,l,r⟩,?_⟩
  rintro j ⟨hj,lj,rj⟩
  rcases lt_trichotomy j b with h|h|h
  · have := (H.prefix_mono (show j+1 ≤ b from h) hb.le).1
    omega
  · exact h
  · have := (H.prefix_mono (show b+1 ≤ j from h) hj.le).1
    omega

/-- C162–171. For a live block, exactly lanes 0 to b-1 vote. The shuffle
of the previous end, or zero in the first interval, supplies the base. -/
theorem ballot (hb : b < c.batch) (lo : 2*c.q b ≤ x) (hi : x < 2*c.q (b+1))
    {ins : Offers} (votes : ∀ l : Fin 32, (ins l).any (·.arg != 0) = true ↔ endAt c l ≤ x) :
    voteOf .ballot ins = 2^b - 1 ∧ (AluOp.popc 32).apply [voteOf .ballot ins] = b ∧
    (if b = 0 then 0 else endAt c (b-1)) = 2*c.q b ∧
    contribution c b = 2*c.nq b := by
  have mask (l : Fin 32) : (ins l).any (·.arg != 0) = true ↔ l.val < b := by
    rw [votes, endAt]
    by_cases h : l.val < b
    · rw [min_eq_left (show l.val+1 ≤ c.batch by omega)]
      have := (H.prefix_mono (show l.val+1 ≤ b from h) hb.le).1
      omega
    · have := (H.prefix_mono (show b+1 ≤ min (l.val+1) c.batch by omega) (min_le_right _ _)).1
      omega
  obtain ⟨a',b'⟩ := vote_popc (hb.le.trans H.batch_le) mask
  refine ⟨a',b',?_,if_pos hb⟩
  split
  · next h => rw [h, H.lengths.1, Nat.mul_zero]
  · unfold endAt
    rw [show b-1+1 = b by omega, min_eq_left hb.le]

/-- C173–187. The quotient backing the column tile is zero, so C190
keeps the block and each warp is below the row-plane size at C201. -/
theorem block_span (hb : b < c.batch) (lo : 2*c.q b ≤ x) (hi : x < 2*c.q (b+1)) :
    let r := x - 2*c.q b
    r < 2*c.nq b ∧ r / (2*c.nq b) = 0 ∧
      8*r+7 < 16*c.nq b ∧ 16*c.nq b ≤ 16384 := by
  have small := (H.nq_bounds hb).2
  have lt : x - 2*c.q b < 2*c.nq b := by unfold Call.nq; omega
  exact ⟨lt,Nat.div_eq_of_lt lt,by omega,by omega⟩

/-- C213/245. Picking a warp in a block yields a legal head and query.
Re-encoding that pair recovers both the block and warp. -/
theorem decode (hb : b < c.batch) (lo : 2*c.q b ≤ x) (hi : x < 2*c.q (b+1)) (hw : w < 8) :
    let u := 8*(x-2*c.q b)+w
    let h := u/c.nq b
    let i := u%c.nq b
    h < 16 ∧ i < c.nq b ∧ c.q b+i < c.queries ∧
      2*c.q b + (h*c.nq b+i)/8 = x ∧ (h*c.nq b+i)%8 = w := by
  have pos := (H.nq_bounds hb).1
  have span := (block_span H hb lo hi).2.2.1
  have atEnd : c.q (b+1) ≤ c.queries := (H.prefix_mono hb le_rfl).1
  dsimp only
  have row := Nat.mod_lt (8*(x-2*c.q b)+w) pos
  rw [Nat.div_add_mod']
  refine ⟨(Nat.div_lt_iff_lt_mul pos).mpr (by omega),row,?_,by omega,by omega⟩
  unfold Call.nq at row ⊢
  omega

/-- The block named in Output.attention exists and its selected warp
decodes back to the requested pair, including the very last pair. -/
theorem encode (hb : b < c.batch) (hi : i < c.nq b) (hh : h < 16) :
    let x := 2*c.q b + (h*c.nq b+i)/8
    let w := (h*c.nq b+i)%8
    let u := 8*(x-2*c.q b)+w
    x < a.ℓ.grid.1 ∧ 2*c.q b ≤ x ∧ x < 2*c.q (b+1) ∧ w < 8 ∧
      u/c.nq b = h ∧ u%c.nq b = i := by
  have atEnd : c.q (b+1) ≤ c.queries := (H.prefix_mono hb le_rfl).1
  have gridEq := (grid H).1
  have pos := (H.nq_bounds hb).1
  have pair := Nat.mul_le_mul_right (c.nq b) (show h+1 ≤ 16 from hh)
  rw [Nat.succ_mul] at pair
  have := (H.lengths.2.2 b hb).1
  have end_ : c.q b + c.nq b = c.q (b+1) := by unfold Call.nq; omega
  dsimp only
  rw [Nat.add_sub_cancel_left, Nat.div_add_mod]
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  rw [Nat.add_comm (h*c.nq b) i, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hi, Nat.zero_add]
  exact ⟨rfl,rfl⟩

end

/-- C218–220 and C246–248. The model's signed division and multiply-back
give precisely the quotient and remainder used in decode. -/
theorem row_div {n u r t z : Nat} (hn : 0 < n) (nn : n ≤ 1024) (hu : u < 16*n)
    (div : (AluOp.div 32 true).gives [u,n] r) (mul : (AluOp.mulLo 32).gives [r,n] t)
    (sub : (AluOp.sub 32).gives [u,t] z) :
    r = u/n ∧ z = u%n := by
  have size := Nat.div_le_self u n
  have fit := Nat.div_mul_le_self u n
  rw [gives_apply (div_ok (w := 32) (y := n) (by omega))] at div
  change r = ofInt 32 ((toInt 32 u).tdiv (toInt 32 n)) at div
  rw [toInt_small (x := u) (by omega), toInt_small (x := n) (by omega),
    ← Int.ofNat_tdiv, ofInt_nat (by omega)] at div
  rw [gives_apply rfl, div, a_mul, Nat.mod_eq_of_lt (by omega)] at mul
  rw [gives_apply rfl, mul, a_sub_nat fit (by omega)] at sub
  have := Nat.div_add_mod' u n
  exact ⟨div, by omega⟩

end Lachesis.FA4SplitContext.Combine
