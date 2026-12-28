import Kernels.FA4SplitContext.CombineDistribution
import Kernels.FA4SplitContext.CombineBudget

/-! # The common mass and numerator of the actual forward publications -/

namespace Lachesis.FA4SplitContext.Combine
set_option maxRecDepth 4096
open Front Finset
open FA4Causal (value)
open Lachesis.Float (f32)
local notation "v[" x "]" => value f32 x
variable {c : Call} {p f a : Launched} {b : Nat} {κ B Z M : ℝ} {R : Replies}
    {X : Nat → Nat} {P V : Nat → ℝ}

/-- The scaled probability, absolute mean and signed mean of every split
use precisely the host partition, including the last short interval. -/
def Pieces (c : Call) (b : Nat) (R : Replies) (X : Nat → Nat)
    (P V : Nat → ℝ) (B κ M Z : ℝ) :=
  ∀ s < c.count b, Error.Piece B κ M Z
    (∑ j ∈ c.piece b (c.count b) s, P j)
    (∑ j ∈ c.piece b (c.count b) s, P j * |V j|)
    (∑ j ∈ c.piece b (c.count b) s, P j * V j) (R.padded (c.count b) s) (X s)

theorem Pieces.logs (h : Pieces c b R X P V B κ M Z) (H : Host c p f a) :
    Logs R (c.count b) κ :=
  ⟨(H.count_bounds b).1,(H.count_bounds b).2.trans H.splits_bounds.2,
    fun s hs => ⟨(h s hs).log_fin,(h s hs).log_bound⟩⟩

theorem Pieces.mass (h : Pieces c b R X P V B κ M Z) (H : Host c p f a) (hb : b < c.batch)
    (one : ∑ j ∈ range (c.nk b), P j = 1) (hk : 0 ≤ κ) :
    |(∑ s ∈ range (c.count b), restored R (c.count b) Z s) - 1| ≤ Error.mass B κ := by
  have norm := (H.sum_pieces hb P).trans one
  rw [←norm,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun s hs => (h s (mem_range.mp hs)).mass)).trans ?_)
  rw [←mul_sum,norm,Error.mass]
  linarith only [hk]

theorem Pieces.forward (h : Pieces c b R X P V B κ M Z) (H : Host c p f a)
    (hb : b < c.batch) (pos : 0 < Z) (p0 : ∀ j, 0 ≤ P j)
    (one : ∑ j ∈ range (c.nk b), P j = 1) :
    let Y := ∑ s ∈ range (c.count b), v[X s]*restored R (c.count b) Z s
    let Q := ∑ s ∈ range (c.count b), |v[X s]| *restored R (c.count b) Z s
    let O := ∑ j ∈ range (c.nk b), P j*V j
    let A := ∑ j ∈ range (c.nk b), P j*|V j|
    let E := (65536+3600+46*B+104*κ)/2^24*A + 2.6*B/2^24*M
    |Y-O| ≤ E ∧ Q ≤ A + E := by
  intro Y Q O A E
  let D := c.piece b (c.count b)
  let cost := fun s => (65536+3600+46*B+104*κ)/2^24 * (∑ j ∈ D s, P j * |V j|) +
    2.6*B/2^24*M * (∑ j ∈ D s, P j)
  have exactCost : ∑ s ∈ range (c.count b), cost s = E := by
    unfold cost D E A
    rw [sum_add_distrib,←mul_sum,←mul_sum,H.sum_pieces hb,H.sum_pieces hb,one,mul_one]
  constructor
  · unfold Y O
    rw [←H.sum_pieces hb,←sum_sub_distrib,←exactCost]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => (h s (mem_range.mp hs)).numerator)
  unfold Q A
  rw [←H.sum_pieces hb,←exactCost,←sum_add_distrib]
  apply sum_le_sum
  intro s hs
  have le : |v[X s]*restored R (c.count b) Z s - ∑ j ∈ D s, P j*V j| ≤ cost s :=
    (h s (mem_range.mp hs)).numerator
  have dev := abs_sub_abs_le_abs_sub (v[X s]*restored R (c.count b) Z s) (∑ j ∈ D s, P j*V j)
  rw [abs_mul,abs_of_pos (by unfold restored; positivity : 0 < restored R (c.count b) Z s)] at dev
  have bound : |∑ j ∈ D s, P j*V j| ≤ ∑ j ∈ D s, P j*|V j| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul,abs_of_nonneg (p0 j)]
  linarith only [le,dev,bound]

end Lachesis.FA4SplitContext.Combine
