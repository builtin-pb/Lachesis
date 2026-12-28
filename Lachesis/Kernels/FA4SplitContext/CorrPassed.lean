import Kernels.FA4SplitContext.CorrActual

/-! # The exact predicate of every row store -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Rows

private theorem small64 {x : Nat} (h : x ≤ 1024) : toInt 64 x = x := by
  unfold toInt
  rw [Nat.mod_eq_of_lt (by omega),if_pos (by omega)]

private theorem mx {x y : Nat} (hx : x ≤ 1024) (hy : y ≤ 1024) :
    (AluOp.max 64 true).apply [x,y] = max x y := by
  change (if decide (toInt 64 x < toInt 64 y) then y % 2^64 else x%2^64) = _
  rw [small64 hx,small64 hy,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  simp only [decide_eq_true_eq]
  split
  · exact (max_eq_right (by omega : x ≤ y)).symm
  · exact (max_eq_left (by omega : y ≤ x)).symm

private theorem mn {x : Nat} (hx : x ≤ 1024) :
    (AluOp.min 64 true).apply [x,128] = min x 128 := by
  change (if decide (toInt 64 128 < toInt 64 x) then 128 % 2^64 else x%2^64) = _
  rw [small64 (by decide),small64 hx,Nat.mod_eq_of_lt (by decide),Nat.mod_eq_of_lt (by omega)]
  simp only [decide_eq_true_eq]
  split
  · exact (min_eq_right (by omega : 128 ≤ x)).symm
  · exact (min_eq_left (by omega : x ≤ 128)).symm

theorem clamp_count {x u : Nat} (hx : x ≤ 1024) (hu : u<2) :
    clip (128*u) x = min (x-128*u) 128 := by
  interval_cases u
  · change cap x = min x 128
    rw [cap,mx hx (by decide),Nat.max_zero,mn hx]
  change capNext x = min (x-128) 128
  rw [capNext,a_min (show raised x < 2^64 from Nat.mod_lt _ (by decide)) (by decide)]
  rw [raised,mx hx (by decide)]
  omega

namespace Block
variable {c : FA4SplitContext.Call} (B : Block c) {p f a : Launched}

def row (tid u j : Nat) := 256*B.m + 128*u + 16*j + bank tid
abbrev has (tid u j : Nat) := B.row tid u j < c.nq B.b

variable (H : Host c p f a)
include H

theorem take_eq {u : Nat} (hu : u<2) :
    B.rows.take (128*u) = B.actual u := by
  have len := (H.nq_bounds B.hb).2
  rw [Rows.take,allowance,if_pos (B.sign_ok H),B.count_eq H,clamp_count (by omega) hu]
  rfl

theorem skip {tid u j : Nat} (hu : u<2) (hj : j<8) :
    (AluOp.setp .lt 32 true).apply [B.rows.rest tid (128*u),16*j+1] = ind (¬ B.has tid u j) := by
  have take : B.rows.rest tid (128*u) = ofInt 32 ((B.actual u : Int)-↑(bank tid)) := by
    change ofInt 32 ((B.rows.take (128*u) : Int)-↑(bank tid)) = _
    rw [B.take_eq H hu]
  have val : toInt 32 (ofInt 32 ((B.actual u : Int)-↑(bank tid))) = (B.actual u : Int)-↑(bank tid) := by
    have h : B.actual u ≤ 128 := min_le_right _ _
    have b : bank tid < 16 := by unfold bank; omega
    unfold toInt ofInt
    split <;> omega
  rw [a_lts,take,val,toInt_small (by omega)]
  have b : bank tid < 16 := by unfold bank; omega
  unfold actual has row ind
  split <;> split <;> omega

end Block
end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.skip
