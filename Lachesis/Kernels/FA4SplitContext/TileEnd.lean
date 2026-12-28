import Kernels.FA4SplitContext.TileVisits
import Proofs.Kit.Flow.Arith

/-! # Taking the terminal path in W15

P returns one count per request. F reconstructs the ticket interval and
its end using the same five steps for both the initial and suffix scans.
The suffix scan takes a nonzero offset and a new ticket from the counter.
-/

namespace Lachesis.FA4SplitContext
open Front Flow

variable {c : Call} {p f a : Launched} {i start x : Nat}
variable (H : Host c p f a)

private theorem up_le (n i : Nat) (v : Nat → Nat) : v i ≤ up n v i := Nat.le_add_left _ _

include H

/-- Every summand and partial sum fits without truncation. -/
theorem Host.scan_bounds (hs : start ≤ c.batch) (hi : i < 32) :
    let v := c.contribution start
    let v1 := up 1 v
    let v2 := up 2 v1
    let v4 := up 4 v2
    let v8 := up 8 v4
    let v16 := up 16 v8
    v i ≤ 9 ∧ v1 i ≤ 9 ∧ v2 i ≤ 9 ∧ v4 i ≤ 9 ∧ v8 i ≤ 9 ∧ v16 i ≤ 9 := by
  have a := (H.scan_end hs hi).2
  have b := (up_le 16 _ _).trans a
  have d := (up_le 8 _ _).trans b
  have e := (up_le 4 _ _).trans d
  have f := (up_le 2 _ _).trans e
  exact ⟨(up_le 1 _ _).trans f,f,e,d,b,a⟩

/-- F701–712 and F770–779. If x is already outside the active set,
the branch to the ballot is not taken. One advance by 31 suffices.
The same comparison applies to idle CTAs at F306–319. -/
theorem Host.terminal (hs : start < c.batch)
    (last : c.tickets c.batch ≤ x) (size : x+1 ≤ 296) :
    let v := c.contribution start
    let scan := up 16 (up 8 (up 4 (up 2 (up 1 v)))) 31
    let B := c.batch
    AluOp.apply (.madLo 32) [scan,16,c.tickets start] = c.tickets B ∧
    AluOp.apply (.setp .gt 32 true) [c.tickets B,x] = 0 ∧
    AluOp.apply (.add 32) [x,1] = x+1 ∧
    AluOp.apply (.add 32) [start,31] = start+31 ∧
    AluOp.apply (.setp .ge 32 true) [start+31,B] = 1 ∧
    AluOp.apply (.min 32 true) [start+31,B] = B ∧
    AluOp.apply (.setp .le 32 true) [x+1,x] = 0 ∧
    AluOp.apply (.setp .ge 32 true) [B,B] = 1 ∧
    AluOp.apply (.setp .lt 32 true) [B,B] = 0 := by
  have b := H.batch_le
  have e := H.tickets_le le_rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [a_mad,H.scan_total hs.le,Nat.mod_eq_of_lt (by omega)]
  · rw [a_gts,toInt_small (x := c.tickets c.batch) (by omega),toInt_small (by omega),
      ind_zero (by omega)]
  · rw [a_add,Nat.mod_eq_of_lt (by omega)]
  · rw [a_add,Nat.mod_eq_of_lt (by omega)]
  · rw [a_ges,toInt_small (x := start+31) (by omega),toInt_small (by omega),ind_one (by omega)]
  · rw [min32 true (by omega) (by omega),min_eq_right (by omega)]
  · simp only [setp_s32 (hx := show x+1 < 2^31 by omega) (hy := show x < 2^31 by omega),
      Cmp.test,decide_eq_true_eq]
    split <;> omega
  · rw [a_ges,ind_one le_rfl]
  · rw [a_lts,ind_zero (lt_irrefl _)]

omit H in
/-- F831–833. With p622 false, the packed split word is zero,
regardless of this lane's count. -/
theorem end_split (d : Nat) :
    let r909 := AluOp.apply (.shl 32) [d,16]
    let r910 := AluOp.apply .selp [r909,0,0]
    AluOp.apply (.or 32) [r910,0] = 0 := by
  dsimp only
  rw [a_sel,if_pos rfl]
  rfl

end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.Host.terminal
