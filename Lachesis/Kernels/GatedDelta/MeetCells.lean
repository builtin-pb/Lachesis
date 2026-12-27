import Kernels.GatedDelta.Setup
import Proofs.Kit.Matrix.Cells

/-! # Cells of a Tensor Memory transfer

The row argument is relative to a warp's 32 lanes. The 16-row shapes
can start in either half. With the split shape, lanes 16 through 31 use
the extra column offset. The model's shape function supplies the order
of registers within a lane. -/

namespace Lachesis.GatedDelta
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k}
  {sh : TcShape} {n half row col j : Nat}

def tcAddr (t : Thread k) (row col : Nat) :=
  2^16 * (32 * (wp t % 4) + row) + col

def tcColumn (sh : TcShape) (lane j half : Nat) :=
  (sh.off lane j).2 + if sh = .s16x32bx2 ∧ 16 ≤ lane then half else 0

def tcCell (t : Thread k) (sh : TcShape) (half row col j : Nat) : Loc :=
  .cell t.1 (32 * (wp t % 4) + row + (sh.off (ln t) j).1) (col + tcColumn sh (ln t) j half)

def tcSpan (t : Thread k) (sh : TcShape) (n half row col : Nat) :=
  (List.range n).map (tcCell t sh half row col)

theorem tcSpan_at (t : Thread k) (sh : TcShape) (n half row col : Nat) (hj : j < n) :
    (tcSpan t sh n half row col)[j]? = some (tcCell t sh half row col j) := by
  rw [tcSpan,List.getElem?_map,List.getElem?_range hj,Option.map_some]

private theorem tcBounds {lane : Nat} (hl : lane < 32) (hj : j < n)
    (hr : row + (if sh = .s32x32b then 32 else 16) ≤ 32)
    (hc : col + (if sh = .s32x32b then n else if sh = .s16x32bx2 then n + half else 2*n) ≤ 512)
    (hd : n % 4 = 0) :
    row + (sh.off lane j).1 < 32 ∧ col + tcColumn sh lane j half < 512 := by
  cases sh <;> simp [tcColumn,TcShape.off] at hr hc ⊢ <;> (try split_ifs) <;> omega

theorem tcCells {addr off : Nat}
    (haddr : addr + off = tcAddr t row col)
    (hr : row + (if sh = .s32x32b then 32 else 16) ≤ 32)
    (hc : col + (if sh = .s32x32b then n else if sh = .s16x32bx2 then n + half else 2*n) ≤ 512)
    (hd : n % 4 = 0) :
    (env k d t).tcCells sh false n (tmemAt addr 0 off) half = some (tcSpan t sh n half row col) := by
  have ea : tmemAt addr 0 off = tcAddr t row col := by
    unfold tmemAt tcAddr
    unfold tcAddr at haddr
    split_ifs at hr hc <;> omega
  rw [ea]
  simp only [Env.tcCells, Bool.false_eq_true, ↓reduceIte, List.range_one, List.map_cons,
    List.map_nil, one_mul, add_zero, ← List.map_eq_flatMap, List.mapM_map]
  apply mapM_some
  intro j hj
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨r,c⟩ := tcBounds hl (List.mem_range.mp hj) hr hc hd
  have hi : 32 * (wp t % 4) + row + (sh.off (ln t) j).1 < 128 := by omega
  have at_ := locate_tmemAt k d t.1 t.2 hi c
  have addr := (tmemAt_parts hi c).1
  have group : (32 * (wp t % 4) + row + (sh.off (ln t) j).1) / 32 =
      (env k d t).tid % wgThreads / 32 := by
    change _ = t.2.val % 128 / 32
    unfold wp
    omega
  change (if tmemLane (tmemAt (tcAddr t row col) (sh.off (ln t) j).1 (tcColumn sh (ln t) j half)) / 32 =
    (env k d t).tid % wgThreads / 32 then _ else none) = _
  rw [tmemLane,tcAddr,addr,ite_eq_left group]
  exact at_

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.tcCells
