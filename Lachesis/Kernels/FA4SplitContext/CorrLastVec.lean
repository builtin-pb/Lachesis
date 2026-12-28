import Kernels.FA4SplitContext.CorrRegisters

/-! # Last eight products before the tensor load wait -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
variable {S : Launches} {t : S.Thread} {p f a : Launched} {c : FA4SplitContext.Call}
  {m n u keys q pre y : Nat} {tail : List (Entry (Option Nat × Loc))} {b : Regs} {F : Final}
  (H : History c S p f a) (ht : t.1.val = 1)
  (stage : u=0 ∨ u=1) (low : Below (cut u) b)
  (div : F.recip y)
include H ht stage low div

set_option maxRecDepth 24576 in
set_option maxHeartbeats 2200000 in
theorem last_vec
    (next : Walk (S.prog.env t) n (done u) (m+1)
      (late u q pre ++ carry u t.2.2.val keys q pre b) tail) :
    Walk (S.prog.env t) (n+(24-2*u)) (onDeck u 15) m
      (work t.2.2.val u 15 y ++ carry u t.2.2.val keys q pre b)
      (transfer (S.prog.env t) t.2.1.val t.2.2.val u 15 F ++ tail) := by
  have code := Tile.text H ht
  let k := u
  have hu : k < 2 := by unfold k; omega
  have small : 15 < 16 := by decide
  have size := cell_bound hu small
  have addr := addr_fits (tid:=t.2.2.val) (a:=cellStart k 15) (by omega)
  have mem := tensorCells ht size
  have live := carry_low (tid:=t.2.2.val) (keys:=keys) (q:=q) (pre:=pre) stage low
  simp only [transfer,List.cons_append,List.nil_append]
  rcases stage with rfl|rfl
  all_goals
    iterate 5 refine Go.alu code rfl rfl rfl rfl rfl rfl ?_
    refine Go.past code rfl rfl rfl rfl ?_
    refine Go.alu code rfl rfl rfl rfl rfl (cell_addr (tid:=t.2.2.val) hu small) ?_
    refine tcLd code (F.accum 15) rfl rfl rfl addr mem (F.small 15 small) ?_
    iterate 4 refine Go.alu code rfl rfl rfl rfl rfl rfl ?_
    refine Go.any code rfl rfl rfl rfl (mulTotal _) fun z0 p0 => ?_
    refine Go.any code rfl rfl rfl rfl (mulTotal _) fun z1 p1 => ?_
    refine Go.any code rfl rfl rfl rfl (mulTotal _) fun z2 p2 => ?_
    refine Go.any code rfl rfl rfl rfl (mulTotal _) fun z3 p3 => ?_
    try iterate 2 refine Go.alu code rfl rfl rfl rfl rfl rfl ?_
    iterate 2 refine Go.unpack code rfl rfl rfl ?_
    refine emit H ht hu div 15 0 (by decide) rfl rfl rfl rfl p0 p1 rfl ?_

    iterate 2 refine Go.unpack code rfl rfl rfl ?_
    refine emit H ht hu div 15 1 (by decide) rfl rfl rfl rfl p2 p3 rfl ?_
    refine trimMany (32-2*k+(work t.2.2.val k 15 y).length) live rfl rfl ?_ next
    repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.last_vec
