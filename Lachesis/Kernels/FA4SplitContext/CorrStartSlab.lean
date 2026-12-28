import Kernels.FA4SplitContext.CorrSlab

/-! # First load, factor pack and product of sixteen cells in each stage -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
variable {S : Launches} {t : S.Thread} {b : Regs} {f m n : Nat}
  {tail : List (Entry (Option Nat × Loc))} {v : Nat → Nat}
  (ht : t.1.val = 1) (text : OfText (S.prog.env t) forward.line 5309 0)
  (low : Below 3203 b) (fit : ∀ j < 16, v j < 2^32)
include ht text low fit

set_option maxRecDepth 24576 in
set_option maxHeartbeats 1900000 in
theorem start_slab (u : Nat) (stage : u = 0 ∨ u = 1)
    (next : Walk (S.prog.env t) n (3608+232*u) (m+2) (steady t.2.2.val u f b) tail) :
    Walk (S.prog.env t) (n+27) (3581+232*u) m (active t.2.2.val u f b)
      (slab (S.prog.env t) t.2.1.val t.2.2.val u 0 f v ++ tail) := by
  have room : column u 0 + 16 ≤ 512 := by unfold column; omega
  have slots := tensorCells ht room
  have small := addr_fits (tid:=t.2.2.val) (a:=column u 0) (by omega)
  have live := active_keeps t.2.2.val f stage low
  rcases stage with rfl|rfl
  all_goals
    simp only [slab,List.cons_append,List.nil_append]
    refine tcLd text v rfl rfl rfl small slots fit ?_
    iterate 9 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine Go.any text rfl rfl rfl rfl (mulTotal _) fun z0 p0 => ?_
    refine Go.any text rfl rfl rfl rfl (mulTotal _) fun z1 p1 => ?_
    refine Go.any text rfl rfl rfl rfl (mulTotal _) fun z2 p2 => ?_
    refine Go.any text rfl rfl rfl rfl (mulTotal _) fun z3 p3 => ?_
    refine Go.any text rfl rfl rfl rfl (mulTotal _) fun z4 p4 => ?_
    refine Go.any text rfl rfl rfl rfl (mulTotal _) fun z5 p5 => ?_
    refine Go.any text rfl rfl rfl rfl (mulTotal _) fun z6 p6 => ?_
    refine Go.any text rfl rfl rfl rfl (mulTotal _) fun z7 p7 => ?_
    iterate 8 refine Go.unpack text rfl rfl rfl ?_
    refine rescale_store text rfl rfl rfl small slots p0 p1 p2 p3 p4 p5 p6 p7 rfl ?_
    exact trimOne 49 live rfl rfl rfl next

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.start_slab
