import Kernels.FA4SplitContext.CorrStartSlab
import Kernels.FA4SplitContext.CorrRestSlab

/-! # All 128 cells of one accumulator, up to and including the fence -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
variable {S : Launches} {t : S.Thread} {b : Regs} {f m n : Nat}
  {tail : List (Entry (Option Nat × Loc))}
  (ht : t.1.val = 1) (text : OfText (S.prog.env t) forward.line 5309 0)

def sweep (e : Env Reg (Option Nat × Loc)) (x tid u f : Nat) (v : Nat → Nat → Nat) :=
  let work := fun j => slab e x tid u j f (v j)
  let w := 3790+232*u
  fenceAt (3580+232*u) .tcAfter ::
    (work 0 ++ work 1 ++ work 2 ++ work 3 ++ work 4 ++ work 5 ++ work 6 ++ work 7 ++
       [tensorWait e w false,tensorWait e (w+1) true,fenceAt (w+2) .tcBefore])

include ht text in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem all_slabs (u : Nat) (stage : u = 0 ∨ u = 1)
    (low : Below 3203 b) (v : Nat → Nat → Nat) (fit : ∀ i < 8, ∀ j < 16, v i j < 2^32)
    (next : Walk (S.prog.env t) n (3793+232*u) (m+18) b tail) :
    Walk (S.prog.env t) (n+213) (3580+232*u) m (active t.2.2.val u f b)
      (sweep (S.prog.env t) t.2.1.val t.2.2.val u f v ++ tail) := by
  simp only [sweep,List.cons_append,List.append_assoc,List.nil_append]
  let k := u
  have good : k = 0 ∨ k = 1 := stage
  rcases stage with rfl|rfl
  all_goals
    refine plain_fence text rfl rfl ?_
    refine start_slab ht text low (fit 0 (by decide)) k good ?_
    refine later_slab ht text low (fit 1 (by decide)) k 1 good (by decide) (by decide) ?_
    refine later_slab ht text low (fit 2 (by decide)) k 2 good (by decide) (by decide) ?_
    refine later_slab ht text low (fit 3 (by decide)) k 3 good (by decide) (by decide) ?_
    refine later_slab ht text low (fit 4 (by decide)) k 4 good (by decide) (by decide) ?_
    refine later_slab ht text low (fit 5 (by decide)) k 5 good (by decide) (by decide) ?_
    refine later_slab ht text low (fit 6 (by decide)) k 6 good (by decide) (by decide) ?_
    refine later_slab ht text low (fit 7 (by decide)) k 7 good (by decide) (by decide) ?_
    refine tcWait text rfl rfl ?_
    refine tcWait text rfl rfl ?_
    refine plain_fence text rfl rfl ?_
    exact trim 10 low rfl rfl next

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.all_slabs
