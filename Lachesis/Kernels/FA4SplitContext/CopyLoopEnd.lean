import Kernels.FA4SplitContext.CopyLoopV

/-! # A fresh pair on every backedge -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare
variable {L : Type} {e : Env Reg L} {c : FA4SplitContext.Call}
  {tid x b h i j top more iter m n : Nat} {tail : List (Entry L)}

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1300000 in
theorem key_backedge (text : OfText e forward.line 5309 0)
    (live : iter < more) (limit : more ≤ 1024)
    (last : iter+1 = more → Walk e n 1303 m (served c tid x b i (j+2)) tail)
    (step : iter+1 < more → Walk e n 1216 m (again c tid x b h i (j+2) top more (iter+1)) tail) :
    Walk e (n+8) 1295 m (loopValue c tid x b h i j top more iter) tail := by
  iterate 2 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=(j+2)%4) text rfl rfl rfl rfl rfl (rotate (j+1)).1 ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=producer (j+2)) text rfl rfl rfl rfl rfl (rotate (j+1)).2.1 ?_
  refine Go.alu (w:=iter+1) text rfl rfl rfl rfl rfl (by rw [a_add];omega) ?_
  refine Go.alu (w:=ind (iter+1 ≠ more)) text rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_ne,Nat.mod_eq_of_lt (show iter+1 < 2^32 by omega),Nat.mod_eq_of_lt (show more < 2^32 by omega)]
  by_cases done : iter+1 = more
  · refine Go.past (w:=ind (iter+1 ≠ more)) text rfl rfl rfl (ind_zero (not_not.mpr done)) ?_
    refine Go.sel ?_ (last done)
    repeat' first | exact True.intro | refine And.intro rfl ?_
  refine Go.taken (w:=ind (iter+1 ≠ more)) text rfl rfl rfl (ind_ne.mpr done) ?_
  refine Go.sel ?_ (step (by omega))
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.key_backedge
