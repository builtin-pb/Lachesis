import Kernels.FA4SplitContext.InitLaunch
import Kernels.FA4SplitContext.CorrQuietLoop

/-! # Correction dispatch from the stream entry
The complete launch prefix is the existing startup. Warps 8–11 skip
the common decrease at F239 and take their own at F4016. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
theorem dispatch {L} {e : Env Reg L} {n m tid x w : Nat} {c : FA4SplitContext.Call}
    {tail : List (Entry L)} (code : OfText e forward.line 5309 0) (corr : w/4 = 2)
    (next : Walk e n 3321 m (dispatched c tid x w) tail) :
    Walk e (n+14) 178 m (initialized c tid x w) tail := by
  have low : 8 ≤ w := by omega
  have hi : w < 12 := by omega
  refine Go.alu (w:=1) code rfl rfl rfl rfl rfl (by interval_cases w <;> rfl) ?_
  refine Go.taken code rfl rfl rfl (by decide : 1≠0) ?_
  refine Go.alu (w:=0) code rfl rfl rfl rfl rfl (by interval_cases w <;> rfl) ?_
  refine Go.past code rfl rfl rfl rfl ?_
  refine Go.alu (w:=0) code rfl rfl rfl rfl rfl (by interval_cases w <;> rfl) ?_
  refine Go.past code rfl rfl rfl rfl ?_
  refine Go.alu (w:=0) code rfl rfl rfl rfl rfl (by interval_cases w <;> rfl) ?_
  refine Go.past code rfl rfl rfl rfl ?_
  refine Go.jump code rfl rfl ?_
  refine Go.alu (w:=1) code rfl rfl rfl rfl rfl (by interval_cases w <;> rfl) ?_
  refine Go.taken code rfl rfl rfl (by decide : 1≠0) ?_
  refine Go.alu (w:=8) code rfl rfl rfl rfl rfl (by interval_cases w <;> rfl) ?_
  refine Go.alu (w:=0) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.past code rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

variable {S : Launches} {t : S.Thread} {p f a : Launched} {c : FA4SplitContext.Call}
  (H : History c S p f a) (ht : t.1.val = 1) (warp : t.2.2.val/128 = 2)

include H ht warp in
theorem enter {n : Nat} {tail : List (Entry (Option Nat × Loc))}
    (next : Walk (S.prog.env t) n 3321 5
      (dispatched c t.2.2.val t.2.1.val (t.2.2.val/32)) tail) :
    Sim (S.prog.env t) (fun _ _ => True) (Prepare.script (S.prog.env t)) (n+83)
      (S.prog.env t).start (startup c f t (t.2.2.val/32) ++ tail) := by
  have nz : 0 < t.2.2.val/32 := by omega
  have lim : t.2.2.val/32 < 16 := by omega
  have code := Tile.text H ht
  simp only [startup,firstSteps,if_neg (ne_of_gt nz),List.cons_append,List.append_assoc]
  refine startAfter H ht ?_
  refine load_args H ht ?_
  refine identify code rfl lim ?_
  exact other_init code (units H ht).1 nz lim (dispatch code (by omega) next)

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.enter
