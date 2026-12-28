import Kernels.FA4Backward.Main.ComputeMask
import Kernels.FA4Backward.Main.Work

/-! # Compute back edge

Increment the negative counter, advance all three consumer phases
and restore the coordinate of the next tile. Only the nonzero branch
needs the advanced registers. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000


theorem back (h : Active D t) (len : i+k+1 = work D t)
    (again : k ≠ 0 → (script t done).Walk t (round 2) n 1701 m (frame D t (i+1)) f log)
    (end' : k = 0 → (script t done).Walk t (round 2) n 2742 m (Final.r2764 D t) f log) :
    (script t done).Walk t (round 2) (n+9) 2733 m (rest D t i) f log := by
  have ub := h.tiles.2
  have small := (Layout.widths D.inv.sizes).2.2.2.1
  have next : AluOp.apply (.add 32) [i,1] = i+1 := by rw [a_add]; omega
  have tile := tile_lt (D:=D) (t:=t) (i:=i) (by omega)
  obtain ⟨count,cmp,diag,_⟩ := Main.advance D.inv.sizes tile (key D t) (Final.group t)
    rfl rfl rfl rfl rfl
  have test := cmp.trans (show firstTile D t+i+1 < D.c.tiles ↔ k ≠ 0 by
    unfold work at len; omega)
  refine Go.alu h.text rfl rfl rfl rfl rfl next ?_
  iterate 3 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  iterate 3 refine Go.alu h.text rfl rfl rfl rfl rfl (nextOdd i) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=128*(firstTile D t+i+1)) rfl ?_
  by_cases ne : k ≠ 0
  · refine Go.taken h.text rfl rfl rfl (test.mpr ne) ?_
    rw [count,diag,show firstTile D t+i+1=firstTile D t+(i+1) by omega]
    exact Go.sel (b':=frame D t (i+1)) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩ (again ne)
  refine Go.past h.text rfl rfl rfl (not_not.mp (mt test.mp ne)) ?_
  exact Go.sel (b':=Final.r2764 D t) ⟨rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩ (end' (not_not.mp ne))

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.back
