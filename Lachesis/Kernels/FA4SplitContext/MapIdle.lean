import Kernels.FA4SplitContext.MapScan
import Kernels.FA4SplitContext.TileChoice

/-! # The inactive loader jumps directly to the six drain waits -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare

def drainRegs (r p q : Nat) : Regs :=
  [(837,r),(840,p),(838,q),(37,1024),(43,14)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
theorem idle {L : Type} {e : Env Reg L} {n m x : Nat} {tail : List (Entry L)}
    {M : Buffer → Nat → List L} {A : Nat → List L}
    {c : FA4SplitContext.Call} {p f a : Launched}
    (text : OfText e forward.line 5309 0) (H : Host c p f a) (G : Layout e c M A)
    (hx : x < c.grid) (ended : c.tickets c.batch ≤ x)
    (next : Walk e n 1319 m (drainRegs 0 1 1) tail) :
    Walk e (n+31) 829 m (endsAt c e.lane x .loader)
      (read 835 (A 17) c.batch :: read 898 (A 17) c.batch :: tail) := by
  have limit := c.grid_le
  have B := H.batch_le
  obtain ⟨_,no,inc,adv,jump,cap,once,beyond,_⟩ := H.terminal H.selection.1 ended (by omega)
  refine Go.alu (pc:=829) text rfl rfl rfl rfl rfl (total_value H) ?_
  refine Go.alu (pc:=830) text rfl rfl rfl rfl rfl no ?_
  refine Go.alu (pc:=831) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=832) text rfl rfl rfl rfl ?_
  refine Go.alu (pc:=833) text rfl rfl rfl rfl rfl inc ?_
  refine Go.alu (pc:=834) text rfl rfl rfl rfl rfl rfl ?_
  refine get (pc:=835) (v:=c.batch) text rfl rfl rfl (G.args 17 (by simp)) (by omega) ?_
  refine Go.alu (pc:=836) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=837) text rfl rfl rfl rfl rfl adv ?_
  refine Go.alu (pc:=838) text rfl rfl rfl rfl rfl jump ?_
  refine Go.alu (pc:=839) text rfl rfl rfl rfl rfl cap ?_
  refine Go.alu (pc:=840) text rfl rfl rfl rfl rfl (a_mov (x+1)) ?_
  refine Go.taken (pc:=841) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=895) text rfl rfl rfl rfl rfl once ?_
  refine Go.alu (pc:=896) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=897) text rfl rfl rfl rfl ?_
  refine get (pc:=898) (v:=c.batch) text rfl rfl rfl (G.args 17 (by simp)) (by omega) ?_
  refine Go.alu (pc:=899) text rfl rfl rfl rfl rfl beyond ?_
  refine Go.alu (pc:=900) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=901) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=902) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=903) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=904) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=954) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=955) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=956) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=957) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=958) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=959) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=960) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=961) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  exact Go.sel (b':=drainRegs 0 1 1) ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩ next

#print axioms idle
end Lachesis.FA4SplitContext.Tile.Loader
