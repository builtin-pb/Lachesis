import Kernels.FA4SplitContext.CopyValue
import Kernels.FA4SplitContext.W15Toggle

/-! # Retiring the first pair of ring slots and entering the K,V loop -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare

def served (c : FA4SplitContext.Call) (tid x b i j : Nat) : Regs :=
  [(856,b),(837,j%4),(838,(i+2)%2),(840,producer j),
   (841,20480),(842,36864),(843,1048),(844,1032),
   (845,53248),(846,69632),(847,86016),(848,4096),
   (850,i%2),(851,c.batch),(852,8192),(853,512),(854,i%2),(855,0)] ++ workspaceRegs c tid x

def again (c : FA4SplitContext.Call) (tid x b h i j top more iter : Nat) : Regs :=
  [(1040,more),(1042,top),(1043,iter),(861,c.k b),(788,h)] ++ served c tid x b i j

variable {L : Type} {e : Env Reg L} {c : FA4SplitContext.Call}
  {tid x b pair h s prev i j lo hi m n : Nat}
  {tail : List (Entry L)}

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1700000 in
theorem repeat_keys (text : OfText e forward.line 5309 0)
    (live : lo < hi) (limit : hi ≤ 1024)
    (single : hi-1 = lo → Walk e n 1303 m (served c tid x b i (j+2)) tail)
    (many : lo < hi-1 → Walk e n 1216 m (again c tid x b h i (j+2) (hi-2) (hi-1-lo) 0) tail) :
    Walk e (n+11) 1205 m (firstValue c tid x b pair h s prev i j lo hi) tail := by
  refine Go.alu (w:=(i+2)%2) text rfl rfl rfl rfl rfl (W15.Check.toggle _) ?_
  iterate 2 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=(j+2)%4) text rfl rfl rfl rfl rfl (rotate (j+1)).1 ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=producer (j+2)) text rfl rfl rfl rfl rfl (rotate (j+1)).2.1 ?_
  refine Go.alu (w:=hi-1-lo) text rfl rfl rfl rfl rfl (a_sub_nat (by omega) (by omega)) ?_
  by_cases last : hi-1 = lo
  · refine Go.alu (w:=1) text rfl rfl rfl rfl rfl (by rw [last,Nat.sub_self];rfl) ?_
    refine Go.taken (w:=1) text rfl rfl rfl (by decide) ?_
    refine Go.mono (Go.sel ?_ (single last)) (by omega)
    repeat' first | exact True.intro | refine And.intro rfl ?_
  refine Go.alu (w:=0) text rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_lts,toInt_small (show hi-1-lo < 2^31 by omega),toInt_small (show 1 < 2^31 by decide)]
    exact ind_zero (by omega)
  refine Go.past (w:=0) text rfl rfl rfl rfl ?_
  refine Go.alu (w:=hi-2) text rfl rfl rfl rfl rfl (by rw [a_add]; omega) ?_
  refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ (many (by omega))
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.repeat_keys
