import Kernels.FA4SplitContext.MatrixStep
import Kernels.FA4SplitContext.MatrixOperands

/-! # The two multiply forms at their actual addresses -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location)

variable {e : Env Reg Location} {pc n m x g u st i : Nat} {r : Regs}
  {winner : Fin 32} {tail : List (Entry Location)}
  {rd ra rb ri en : Src Reg} {v : Nat}
  (text : OfText e forward.line 5309 0) (d : Device e x)

def score (pc x u st i : Nat) :=
  multiply pc x (op false (decide (i ≠ 0)) (64*u) 64 (dQ u i) (dK st i))
    (qBytes x u i) (kBytes x st i)

def sum (pc x u st i : Nat) (acc : Bool) :=
  multiply pc x (op true acc (128+128*u) 128 (32+64*u+8*i) (dV st i))
    (cells x (32+64*u+8*i) 8) (vBytes x st i)

include text d

theorem qk (hp : Nat.blt pc 5309 = true)
    (line : forward.line pc = (some (g,true),.mma .f16 rd 0 ra none rb ri [] none en))
    (hg : r.lookup g = some (ind (winner = e.lane)))
    (hu : u < 2) (hst : st < 4) (hi : i < 12)
    (dest : opd 0 r rd = some (64*u))
    (ha : opd 0 r ra = some (dQ u i)) (hb : opd 0 r rb = some (dK st i))
    (hd : opd 0 r ri = some 0x8100490) (hen : opd 0 r en = some (if i = 0 then 0 else 1))
    (next : Walk e n (pc+1) m r tail) :
    Walk e (n+1) pc m r (only e winner (score pc x u st i) ++ tail) := by
  refine mma (tm:=false) (acc:=decide (i ≠ 0)) (col:=64*u) (cols:=64) (a:=dQ u i) (b:=dK st i) text d hp line hg ?_ ?_ (by decide) (by omega) (readQ d hu hi) (readK d hst hi) next
  · intro s hs
    have desc : IDesc.of 0x8100490 = some ⟨1,1,1,false,false,64,128,false⟩ := rfl
    simp only [Env.mmaOf,hs.kn.opd text ha,hs.kn.opd text hb,hs.kn.opd text dest,
      hs.kn.opd text hd,hs.kn.opd text hen,desc,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      List.mapM_nil,tmemAt_zero_row,Nat.add_zero,Nat.mod_eq_of_lt (show 64*u < 2^32 by omega)]
    by_cases z : i = 0 <;> simp [op,z]
  · simp only [op,Mma.ok,Mma.splitD,MmaKind.block,Bool.not_false,Bool.true_or,Bool.true_and]
    interval_cases u <;> simp <;> decide

theorem pv {acc : Bool} (hp : Nat.blt pc 5309 = true)
    (line : forward.line pc = (some (g,true),.mma .f16 rd 0 ra (some (8*i)) rb ri [] none en))
    (hg : r.lookup g = some (ind (winner = e.lane)))
    (hu : u < 2) (hst : st < 4) (hi : i < 4)
    (dest : opd 0 r rd = some (128+128*u))
    (ha : opd 0 r ra = some (32+64*u)) (hb : opd 0 r rb = some (dV st i))
    (hd : opd 0 r ri = some 0x8210490) (hen : opd 0 r en = some v) (enable : (v != 0) = acc)
    (next : Walk e n (pc+1) m r tail) :
    Walk e (n+1) pc m r (only e winner (sum pc x u st i acc) ++ tail) := by
  refine mma (tm:=true) (acc:=acc) (col:=128+128*u) (cols:=128) (a:=32+64*u+8*i) (b:=dV st i) text d hp line hg ?_ ?_ (by decide) (by omega) (d.tile _ _ (by omega))
    (readV d hst hi) next
  · intro s hs
    have desc : IDesc.of 0x8210490 = some ⟨1,1,1,false,true,128,128,false⟩ := rfl
    simp only [Env.mmaOf,hs.kn.opd text ha,hs.kn.opd text hb,hs.kn.opd text dest,
      hs.kn.opd text hd,hs.kn.opd text hen,desc,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      List.mapM_nil,tmemAt_zero_row,Nat.add_zero,enable,
      Nat.mod_eq_of_lt (show 128+128*u < 2^32 by omega),
      Nat.mod_eq_of_lt (show 32+64*u+8*i < 2^32 by omega)]
    try rfl
  · simp only [op,Mma.ok,Mma.splitD,MmaKind.block]
    interval_cases u <;> interval_cases i <;> simp <;> decide

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.qk
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.pv
