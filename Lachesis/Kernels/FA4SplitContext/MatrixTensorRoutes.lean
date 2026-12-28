import Kernels.FA4SplitContext.CombineControl
import Kernels.FA4SplitContext.MatrixOrigins

/-! # Every load lies between a thread-sync fence and a load wait -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick}
  {i k pc x addr n al : Nat} {d : Src Reg} {op : Instr Reg} {y : Ev Location}

def routes (pc : Nat) (op : Instr Reg) : Bool :=
  independent op || match op with
  | .alloc .. | .tcSt .. | .mma .f16 _ _ _ _ _ _ _ none _ => true
  | .dealloc .. => Nat.beq pc 2162
  | .tcLd .. => running pc && (Nat.beq (Gate.region pc) 7 || Nat.beq (Gate.region pc) 10)
  | .cpBulk (.sp .shared) (.sp .global) _ _ (.tile _) (some _) none false => true
  | _ => false

def start : Flow.Line → Bool
  | (none,.fence .tcAfter) => true
  | _ => false

def stop : Flow.Line → Bool
  | (none,.tcWait false) => true
  | _ => false

def transition (pc : Nat) (l : Flow.Line) (q : Nat) : Bool :=
  Nat.beq q 5311 ||
    ((!running q || running pc || (start l && (Nat.beq (Gate.region pc) 7 ||
       Nat.beq (Gate.region pc) 10))) &&
     (!running pc || running q || stop l) &&
     (!Nat.beq (Gate.region q) 4 || Nat.beq (Gate.region pc) 4 || Nat.beq pc 2160))

noncomputable def schedule (pc : Nat) :=
  let l := lineAt pc
  routes pc l.2 && (Combine.Control.targets pc 5311 l.2).all (transition pc l)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 9600000 in
theorem checked : (List.range 5309).all schedule = true := by decide +kernel

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.checked
