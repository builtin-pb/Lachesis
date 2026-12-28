import Kernels.FA4SplitContext.CombineConsume

/-! # The shared multiplier read in every iteration

Share the address calculation across the four unrolled sites and the
scalar tail, keeping just their different registers and PCs.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare

def visit (j : Fin 5) (k : Nat) := if j.val = 4 then k else k+j.val

def before (c : Call) (t sh r h visits : Nat) (j : Fin 5) (k x y : Nat) : Regs :=
  (if j.val = 0 then [(326,0)] else []) ++ frame c t sh r h visits j k x y

def after (c : Call) (t sh r h visits : Nat) (j : Fin 5) (k x y : Nat) : Regs :=
  (if j.val = 1 then [(368,k+4)] else []) ++ frame c t sh r h visits j k x y

def loaded {L : Type} (B : Inputs L) (c : Call) (t sh r h visits : Nat) (j : Fin 5) (k x y : Nat) : Regs :=
  ((site j).wt,B.weight (visit j k))::before c t sh r h visits j k x y

def primed {L : Type} (B : Inputs L) (c : Call) (t sh r h visits : Nat) (j : Fin 5) (k x y : Nat) : Regs :=
  ((site j).wt,B.weight (visit j k))::after c t sh r h visits j k x y

variable {L : Type} {e : Env Reg L} {n m W : Nat} {tail : List (Entry L)}
  {B : Inputs L} {c : Call} {t sh d r h visits k x y : Nat}
  (V : Ready e c t sh d r h visits B) (code : OfText e combine.line 567 W)
include V code

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem get_weight (j : Fin 5) (live : visit j k < visits)
    (next : Walk e n ((site j).start+10) m (loaded B c t sh r h visits j k x y) tail) :
    Walk e (n+10) (site j).start m (before c t sh r h visits j k x y)
      (read ((site j).start+9) (B.weightBytes (visit j k)) (B.weight (visit j k)) :: tail) := by
  let i := visit j k
  let w := t/32
  have hi : i < 9 := live.trans_le (V.live.trans V.vectors.small)
  have hw : w < 8 := by have := V.thread; unfold w; omega
  let lo := (AluOp.shl 32).apply [i%8,3]
  let high := (AluOp.shl 32).apply [i/8,6]
  let z := (AluOp.or 32).apply [lo,w]
  let a := (AluOp.add 32).apply [z,high]
  let b := (AluOp.shr 32 false).apply [a,5]
  let p := (AluOp.and 32).apply [b,31]
  let q := (AluOp.xor 32).apply [p,a]
  have eq : (AluOp.shl 32).apply [q,2] = 4*slot (8*i+w) := weight_slot i hi w hw
  have fit : sh+4*slot (8*i+w) < 2^32 := by
    have := slot_lt (t:=8*i+w) (by omega)
    have := V.room
    omega
  have mem := V.weight i live
  have small := (V.bounded i live).1
  fin_cases j
  all_goals
    refine Go.alu (ns:=[i%8,3]) (w:=lo) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (ns:=[i/8,6]) (w:=high) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (ns:=[lo,w]) (w:=z) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (ns:=[z,high]) (w:=a) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (ns:=[a,5]) (w:=b) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (ns:=[b,31]) (w:=p) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (ns:=[p,a]) (w:=q) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (ns:=[q,2]) code rfl rfl rfl rfl rfl eq ?_
    refine Go.alu (ns:=[sh,4*slot (8*i+w)]) (w:=sh+4*slot (8*i+w))
      code rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt fit)) ?_
    refine Prepare.get code rfl rfl (address (x:=sh+4*slot (8*i+w)) rfl (Int.add_zero _) fit)
      mem small (Go.sel ?_ next)
    repeat' first | exact trivial | refine ⟨rfl,?_⟩

end Lachesis.FA4SplitContext.Combine
