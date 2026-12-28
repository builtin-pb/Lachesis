import Kernels.FA4SplitContext.MatrixUnroll

/-! # Both query waits and the first 24 scores -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location)

variable {e : Env Reg Location} {n m x B i k j limit lo hi : Nat}
  {winner : Fin 32} {tail : List (Entry Location)}
  (text : OfText e forward.line 5309 0) (d : Device e x) (pick : e.elected full = some winner)

def initialScores (e : Env Reg Location) (winner : Fin 32) (x i k : Nat) :=
  observe 1608 (shared x 0 8) (Phase.odd .parity (i%2)) ::
  observe 1612 (shared x (fullOff (2*k)) 8) (Phase.odd .parity (consumer (2*k))) ::
  exchange e 1618 (fun _ => loK ((2*k)%4)) :: exchange e 1620 (fun _ => 0) ::
  (scores e winner 1621 x 0 ((2*k)%4) ++ give e winner 1698 x 96)

def nextScores (e : Env Reg Location) (winner : Fin 32) (x i k : Nat) :=
  observe 1702 (shared x 8 8) (Phase.odd .parity (i%2)) ::
  exchange e 1704 (fun _ => 64) ::
  (scores e winner 1706 x 1 ((2*k)%4) ++ give e winner 1783 x 104 ++
    give e winner 1787 x (emptyOff (2*k)))

def firstHalf (B i k lo hi : Nat) : Regs :=
  [(1391,1024+8*((2*k)%4)),(1399,loK ((2*k)%4)),(1402,0),
   (1385,lo),(1387,hi),(1359,consumer (2*k)),(1360,(2*k)%4),(1361,k%2),(1362,i%2)] ++
  qRegs 0 ++ fixed B i

def ahead (B i k lo hi : Nat) : Regs :=
  [(1402,0),(1430,64),(1385,lo),(1387,hi)] ++ beforeValue B i k

include text d pick

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1450000 in
theorem firstZero
    (next : Walk e n 1702 (m+4) (firstHalf B i k lo hi) tail) :
    Walk e (n+94) 1608 m (first B i k lo hi)
      (initialScores e winner x i k ++ tail) := by
  have a := ringAddr _ (Nat.mod_lt (2*k) (by decide))
  have b := baseKV _ (Nat.mod_lt (2*k) (by decide))
  simp only [initialScores,scores,List.cons_append,List.append_assoc]
  refine wait text rfl rfl rfl (d.wait 0 rfl (by decide)) rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl a.1 ?_
  refine Go.alu (w:=1024+fullOff (2*k)) text rfl rfl rfl rfl rfl a.2 ?_
  refine wait text rfl rfl (dispFull (j:=2*k) rfl)
    (d.wait _ (by unfold fullOff; omega) (by unfold fullOff; omega)) rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl b.1 ?_
  refine gather (j:=0) text (fun _ => loK ((2*k)%4)) rfl rfl rfl rfl b.2.2.1 (by decide) ?_
  refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine gather (j:=0) text (fun _ => 0) rfl rfl rfl rfl (by decide) (by decide) ?_
  issueQK text d pick winner 0 (2*k) 1405
  refine hand (off:=96) text d pick rfl rfl rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1450000 in
theorem firstOne
    (next : Walk e n 1796 (m+4) (ahead B i k lo hi) tail) :
    Walk e (n+94) 1702 m (firstHalf B i k lo hi)
      (nextScores e winner x i k ++ tail) := by
  simp only [nextScores,scores,List.cons_append,List.append_assoc]
  refine wait text rfl rfl rfl (d.wait 8 rfl (by decide)) rfl ?_
  refine Go.alu (w:=64) text rfl rfl rfl rfl rfl rfl ?_
  refine gather (j:=0) text (fun _ => 64) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  issueQK text d pick winner 1 (2*k) 1434
  refine hand (off:=104) text d pick rfl rfl rfl rfl rfl rfl (by decide) (by decide) ?_
  refine hand text d pick rfl rfl rfl rfl rfl (dispEmpty (j:=2*k) rfl)
    (by unfold emptyOff; omega) (by unfold emptyOff; omega) ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl (rotate (2*k)).1 ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl (rotate (2*k)).2.2 ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.firstOne
