import Kernels.FA4SplitContext.MatrixUnroll

/-! # A previous PV and a fresh QK per stage -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location)

variable {e : Env Reg Location} {n m x B i k j limit lo hi : Nat}
  {winner : Fin 32} {tail : List (Entry Location)}
  (text : OfText e forward.line 5309 0) (d : Device e x) (pick : e.elected full = some winner)

def lower (e : Env Reg Location) (winner : Fin 32) (x k j : Nat) :=
  let v := 2*k+1
  observe 1806 (shared x (fullOff v) 8) (Phase.odd .parity (consumer v)) ::
  observe 1807 (shared x 112 8) (Phase.odd .parity (k%2)) ::
  exchange e 1814 (fun _ => 32) :: exchange e 1815 (fun _ => loV (v%4)) ::
  exchange e 1817 (fun _ => 128) ::
  (sums e winner 1818 x 0 (v%4) (k%2) j ++
    [observe 1847 (shared x (fullOff (v+1)) 8) (Phase.odd .parity (consumer (v+1))),
     exchange e 1853 (fun _ => loK ((v+1)%4))] ++
    scores e winner 1855 x 0 ((v+1)%4) ++ give e winner 1932 x 96)

def upper (e : Env Reg Location) (winner : Fin 32) (x k j : Nat) :=
  let v := 2*k+1
  observe 1936 (shared x 120 8) (Phase.odd .parity (k%2)) ::
  exchange e 1938 (fun _ => 96) :: exchange e 1940 (fun _ => 256) ::
  (sums e winner 1941 x 1 (v%4) (k%2) j ++ give e winner 1962 x (emptyOff v) ++
    scores e winner 1967 x 1 ((v+1)%4) ++ give e winner 2044 x 104 ++
    give e winner 2048 x (emptyOff (v+1)))

def middle (B i k j limit u : Nat) : Regs :=
  let v := 2*k+1
  [(1402,0),(1430,64),(1466,limit),(1469,j),(1361,k%2),(1362,i%2),(1468,ind (j ≠ 0)),
   (1471,1024+8*(v%4)),(1483,loV (v%4)),(1501,(v+1)%4),(1503,consumer (v+1)),
   (1505,1024+8*((v+1)%4)),(1513,loK ((v+1)%4))] ++ qRegs u ++ fixed B i

include text d pick

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1250000 in
private theorem lower_score
    (next : Walk e n 1936 (m+2) (middle B i k j limit 0) tail) :
    Walk e (n+82) 1854 m (middle B i k j limit 1)
      (scores e winner 1855 x 0 ((2*k+1+1)%4) ++ (give e winner 1932 x 96 ++ tail)) := by
  let v := 2*k+1
  simp only [scores,List.cons_append,List.append_assoc]
  refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  issueQK text d pick winner 0 (v+1) 1517
  refine hand (off:=96) text d pick rfl rfl rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1250000 in
theorem lower_step
    (next : Walk e n 1936 (m+7) (middle B i k j limit 0) tail) :
    Walk e (n+133) 1803 m (loop B i k j limit) (lower e winner x k j ++ tail) := by
  let v := 2*k+1
  have a := ringAddr _ (Nat.mod_lt v (by decide))
  have b := baseKV _ (Nat.mod_lt v (by decide))
  have c := ringAddr _ (Nat.mod_lt (v+1) (by decide))
  have h := baseKV _ (Nat.mod_lt (v+1) (by decide))
  simp only [lower,sums,List.cons_append,List.nil_append,List.append_assoc]
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl a.1 ?_
  refine Go.alu (w:=1024+fullOff v) text rfl rfl rfl rfl rfl a.2 ?_
  refine wait text rfl rfl (dispFull (j:=v) rfl)
    (d.wait _ (by unfold fullOff; omega) (by unfold fullOff; omega)) rfl ?_
  refine wait text rfl rfl rfl (d.wait 112 rfl (by decide)) rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl b.2.1 ?_
  refine Go.alu (w:=32) text rfl rfl rfl rfl rfl rfl ?_
  refine gather (j:=0) text (fun _ => 32) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine gather (j:=0) text (fun _ => loV (v%4)) rfl rfl rfl rfl b.2.2.2 (by decide) ?_
  refine Go.alu (w:=128) text rfl rfl rfl rfl rfl rfl ?_
  refine gather (j:=0) text (fun _ => 128) rfl rfl rfl rfl (by decide) (by decide) ?_
  issuePV text d pick winner 0 v j
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl (rotate v).1 ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl (rotate v).2.2 ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl c.1 ?_
  refine Go.alu (w:=1024+fullOff (v+1)) text rfl rfl rfl rfl rfl c.2 ?_
  refine wait text rfl rfl (dispFull (j:=v+1) rfl)
    (d.wait _ (by unfold fullOff; omega) (by unfold fullOff; omega)) rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl h.1 ?_
  refine gather (j:=0) text (fun _ => loK ((v+1)%4)) rfl rfl rfl rfl h.2.2.1 (by decide) ?_
  refine Go.sel ?_ (lower_score (m:=m+5) text d pick next)
  repeat' first | exact True.intro | refine And.intro rfl ?_

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1250000 in
private theorem upper_score (lt : j < limit) (bound : limit < 1024)
    (next : Walk e n 2061 (m+3)
      ((1592,ind (j+1 ≠ limit))::loop B i (k+1) (j+1) limit) tail) :
    Walk e (n+95) 1966 m (middle B i k j limit 0)
      (scores e winner 1967 x 1 ((2*k+1+1)%4) ++ (give e winner 2044 x 104 ++
        (give e winner 2048 x (emptyOff (2*k+1+1)) ++ tail))) := by
  let v := 2*k+1
  simp only [scores,List.cons_append,List.append_assoc]
  refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  issueQK text d pick winner 1 (v+1) 1563
  refine hand (off:=104) text d pick rfl rfl rfl rfl rfl rfl (by decide) (by decide) ?_
  refine hand text d pick rfl rfl rfl rfl rfl (dispEmpty (j:=v+1) rfl)
    (by unfold emptyOff; omega) (by unfold emptyOff; omega) ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl (rotate (v+1)).1 ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl (rotate (v+1)).2.2 ?_
  refine Go.alu text rfl rfl rfl rfl rfl (advance k) ?_
  refine Go.alu (w:=j+1) text rfl rfl rfl rfl rfl (by rw [a_add]; omega) ?_
  refine Go.alu (w:=ind (j+1 ≠ limit)) text rfl rfl rfl rfl rfl
    (by rw [a_ne,Nat.mod_eq_of_lt (show j+1 < 2^32 by omega),
      Nat.mod_eq_of_lt (show limit < 2^32 by omega)]) ?_
  refine Go.alu (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  unfold loop value beforeValue
  rw [show 2*(k+1) = v+1 by unfold v; omega]
  repeat' first | exact True.intro | refine And.intro rfl ?_

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1250000 in
theorem upper_step (lt : j < limit) (bound : limit < 1024)
    (next : Walk e n 2061 (m+7)
      ((1592,ind (j+1 ≠ limit))::loop B i (k+1) (j+1) limit) tail) :
    Walk e (n+125) 1936 m (middle B i k j limit 0) (upper e winner x k j ++ tail) := by
  let v := 2*k+1
  simp only [upper,sums,List.cons_append,List.nil_append,List.append_assoc]
  refine wait text rfl rfl rfl (d.wait 120 rfl (by decide)) rfl ?_
  refine Go.alu (w:=96) text rfl rfl rfl rfl rfl rfl ?_
  refine gather (j:=0) text (fun _ => 96) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.alu (w:=256) text rfl rfl rfl rfl rfl rfl ?_
  refine gather (j:=0) text (fun _ => 256) rfl rfl rfl rfl (by decide) (by decide) ?_
  issuePV text d pick winner 1 v j
  refine hand text d pick rfl rfl rfl rfl rfl (dispEmpty (j:=v) rfl)
    (by unfold emptyOff; omega) (by unfold emptyOff; omega) ?_
  refine Go.sel ?_ (upper_score (m:=m+4) text d pick lt bound next)
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.upper_step
