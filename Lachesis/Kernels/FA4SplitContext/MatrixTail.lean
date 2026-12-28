import Kernels.FA4SplitContext.MatrixUnroll

/-! # Release Q, then publish both final A rectangles -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location)

variable {e : Env Reg Location} {n m x B i k j limit lo hi : Nat}
  {winner : Fin 32} {tail : List (Entry Location)}
  (text : OfText e forward.line 5309 0) (d : Device e x) (pick : e.elected full = some winner)

def lastPair (e : Env Reg Location) (winner : Fin 32) (x k j : Nat) :=
  let v := 2*k+1
  fenceAt 2062 (.thread .release .cta) ::
   (give e winner 2063 x 16 ++ give e winner 2067 x 24 ++
    [observe 2074 (shared x (fullOff v) 8) (Phase.odd .parity (consumer v)),
     observe 2075 (shared x 112 8) (Phase.odd .parity (k%2)),
     exchange e 2082 (fun _ => 32),exchange e 2083 (fun _ => loV (v%4)),
     exchange e 2085 (fun _ => 128)] ++
    sums e winner 2086 x 0 (v%4) (k%2) j ++ give e winner 2107 x 160 ++
    [observe 2111 (shared x 120 8) (Phase.odd .parity (k%2)),
     exchange e 2113 (fun _ => 96),exchange e 2115 (fun _ => 256)] ++
    sums e winner 2116 x 1 (v%4) (k%2) j ++ give e winner 2137 x 168 ++
    give e winner 2141 x (emptyOff v))

def finished (B i k : Nat) := phases (i+1) k ++ qRegs 1 ++ fixed B i

include text d pick in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 6500000 in
theorem last_values
    (next : Walk e n 2152 (m+12) (finished B i (k+1)) tail) :
    Walk e (n+90) 2062 m (value B i k j) (lastPair e winner x k j ++ tail) := by
  let v := 2*k+1
  have a := ringAddr _ (Nat.mod_lt v (by decide))
  have b := baseKV _ (Nat.mod_lt v (by decide))
  simp only [lastPair,sums,List.cons_append,List.nil_append,List.append_assoc]
  refine plain_fence text rfl rfl ?_
  refine hand (off:=16) text d pick rfl rfl rfl rfl rfl rfl (by decide) (by decide) ?_
  refine hand (off:=24) text d pick rfl rfl rfl rfl rfl rfl (by decide) (by decide) ?_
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
  refine hand (off:=160) text d pick rfl rfl rfl rfl rfl rfl (by decide) (by decide) ?_
  refine wait text rfl rfl rfl (d.wait 120 rfl (by decide)) rfl ?_
  refine Go.alu (w:=96) text rfl rfl rfl rfl rfl rfl ?_
  refine gather (j:=0) text (fun _ => 96) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.alu (w:=256) text rfl rfl rfl rfl rfl rfl ?_
  refine gather (j:=0) text (fun _ => 256) rfl rfl rfl rfl (by decide) (by decide) ?_
  issuePV text d pick winner 1 v j
  refine hand (off:=168) text d pick rfl rfl rfl rfl rfl rfl (by decide) (by decide) ?_
  refine hand text d pick rfl rfl rfl rfl rfl (dispEmpty (j:=v) rfl)
    (by unfold emptyOff; omega) (by unfold emptyOff; omega) ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl (rotate v).1 ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl (rotate v).2.2 ?_
  refine Go.alu text rfl rfl rfl rfl rfl (advance i) ?_
  refine Go.alu text rfl rfl rfl rfl rfl (advance k) ?_
  refine Go.sel ?_ next
  unfold finished phases
  rw [show 2*(k+1) = v+1 by unfold v; omega]
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.last_values
