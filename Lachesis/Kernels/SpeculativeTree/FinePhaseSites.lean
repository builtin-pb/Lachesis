import Kernels.SpeculativeTree.FinePhaseTrace

/-! # Meeting sites within each warp of final

After the first scan only warp zero scans the warp totals. The final
branch depends on the common token id, hence on the request number. -/

namespace Lachesis.SpeculativeTree.Fine
open CoarseStage (crossing)

def meetingPC (x : Batch) (b w m : Nat) : Nat :=
  let z := if w = 0 then 32 else 22
  if m = 0 then 145
  else if m = 1 then 291
  else if crossing x b = none then 661
  else if m < 7 then 363+4*(m-2)
  else if m = 7 then 389
  else if m = 8 then 434
  else if m < 14 then 442+5*(m-9)
  else if m = 14 then 467
  else if m < 20 then 471+5*(m-15)
  else if m = 20 then 495
  else if w = 0 ∧ m < 26 then 512+3*(m-21)
  else if w = 0 ∧ m < 31 then 528+4*(m-26)
  else if m < z then 549
  else if m = z then 572
  else if m = z+1 then 581
  else if m = z+2 then 594
  else if index x b = x.vocab ∧ m = z+3 then 611
  else if index x b = x.vocab ∧ m = z+4 then 615
  else if m = z+3 ∨ m = z+5 then 660
  else 661

def sites (calls : Nat → Batch) (b κ : Nat) := meetingPC (calls (κ/3)) b

def sends (x : Batch) (b w m : Nat) : Option (Nat → Nat) :=
  let z := if w = 0 then 32 else 22
  let c := (crossing x b).getD 0
  let lanes := lanes x b c w
  let warps := warps x b c
  if m < 2 ∨ crossing x b = none then none
  else if m < 7 then some fun l => subtotal (Chunk.weights x b) c (m-2) (32*w+l)
  else if m < 9 then none
  else if m < 15 then some (up lanes (m-9))
  else if m < 20 then some (down lanes (m-15))
  else if m = 20 then none
  else if w = 0 ∧ m < 26 then some (up warps (m-21))
  else if w = 0 ∧ m < 31 then some (down warps (m-26))
  else if index x b = x.vocab ∧ m = z+3 then some (proposes x b c w)
  else none

end Lachesis.SpeculativeTree.Fine
