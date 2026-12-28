import Kernels.FA4SplitContext.MatrixInputs

/-! # The W12 prefix scan and the final ticket number -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare

def scannedAt (c : FA4SplitContext.Call) (l x : Nat) : Regs :=
  (1245,scanned (c.contribution 0) 31)::(1244,scanned (c.contribution 0) l)::
    (1218,16)::sources c l x

def scan {L} (e : Env Reg L) (M : Buffer → Nat → List L)
    (A : Nat → List L) (c : FA4SplitContext.Call) :=
  inputs e M c ++ read 1426 (A 16) 16 :: Tile.rounds e 1428 4 (c.contribution 0)

variable {L : Type} {e : Env Reg L} {n m x : Nat} {tail : List (Entry L)}
  {c : FA4SplitContext.Call} {p f a : Launched}
  {M : Buffer → Nat → List L} {A : Nat → List L}
  (text : OfText e forward.line 5309 0) (H : Host c p f a) (G : Tile.Layout e c M A)

include text H G in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1700000 in
theorem scan_walk
    (next : Walk e n 1449 (m+7) (scannedAt c e.lane x) tail) :
    Walk e (n+54) 1395 m (held c e.lane x) (scan e M A c ++ tail) := by
  have l := e.lane.isLt
  obtain ⟨h0,h1,h2,h4,h8,h16⟩ := H.scan_bounds (Nat.zero_le _) l
  let v := c.contribution 0
  simp only [scan,List.append_assoc,List.cons_append]
  refine input_walk text H G ?_
  refine get (v:=16) text rfl rfl rfl (G.args 16 (by simp)) (by decide) ?_
  refine Go.alu text rfl rfl rfl rfl rfl (product H (Nat.zero_le _) l) ?_
  refine left text v rfl rfl rfl (h0.trans_lt (by decide)) (by decide) ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl (add_first l (h1.trans_lt (by decide))) ?_
  refine left text (up 1 v) rfl rfl rfl (h1.trans_lt (by decide)) (by decide) ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl (add_left l (by decide : 0 < 2) (by decide) (h2.trans_lt (by decide))) ?_
  refine left text (up 2 (up 1 v)) rfl rfl rfl (h2.trans_lt (by decide)) (by decide) ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl (add_left l (by decide : 0 < 4) (by decide) (h4.trans_lt (by decide))) ?_
  refine left text (up 4 (up 2 (up 1 v))) rfl rfl rfl (h4.trans_lt (by decide)) (by decide) ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl (add_left l (by decide : 0 < 8) (by decide) (h8.trans_lt (by decide))) ?_
  refine left text (up 8 (up 4 (up 2 (up 1 v)))) rfl rfl rfl (h8.trans_lt (by decide)) (by decide) ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu text rfl rfl rfl rfl rfl (add_left l (by decide : 0 < 16) (by decide) (h16.trans_lt (by decide))) ?_
  refine gather (j:=31) text (scanned v) rfl rfl rfl rfl
    (h16.trans_lt (by decide)) (by decide) ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.scan_walk
