import Kernels.FA4SplitContext.CScanInput

/-! # C77–97. Five upward exchanges followed by a broadcast

All six additions or selections have their actual lane operands.
The full prefix bounds every intermediate partial sum in this scan.
-/

namespace Lachesis.FA4SplitContext.CScan
open Front Lachesis.Flow Prepare

def scanned (c : FA4SplitContext.Call) (tid x l : Nat) :=
  (68,2*c.queries)::(67,Combine.endAt c l)::unitFrame c tid x l

variable {L : Type} {e : Env Reg L} {n m tid x : Nat} {tail : List (Entry L)}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e combine.line 567 0) (H : Host c p f a)

include H in
theorem bound (i : Nat) : Combine.endAt c i < 2^31 := by
  have h := (H.prefix_mono (min_le_right (i+1) c.batch) le_rfl).1.trans H.queries_le
  unfold Combine.endAt
  omega

include H in
theorem scan_bounds {i : Nat} (hi : i < 32) :
    let v := Combine.contribution c
    v i < 2^32 ∧ up 1 v i < 2^32 ∧ up 2 (up 1 v) i < 2^32 ∧
      up 4 (up 2 (up 1 v)) i < 2^32 ∧ up 8 (up 4 (up 2 (up 1 v))) i < 2^32 ∧
      Tile.scanned v i < 2^32 := by
  let v := Combine.contribution c
  have le (k : Nat) (g : Nat → Nat) : g i ≤ up k g i := Nat.le_add_left ..
  have h16 : Tile.scanned v i < 2^32 := by
    rw [Tile.scanned,Combine.scan H hi]
    exact (bound H i).trans (by decide)
  have h8 := (le 16 (up 8 (up 4 (up 2 (up 1 v))))).trans_lt h16
  have h4 := (le 8 (up 4 (up 2 (up 1 v)))).trans_lt h8
  have h2 := (le 4 (up 2 (up 1 v))).trans_lt h4
  have h1 := (le 2 (up 1 v)).trans_lt h2
  exact ⟨(le 1 v).trans_lt h1,h1,h2,h4,h8,h16⟩

private theorem add_first {v : Nat → Nat} {i : Nat} (hi : i < 32) (small : up 1 v i < 2^32) :
    let eq := AluOp.apply (.setp .eq 32 false) [i,0]
    let x := AluOp.apply .selp [0,v (Tile.fromLeft 1 i),eq]
    AluOp.apply (.add 32) [v i,x] = up 1 v i := by
  try dsimp only
  rw [a_add,Nat.add_comm,← a_add]
  exact Tile.add_first hi small

include H text in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2200000 in
theorem rounds (hx : x < a.ℓ.grid.1)
    (next : Walk e n 59 (m+6) (scanned c tid x e.lane) tail) :
    Walk e (n+21) 38 m (unitFrame c tid x e.lane)
      (Tile.rounds e 38 4 (Combine.contribution c) ++ tail) := by
  have l := e.lane.isLt
  obtain ⟨h0,h1,h2,h4,h8,h16⟩ := scan_bounds H l
  let v := Combine.contribution c
  refine Tile.left (pc:=38) text v rfl rfl rfl h0 (by decide) ?_
  refine Go.alu (pc:=39) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=40) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=41) text rfl rfl rfl rfl rfl
    (add_first l h1) ?_
  refine Tile.left (pc:=42) text (up 1 v) rfl rfl rfl h1 (by decide) ?_
  refine Go.alu (pc:=43) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=44) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=45) text rfl rfl rfl rfl rfl
    (Tile.add_left l (by decide : 0 < 2) (by decide) h2) ?_
  refine Tile.left (pc:=46) text (up 2 (up 1 v)) rfl rfl rfl h2 (by decide) ?_
  refine Go.alu (pc:=47) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=48) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=49) text rfl rfl rfl rfl rfl
    (Tile.add_left l (by decide : 0 < 4) (by decide) h4) ?_
  refine Tile.left (pc:=50) text (up 4 (up 2 (up 1 v))) rfl rfl rfl h4 (by decide) ?_
  refine Go.alu (pc:=51) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=52) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=53) text rfl rfl rfl rfl rfl
    (Tile.add_left l (by decide : 0 < 8) (by decide) h8) ?_
  refine Tile.left (pc:=54) text (up 8 (up 4 (up 2 (up 1 v)))) rfl rfl rfl h8 (by decide) ?_
  refine Go.alu (pc:=55) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=56) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=57) text rfl rfl rfl rfl rfl
    (Tile.add_left l (by decide : 0 < 16) (by decide) h16) ?_
  refine Tile.gather (pc:=58) (j:=31) text (Tile.scanned v) rfl rfl rfl rfl h16 (by decide) ?_
  have end31 : Tile.scanned v 31 = 2*c.queries :=
    (Combine.scan H (by decide : 31 < 32)).trans (Combine.tail H hx).1
  rw [end31,Combine.scan H l]
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.CScan

#print axioms Lachesis.FA4SplitContext.CScan.rounds
