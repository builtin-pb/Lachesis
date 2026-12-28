import Kernels.FA4SplitContext.CorrStanding

/-! # Partial base and the initial signed count in both row groups -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Rows
variable {S : Launches} {t : S.Thread} {p f a : Launched} {c : FA4SplitContext.Call}
  {m n : Nat} {tail : List (Entry (Option Nat × Loc))}
  (B : Block c) (H : History c S p f a) (ht : t.1.val = 1)

include H ht
set_option maxRecDepth 24576
set_option maxHeartbeats 2100000

theorem first_address (F : Nat → Final) (z : Packed)
    (next : Walk (S.prog.env t) n 4510 m
      ((4568,B.rows.rest t.2.2.val 0)::B.standing t.2.2.val t.2.1.val 0 F z) tail) :
    Walk (S.prog.env t) (n+26) 4484 m (B.arrived t.2.2.val t.2.1.val 0 F z) tail := by
  let r := B.rows
  let tid := t.2.2.val
  have code := Tile.text H ht
  let tile := extend r.job.m
  let slab := addprod (2048*c.queries) r.split r.headOffset
  let row := addprod 2048 (extend r.prefixQ) slab
  let delta := addprod 2048 (bank tid) (col tid)
  refine Go.alu (w:=scale 2048 tile) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=scale (scale 2048 tile) 256) code rfl rfl rfl rfl rfl (a_shl rfl) ?_
  refine Go.alu (w:=r.h) code rfl rfl rfl rfl rfl (head r) ?_
  refine Go.alu (w:=r.headOffset) code rfl rfl rfl rfl rfl rfl ?_
  have dep : B.s < 2^32 := B.hs.trans_le (B.slots.trans (B.cap.trans (by decide)))
  refine Go.alu (w:=r.split) code rfl rfl rfl rfl rfl ((widen dep).trans B.split_eq.symm) ?_
  refine Go.alu (w:=slab) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=row) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=scale row 4) code rfl rfl rfl rfl rfl (a_shl rfl) ?_
  refine Go.alu (w:=r.partStart) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=bank tid) code rfl rfl rfl rfl rfl (widen (by unfold bank; omega)) ?_
  refine Go.alu (w:=col tid) code rfl rfl rfl rfl rfl (widen (by unfold col; omega)) ?_
  refine Go.alu (w:=delta) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=scale delta 4) code rfl rfl rfl rfl rfl (a_shl rfl) ?_
  refine Go.alu (w:=r.partBase tid) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=ofInt 32 ((c.queries : Int)-r.prefixQ)) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=limit c.queries r.prefixQ r.extent) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=wide r.job.m 256) code rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine Go.alu (w:=extend (limit c.queries r.prefixQ r.extent)) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=r.count) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=(AluOp.max 64 true).apply [r.count,0]) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=clip 0 r.count) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu code rfl rfl rfl rfl rfl (r.capped 0) ?_
  refine Go.alu (w:=or32 r.prefixQ r.job.m) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu code rfl rfl rfl rfl rfl (B.carry_sign H.contract) ?_
  refine Go.alu code rfl rfl rfl rfl rfl (B.select_sign H.contract 0) ?_
  refine Go.alu (w:=r.rest tid 0) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

private def incoming (r : Rows c) (tid : Nat) : Regs :=
  [(19,2048),(4556,r.partBase tid),(4558,limit c.queries r.prefixQ r.extent),
    (3101,r.job.m),(4566,r.sign),(5129,bank tid)]

private theorem second_core (r : Rows c) (tid : Nat) (b : Regs)
    (low : Below 5195 b)
    (next : Walk (S.prog.env t) n 5101 m
      ((5205,r.rest tid 128)::(5196,r.page tid 128)::(incoming r tid ++ b)) tail) :
    Walk (S.prog.env t) (n+11) 5090 m (incoming r tid ++ b) tail := by
  have code := Tile.text H ht
  refine Go.alu (w:=2048*512) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=r.page tid 128) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=extend (limit c.queries r.prefixQ r.extent)) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=wide r.job.m 256) code rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine Go.alu (w:=r.count) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=(AluOp.max 64 true).apply [r.count,128]) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w:=raised r.count) code rfl rfl rfl rfl rfl swapped ?_
  refine Go.alu (w:=clip 128 r.count) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu code rfl rfl rfl rfl rfl (r.capped 128) ?_
  refine Go.alu code rfl rfl rfl rfl rfl (r.chosen 128) ?_
  refine Go.alu (w:=r.rest tid 128) code rfl rfl rfl rfl rfl rfl ?_
  have small : Below 5195 (incoming r tid ++ b) := below (ks:=incoming r tid) low rfl
  exact trimMany 11 small rfl rfl (saved:=[(5205,r.rest tid 128),(5196,r.page tid 128)])
    ⟨rfl,rfl,trivial⟩ next

theorem second_address (F : Nat → Final) (z : Packed)
    (next : Walk (S.prog.env t) n 5101 m
      ((5205,B.rows.rest t.2.2.val 128)::B.standing t.2.2.val t.2.1.val 1 F z) tail) :
    Walk (S.prog.env t) (n+11) 5090 m (B.arrived t.2.2.val t.2.1.val 1 F z) tail := by

  let tid := t.2.2.val
  let b := relayed 1 z ++ raw1 (F 1) (B.across tid t.2.1.val (F 0))
  have low : Below 5195 b := below (ks:=b) (b:=[]) (by simp [Below]) rfl
  refine Go.sel ?_ (second_core H ht B.rows tid b low ?_)
  · unfold incoming
    rw [B.sign_one H.contract]
    repeat' first | exact True.intro | refine And.intro rfl ?_
  refine Go.sel ?_ next
  unfold incoming
  rw [B.sign_one H.contract]
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.second_address
