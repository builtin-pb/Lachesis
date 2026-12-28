import Kernels.FA4SplitContext.CorrStanding

/-! # Five recomputed row guards, second tile -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Rows
variable {S : Launches} {t : S.Thread} {p f a : Launched} {c : FA4SplitContext.Call}
  {m n : Nat} {tail : List (Entry (Option Nat × Loc))}
  (B : Block c) (H : History c S p f a) (ht : t.1.val = 1)

include H ht

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4500000 in
theorem upper_rows (F : Nat → Final) (z : Packed) (j : Nat) (lo : 1≤j) (hi : j<6)
    (next : Walk (S.prog.env t) n (resume 1 j) m
      (B.left t.2.2.val t.2.1.val 1 (j+1) F z) tail) :
    Walk (S.prog.env t) (n+(resume 1 j-resume 1 (j-1))) (resume 1 (j-1)) m
      (B.left t.2.2.val t.2.1.val 1 j F z)
      (B.later p.ℓ t.2.2.val 1 j z ++ tail) := by
  let tid := t.2.2.val
  let r := B.rows
  have code := Tile.text H ht
  have low := B.inside tid t.2.1.val 1 (by decide) F z
  have hu : 1<2 := by decide
  have good : j<8 := by omega
  have test := B.skip H.contract (tid:=tid) hu good
  have add := group_add r (tid:=tid) (stage:=128) (off:=16*j) (by omega)
  have mad := group_mad r (tid:=tid) (stage:=128) (off:=16*j) (by omega)
  unfold later
  interval_cases j
  all_goals
    let i := (⟨_,good⟩ : Fin 8).val
    refine Go.alu (w:=or32 (c.q B.b) B.m) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu code rfl rfl rfl rfl rfl (B.carry_sign H.contract) ?_
    refine Go.alu (w:=extend (limit c.queries (c.q B.b) (c.nq B.b))) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (w:=wide B.m 256) code rfl rfl rfl rfl rfl (awide (by decide)) ?_
    refine Go.alu (w:=r.count) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (w:=(AluOp.max 64 true).apply [r.count,128]) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (w:=raised r.count) code rfl rfl rfl rfl rfl swapped ?_
    refine Go.alu (w:=clip 128 r.count) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu code rfl rfl rfl rfl rfl (r.capped 128) ?_
    refine Go.alu code rfl rfl rfl rfl rfl (B.select_sign H.contract 128) ?_
    refine Go.alu (w:=tid) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu code rfl rfl rfl rfl rfl (mask (Tile.limits H ht).2) ?_
    refine Go.alu code rfl rfl rfl rfl rfl (shr8 tid) ?_
    refine Go.alu (w:=r.rest tid 128) code rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu code rfl rfl rfl rfl rfl test ?_
    by_cases valid : B.has tid 1 i
    · rw [if_pos valid]
      refine Go.past code rfl rfl rfl (ind_zero (not_not.mpr valid)) ?_
      first
      | have two : i=1 ∨ i=2 ∨ i=4 := by dsimp only [i]; decide
        refine Go.alu code rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu code rfl rfl rfl rfl rfl add ?_
      | refine Go.alu code rfl rfl rfl rfl rfl mad ?_
      refine B.push H ht hu valid z good rfl rfl rfl rfl rfl ?_
      refine trimMany (if i=1 ∨ i=2 ∨ i=4 then 17 else 16) low rfl rfl ?_ next
      repeat' first | exact True.intro | refine And.intro rfl ?_
    rw [if_neg valid,List.nil_append]
    refine Go.taken code rfl rfl rfl (ind_ne.mpr valid) ?_
    refine trimMany 15 low rfl rfl ?_ (Go.mono next (by omega))
    repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.upper_rows
