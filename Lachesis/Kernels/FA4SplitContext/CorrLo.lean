import Kernels.FA4SplitContext.CorrBlock

/-! # F5277–5389, remaining vectors in the first half -/

namespace Lachesis.FA4SplitContext.Corr
open Front Flow Rows
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {H : History c S p f a}
  {t : S.Thread} {n : Nat} (ht : t.1.val = 1)
include ht
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

private theorem lo1 (r : Rows c) (next : Proof H t n 4547 (r.lo t.2.2.val)) :
    Proof H t n 4528 (r.lo t.2.2.val) := by
  let tid := t.2.2.val
  refine alu ht (v:=extend (limit c.queries r.prefixQ r.extent)) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=wide r.job.m 256) rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine alu ht (v:=r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=(AluOp.max 64 true).apply [r.count,0]) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=clip 0 r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=clip 0 r.count) rfl rfl rfl rfl rfl (r.capped 0) ?_
  refine alu ht (v:=r.take 0) rfl rfl rfl rfl rfl (r.chosen 0) ?_
  refine alu ht (v:=tid) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=bank tid*8) rfl rfl rfl rfl rfl (mask (Tile.limits H ht).2) ?_
  refine alu ht (v:=bank tid) rfl rfl rfl rfl rfl (shr8 tid) ?_
  refine alu ht (v:=r.rest tid 0) rfl rfl rfl rfl rfl rfl ?_
  refine gate ht r (stage:=0) (off:=16) (.inl rfl) (by decide) rfl rfl rfl rfl ?_ next ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  intro pos room
  refine alu ht (v:=2048*64) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=r.group tid 0 16) rfl rfl rfl rfl rfl (group_add r (stage:=0) (off:=16) (by decide)) ?_
  refine four ht (r:=r) (stage:=0) (off:=16) rfl rfl rfl rfl rfl rfl (.inl rfl) pos room ?_
  refine sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

private theorem lo2 (r : Rows c) (next : Proof H t n 4566 (r.lo t.2.2.val)) :
    Proof H t n 4547 (r.lo t.2.2.val) := by
  let tid := t.2.2.val
  refine alu ht (v:=extend (limit c.queries r.prefixQ r.extent)) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=wide r.job.m 256) rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine alu ht (v:=r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=(AluOp.max 64 true).apply [r.count,0]) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=clip 0 r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=clip 0 r.count) rfl rfl rfl rfl rfl (r.capped 0) ?_
  refine alu ht (v:=r.take 0) rfl rfl rfl rfl rfl (r.chosen 0) ?_
  refine alu ht (v:=tid) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=bank tid*8) rfl rfl rfl rfl rfl (mask (Tile.limits H ht).2) ?_
  refine alu ht (v:=bank tid) rfl rfl rfl rfl rfl (shr8 tid) ?_
  refine alu ht (v:=r.rest tid 0) rfl rfl rfl rfl rfl rfl ?_
  refine gate ht r (stage:=0) (off:=32) (.inl rfl) (by decide) rfl rfl rfl rfl ?_ next ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  intro pos room
  refine alu ht (v:=2048*128) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=r.group tid 0 32) rfl rfl rfl rfl rfl (group_add r (stage:=0) (off:=32) (by decide)) ?_
  refine four ht (r:=r) (stage:=0) (off:=32) rfl rfl rfl rfl rfl rfl (.inl rfl) pos room ?_
  refine sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

private theorem lo3 (r : Rows c) (next : Proof H t n 4584 (r.lo t.2.2.val)) :
    Proof H t n 4566 (r.lo t.2.2.val) := by
  let tid := t.2.2.val
  refine alu ht (v:=extend (limit c.queries r.prefixQ r.extent)) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=wide r.job.m 256) rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine alu ht (v:=r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=(AluOp.max 64 true).apply [r.count,0]) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=clip 0 r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=clip 0 r.count) rfl rfl rfl rfl rfl (r.capped 0) ?_
  refine alu ht (v:=r.take 0) rfl rfl rfl rfl rfl (r.chosen 0) ?_
  refine alu ht (v:=tid) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=bank tid*8) rfl rfl rfl rfl rfl (mask (Tile.limits H ht).2) ?_
  refine alu ht (v:=bank tid) rfl rfl rfl rfl rfl (shr8 tid) ?_
  refine alu ht (v:=r.rest tid 0) rfl rfl rfl rfl rfl rfl ?_
  refine gate ht r (stage:=0) (off:=48) (.inl rfl) (by decide) rfl rfl rfl rfl ?_ next ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  intro pos room
  refine alu ht (v:=r.group tid 0 48) rfl rfl rfl rfl rfl (group_mad r (stage:=0) (off:=48) (by decide)) ?_
  refine four ht (r:=r) (stage:=0) (off:=48) rfl rfl rfl rfl rfl rfl (.inl rfl) pos room ?_
  refine sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

private theorem lo4 (r : Rows c) (next : Proof H t n 4603 (r.lo t.2.2.val)) :
    Proof H t n 4584 (r.lo t.2.2.val) := by
  let tid := t.2.2.val
  refine alu ht (v:=extend (limit c.queries r.prefixQ r.extent)) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=wide r.job.m 256) rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine alu ht (v:=r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=(AluOp.max 64 true).apply [r.count,0]) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=clip 0 r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=clip 0 r.count) rfl rfl rfl rfl rfl (r.capped 0) ?_
  refine alu ht (v:=r.take 0) rfl rfl rfl rfl rfl (r.chosen 0) ?_
  refine alu ht (v:=tid) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=bank tid*8) rfl rfl rfl rfl rfl (mask (Tile.limits H ht).2) ?_
  refine alu ht (v:=bank tid) rfl rfl rfl rfl rfl (shr8 tid) ?_
  refine alu ht (v:=r.rest tid 0) rfl rfl rfl rfl rfl rfl ?_
  refine gate ht r (stage:=0) (off:=64) (.inl rfl) (by decide) rfl rfl rfl rfl ?_ next ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  intro pos room
  refine alu ht (v:=2048*256) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=r.group tid 0 64) rfl rfl rfl rfl rfl (group_add r (stage:=0) (off:=64) (by decide)) ?_
  refine four ht (r:=r) (stage:=0) (off:=64) rfl rfl rfl rfl rfl rfl (.inl rfl) pos room ?_
  refine sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

private theorem lo5 (r : Rows c) (next : Proof H t n 4621 (r.loTail t.2.2.val)) :
    Proof H t n 4603 (r.lo t.2.2.val) := by
  let tid := t.2.2.val
  refine alu ht (v:=extend (limit c.queries r.prefixQ r.extent)) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=wide r.job.m 256) rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine alu ht (v:=r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=(AluOp.max 64 true).apply [r.count,0]) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=clip 0 r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=clip 0 r.count) rfl rfl rfl rfl rfl (r.capped 0) ?_
  refine alu ht (v:=r.take 0) rfl rfl rfl rfl rfl (r.chosen 0) ?_
  refine alu ht (v:=tid) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=bank tid*8) rfl rfl rfl rfl rfl (mask (Tile.limits H ht).2) ?_
  refine alu ht (v:=bank tid) rfl rfl rfl rfl rfl (shr8 tid) ?_
  refine alu ht (v:=r.rest tid 0) rfl rfl rfl rfl rfl rfl ?_
  refine gate ht r (stage:=0) (off:=80) (.inl rfl) (by decide) rfl rfl rfl rfl ?_ next ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  intro pos room
  refine alu ht (v:=r.group tid 0 80) rfl rfl rfl rfl rfl (group_mad r (stage:=0) (off:=80) (by decide)) ?_
  refine four ht (r:=r) (stage:=0) (off:=80) rfl rfl rfl rfl rfl rfl (.inl rfl) pos room ?_
  refine sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

private theorem lo6 (r : Rows c) (next : Proof H t n 4628 (r.loTail t.2.2.val)) :
    Proof H t n 4621 (r.loTail t.2.2.val) := by
  let tid := t.2.2.val
  refine gate ht r (stage:=0) (off:=96) (.inl rfl) (by decide) rfl rfl rfl rfl ?_ next ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  intro pos room
  refine alu ht (v:=r.group tid 0 96) rfl rfl rfl rfl rfl (group_mad r (stage:=0) (off:=96) (by decide)) ?_
  refine four ht (r:=r) (stage:=0) (off:=96) rfl rfl rfl rfl rfl rfl (.inl rfl) pos room ?_
  refine sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

private theorem lo7 (r : Rows c) (next : Proof H t n 4635 (r.lo t.2.2.val)) :
    Proof H t n 4628 (r.loTail t.2.2.val) := by
  let tid := t.2.2.val
  refine gate ht r (stage:=0) (off:=112) (.inl rfl) (by decide) rfl rfl rfl rfl ?_ next ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  intro pos room
  refine alu ht (v:=r.group tid 0 112) rfl rfl rfl rfl rfl (group_mad r (stage:=0) (off:=112) (by decide)) ?_
  refine four ht (r:=r) (stage:=0) (off:=112) rfl rfl rfl rfl rfl rfl (.inl rfl) pos room ?_
  refine sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

theorem lo_groups (r : Rows c) (next : Proof H t n 4635 (r.lo t.2.2.val)) :
    Proof H t n 4528 (r.lo t.2.2.val) := by
  refine lo1 ht r ?_
  refine lo2 ht r ?_
  refine lo3 ht r ?_
  refine lo4 ht r ?_
  refine lo5 ht r ?_
  refine lo6 ht r ?_
  refine lo7 ht r ?_
  exact next

end Lachesis.FA4SplitContext.Corr

#print axioms Lachesis.FA4SplitContext.Corr.lo_groups
