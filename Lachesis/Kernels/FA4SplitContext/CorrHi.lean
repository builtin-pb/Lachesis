import Kernels.FA4SplitContext.CorrBlock

/-! # F5905–6032, remaining vectors in the second half -/

namespace Lachesis.FA4SplitContext.Corr
open Front Flow Rows
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {H : History c S p f a}
  {t : S.Thread} {n : Nat} (ht : t.1.val = 1)
include ht
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

private theorem hi1 (r : Rows c) (next : Proof H t n 5141 (r.hi t.2.2.val)) :
    Proof H t n 5119 (r.hi t.2.2.val) := by
  let tid := t.2.2.val
  refine alu ht (v:=or32 r.prefixQ r.job.m) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=r.sign) rfl rfl rfl rfl rfl (signed_or ..) ?_
  refine alu ht (v:=extend (limit c.queries r.prefixQ r.extent)) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=wide r.job.m 256) rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine alu ht (v:=r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=(AluOp.max 64 true).apply [r.count,128]) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=raised r.count) rfl rfl rfl rfl rfl swapped ?_
  refine alu ht (v:=clip 128 r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=clip 128 r.count) rfl rfl rfl rfl rfl (r.capped 128) ?_
  refine alu ht (v:=r.take 128) rfl rfl rfl rfl rfl (r.chosen 128) ?_
  refine alu ht (v:=tid) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=bank tid*8) rfl rfl rfl rfl rfl (mask (Tile.limits H ht).2) ?_
  refine alu ht (v:=bank tid) rfl rfl rfl rfl rfl (shr8 tid) ?_
  refine alu ht (v:=r.rest tid 128) rfl rfl rfl rfl rfl rfl ?_
  refine gate ht r (stage:=128) (off:=16) (.inr rfl) (by decide) rfl rfl rfl rfl ?_ next ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  intro pos room
  refine alu ht (v:=2048*64) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=r.group tid 128 16) rfl rfl rfl rfl rfl (group_add r (stage:=128) (off:=16) (by decide)) ?_
  refine four ht (r:=r) (stage:=128) (off:=16) rfl rfl rfl rfl rfl rfl (.inr rfl) pos room ?_
  refine sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

private theorem hi2 (r : Rows c) (next : Proof H t n 5163 (r.hi t.2.2.val)) :
    Proof H t n 5141 (r.hi t.2.2.val) := by
  let tid := t.2.2.val
  refine alu ht (v:=or32 r.prefixQ r.job.m) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=r.sign) rfl rfl rfl rfl rfl (signed_or ..) ?_
  refine alu ht (v:=extend (limit c.queries r.prefixQ r.extent)) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=wide r.job.m 256) rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine alu ht (v:=r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=(AluOp.max 64 true).apply [r.count,128]) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=raised r.count) rfl rfl rfl rfl rfl swapped ?_
  refine alu ht (v:=clip 128 r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=clip 128 r.count) rfl rfl rfl rfl rfl (r.capped 128) ?_
  refine alu ht (v:=r.take 128) rfl rfl rfl rfl rfl (r.chosen 128) ?_
  refine alu ht (v:=tid) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=bank tid*8) rfl rfl rfl rfl rfl (mask (Tile.limits H ht).2) ?_
  refine alu ht (v:=bank tid) rfl rfl rfl rfl rfl (shr8 tid) ?_
  refine alu ht (v:=r.rest tid 128) rfl rfl rfl rfl rfl rfl ?_
  refine gate ht r (stage:=128) (off:=32) (.inr rfl) (by decide) rfl rfl rfl rfl ?_ next ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  intro pos room
  refine alu ht (v:=2048*128) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=r.group tid 128 32) rfl rfl rfl rfl rfl (group_add r (stage:=128) (off:=32) (by decide)) ?_
  refine four ht (r:=r) (stage:=128) (off:=32) rfl rfl rfl rfl rfl rfl (.inr rfl) pos room ?_
  refine sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

private theorem hi3 (r : Rows c) (next : Proof H t n 5184 (r.hi t.2.2.val)) :
    Proof H t n 5163 (r.hi t.2.2.val) := by
  let tid := t.2.2.val
  refine alu ht (v:=or32 r.prefixQ r.job.m) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=r.sign) rfl rfl rfl rfl rfl (signed_or ..) ?_
  refine alu ht (v:=extend (limit c.queries r.prefixQ r.extent)) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=wide r.job.m 256) rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine alu ht (v:=r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=(AluOp.max 64 true).apply [r.count,128]) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=raised r.count) rfl rfl rfl rfl rfl swapped ?_
  refine alu ht (v:=clip 128 r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=clip 128 r.count) rfl rfl rfl rfl rfl (r.capped 128) ?_
  refine alu ht (v:=r.take 128) rfl rfl rfl rfl rfl (r.chosen 128) ?_
  refine alu ht (v:=tid) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=bank tid*8) rfl rfl rfl rfl rfl (mask (Tile.limits H ht).2) ?_
  refine alu ht (v:=bank tid) rfl rfl rfl rfl rfl (shr8 tid) ?_
  refine alu ht (v:=r.rest tid 128) rfl rfl rfl rfl rfl rfl ?_
  refine gate ht r (stage:=128) (off:=48) (.inr rfl) (by decide) rfl rfl rfl rfl ?_ next ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  intro pos room
  refine alu ht (v:=r.group tid 128 48) rfl rfl rfl rfl rfl (group_mad r (stage:=128) (off:=48) (by decide)) ?_
  refine four ht (r:=r) (stage:=128) (off:=48) rfl rfl rfl rfl rfl rfl (.inr rfl) pos room ?_
  refine sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

private theorem hi4 (r : Rows c) (next : Proof H t n 5206 (r.hi t.2.2.val)) :
    Proof H t n 5184 (r.hi t.2.2.val) := by
  let tid := t.2.2.val
  refine alu ht (v:=or32 r.prefixQ r.job.m) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=r.sign) rfl rfl rfl rfl rfl (signed_or ..) ?_
  refine alu ht (v:=extend (limit c.queries r.prefixQ r.extent)) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=wide r.job.m 256) rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine alu ht (v:=r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=(AluOp.max 64 true).apply [r.count,128]) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=raised r.count) rfl rfl rfl rfl rfl swapped ?_
  refine alu ht (v:=clip 128 r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=clip 128 r.count) rfl rfl rfl rfl rfl (r.capped 128) ?_
  refine alu ht (v:=r.take 128) rfl rfl rfl rfl rfl (r.chosen 128) ?_
  refine alu ht (v:=tid) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=bank tid*8) rfl rfl rfl rfl rfl (mask (Tile.limits H ht).2) ?_
  refine alu ht (v:=bank tid) rfl rfl rfl rfl rfl (shr8 tid) ?_
  refine alu ht (v:=r.rest tid 128) rfl rfl rfl rfl rfl rfl ?_
  refine gate ht r (stage:=128) (off:=64) (.inr rfl) (by decide) rfl rfl rfl rfl ?_ next ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  intro pos room
  refine alu ht (v:=2048*256) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=r.group tid 128 64) rfl rfl rfl rfl rfl (group_add r (stage:=128) (off:=64) (by decide)) ?_
  refine four ht (r:=r) (stage:=128) (off:=64) rfl rfl rfl rfl rfl rfl (.inr rfl) pos room ?_
  refine sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

private theorem hi5 (r : Rows c) (next : Proof H t n 5227 (r.hiTail t.2.2.val)) :
    Proof H t n 5206 (r.hi t.2.2.val) := by
  let tid := t.2.2.val
  refine alu ht (v:=or32 r.prefixQ r.job.m) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=r.sign) rfl rfl rfl rfl rfl (signed_or ..) ?_
  refine alu ht (v:=extend (limit c.queries r.prefixQ r.extent)) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=wide r.job.m 256) rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine alu ht (v:=r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=(AluOp.max 64 true).apply [r.count,128]) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=raised r.count) rfl rfl rfl rfl rfl swapped ?_
  refine alu ht (v:=clip 128 r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=clip 128 r.count) rfl rfl rfl rfl rfl (r.capped 128) ?_
  refine alu ht (v:=r.take 128) rfl rfl rfl rfl rfl (r.chosen 128) ?_
  refine alu ht (v:=tid) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=bank tid*8) rfl rfl rfl rfl rfl (mask (Tile.limits H ht).2) ?_
  refine alu ht (v:=bank tid) rfl rfl rfl rfl rfl (shr8 tid) ?_
  refine alu ht (v:=r.rest tid 128) rfl rfl rfl rfl rfl rfl ?_
  refine gate ht r (stage:=128) (off:=80) (.inr rfl) (by decide) rfl rfl rfl rfl ?_ next ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  intro pos room
  refine alu ht (v:=r.group tid 128 80) rfl rfl rfl rfl rfl (group_mad r (stage:=128) (off:=80) (by decide)) ?_
  refine four ht (r:=r) (stage:=128) (off:=80) rfl rfl rfl rfl rfl rfl (.inr rfl) pos room ?_
  refine sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

private theorem hi6 (r : Rows c) (next : Proof H t n 5234 (r.hiTail t.2.2.val)) :
    Proof H t n 5227 (r.hiTail t.2.2.val) := by
  let tid := t.2.2.val
  refine gate ht r (stage:=128) (off:=96) (.inr rfl) (by decide) rfl rfl rfl rfl ?_ next ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  intro pos room
  refine alu ht (v:=r.group tid 128 96) rfl rfl rfl rfl rfl (group_mad r (stage:=128) (off:=96) (by decide)) ?_
  refine four ht (r:=r) (stage:=128) (off:=96) rfl rfl rfl rfl rfl rfl (.inr rfl) pos room ?_
  refine sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

private theorem hi7 (r : Rows c) (next : Proof H t n 5241 (r.hi t.2.2.val)) :
    Proof H t n 5234 (r.hiTail t.2.2.val) := by
  let tid := t.2.2.val
  refine gate ht r (stage:=128) (off:=112) (.inr rfl) (by decide) rfl rfl rfl rfl ?_ next ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  intro pos room
  refine alu ht (v:=r.group tid 128 112) rfl rfl rfl rfl rfl (group_mad r (stage:=128) (off:=112) (by decide)) ?_
  refine four ht (r:=r) (stage:=128) (off:=112) rfl rfl rfl rfl rfl rfl (.inr rfl) pos room ?_
  refine sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

theorem hi_groups (r : Rows c) (next : Proof H t n 5241 (r.hi t.2.2.val)) :
    Proof H t n 5119 (r.hi t.2.2.val) := by
  refine hi1 ht r ?_
  refine hi2 ht r ?_
  refine hi3 ht r ?_
  refine hi4 ht r ?_
  refine hi5 ht r ?_
  refine hi6 ht r ?_
  refine hi7 ht r ?_
  exact next

end Lachesis.FA4SplitContext.Corr

#print axioms Lachesis.FA4SplitContext.Corr.hi_groups
