import Kernels.FA4SplitContext.CorrBlock

/-! # The first four stripes of each half, F5246–5275 and F5875–5903 -/

namespace Lachesis.FA4SplitContext.Corr
open Front Flow Rows
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {H : History c S p f a}
  {t : S.Thread} {n : Nat} (ht : t.1.val = 1)
include ht
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384


theorem begin_lo (r : Rows c) (next : Proof H t n 4528 (r.lo t.2.2.val)) :
    Proof H t n 4498 ((4556,r.partBase t.2.2.val)::(4476,bank t.2.2.val)::r.registers t.2.2.val) := by
  refine alu ht (v:=ofInt 32 ((c.queries : Int)-r.prefixQ)) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=limit c.queries r.prefixQ r.extent) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=wide r.job.m 256) rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine alu ht (v:=extend (limit c.queries r.prefixQ r.extent)) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=(AluOp.max 64 true).apply [r.count,0]) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=clip 0 r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=clip 0 r.count) rfl rfl rfl rfl rfl (r.capped 0) ?_
  refine alu ht (v:=or32 r.prefixQ r.job.m) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=r.sign) rfl rfl rfl rfl rfl (signed_or ..) ?_
  refine alu ht (v:=r.take 0) rfl rfl rfl rfl rfl (r.chosen 0) ?_
  refine alu ht (v:=r.rest t.2.2.val 0) rfl rfl rfl rfl rfl rfl ?_
  refine gate ht r (stage:=0) (off:=0) (.inl rfl) (by decide) rfl rfl rfl rfl ?_ next ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  intro pos room
  refine skip ht (j:=4524) (ds:=loIds) rfl (by decide +kernel) ?_
  refine four ht (r:=r) (stage:=0) (off:=0) rfl rfl rfl rfl rfl rfl (.inl rfl) pos room ?_
  refine sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_


theorem begin_hi (r : Rows c) (next : Proof H t n 5119 (r.hi t.2.2.val)) :
    Proof H t n 5090 ((5129,bank t.2.2.val)::r.lo t.2.2.val) := by
  refine alu ht (v:=2048*512) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=r.page t.2.2.val 128) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=extend (limit c.queries r.prefixQ r.extent)) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=wide r.job.m 256) rfl rfl rfl rfl rfl (awide (by decide)) ?_
  refine alu ht (v:=r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=(AluOp.max 64 true).apply [r.count,128]) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=raised r.count) rfl rfl rfl rfl rfl swapped ?_
  refine alu ht (v:=clip 128 r.count) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=clip 128 r.count) rfl rfl rfl rfl rfl (r.capped 128) ?_
  refine alu ht (v:=r.take 128) rfl rfl rfl rfl rfl (r.chosen 128) ?_
  refine alu ht (v:=r.rest t.2.2.val 128) rfl rfl rfl rfl rfl rfl ?_
  refine gate ht r (stage:=128) (off:=0) (.inr rfl) (by decide) rfl rfl rfl rfl ?_ next ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  intro pos room
  refine skip ht (j:=5115) (ds:=hiIds) rfl (by decide +kernel) ?_
  refine four ht (r:=r) (stage:=128) (off:=0) rfl rfl rfl rfl rfl rfl (.inr rfl) pos room ?_
  refine sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr
