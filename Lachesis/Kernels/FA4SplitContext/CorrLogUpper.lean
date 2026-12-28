import Kernels.FA4SplitContext.CorrLogGate

namespace Lachesis.FA4SplitContext.Corr
open Front Flow Rows

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {n : Nat}

variable (ht : t.1.val = 1)
include ht

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 16384 in
theorem second_log (r : Rows c) (next : LogEnd H t n r) :
    Proof H t n 5278 (pending r t.2.2.val) := by
  let p := r.prefixQ
  let m := r.job.m
  let q := c.queries
  let idx := t.2.2.val % 128
  let shift := (wide m 2*128)%2^64
  let rem := ofInt 64 ((extend (limit q p r.extent) : Int)-shift)
  let comp := upper q p r.extent m
  refine alu ht (v:=ind (¬nonneg p m)) rfl rfl rfl rfl rfl (negative ..) ?_
  refine alu ht (v:=shift) rfl rfl rfl rfl rfl (a_shl rfl) ?_
  refine skip ht (j:=5284)
    (ds:=[5345,5344,5342,5337,5333,5330,5321,3152,0,17,18,19,20,22,23,24,25,27,28,29,37,2983])
    rfl (by decide +kernel) ?_
  refine alu ht (v:=rem) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=comp) rfl rfl rfl rfl rfl swapped ?_
  refine alu ht (v:=ind (toInt 64 comp ≤ toInt 64 idx)) rfl rfl rfl rfl rfl (log_le ..) ?_
  refine alu ht (v:=ind (¬nonneg p m ∨ toInt 64 comp ≤ toInt 64 idx)) rfl rfl rfl rfl rfl ?_ ?_
  · exact ind_or (p:=¬nonneg p m) (q:=toInt 64 comp ≤ toInt 64 idx)
  refine branch ht (v:=ind (¬nonneg p m ∨ toInt 64 comp ≤ toInt 64 idx)) rfl rfl rfl ?_ ?_
  · intro _
    refine sel (b':=mailbox c t.2.2.val r.par) ?_ next
    repeat' first | exact True.intro | refine And.intro rfl ?_
  intro active
  refine selected ht r (stage:=128) (bound:=comp) (fun pos => shifted _ _ _ _ (both pos).2) rfl rfl rfl active ?_
  refine sel (b':=mailbox c t.2.2.val r.par) ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr
