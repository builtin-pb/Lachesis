import Kernels.FA4SplitContext.CorrLo
import Kernels.FA4SplitContext.CorrHi
import Kernels.FA4SplitContext.CorrHalf
import Kernels.FA4SplitContext.CorrBase
import Kernels.FA4SplitContext.CorrLog
import Kernels.FA4SplitContext.CorrFirst
import Kernels.FA4SplitContext.CorrGlobal

/-! # Confinement on all correction paths

Each body visit either skips the partial vector or visits both groups
of guarded writes. It then visits both log guards. A new visit is
possible on exactly one back edge, after the mailbox wait and read. -/
namespace Lachesis.FA4SplitContext.Corr
open Front Flow Rows

set_option maxRecDepth 49152 in
set_option maxHeartbeats 2600000 in
private theorem preserved₂ : zone 4636 5051 (4658::Rows.loIds) = true := by decide +kernel

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {n : Nat} (ht : t.1.val = 1)
include ht

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
theorem vectors (r : Rows c) (next : Proof H t n 5244 (r.registers t.2.2.val)) :
    Proof H t n 3548 (r.registers t.2.2.val) := by
  let tid := t.2.2.val
  refine fork ht rfl rfl next ?_
  refine point ht r ?_
  refine begin_lo ht r ?_
  refine lo_groups ht r ?_
  refine alu ht (v:=tid) rfl rfl rfl rfl rfl rfl ?_
  refine skip ht rfl preserved₂ ?_
  refine alu ht (v:=bank tid*8) rfl rfl rfl rfl rfl (mask (Tile.limits H ht).2) ?_
  refine alu ht (v:=bank tid) rfl rfl rfl rfl rfl (shr8 tid) ?_
  refine sel (b':=(5129,bank tid)::r.lo tid) ?_ ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  refine skip ht (j:=5090) (ds:=5129::loIds) rfl (by decide +kernel) ?_
  refine begin_hi ht r ?_
  refine hi_groups ht r ?_
  refine sel (b':=r.registers tid) ?_ ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  exact skip ht (ds:=Rows.ids) rfl (by decide +kernel) next

theorem visits (R : Receipt H t) (n : Nat) : Visits H t n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply enter ht
    intro r
    exact vectors ht r (logs ht r (reply ht R ih))

theorem path (R : Receipt H t) (n : Nat) :
    Proof H t n 3321 (start c t.2.2.val t.2.1.val) :=
  first ht (visits ht R n)

end Lachesis.FA4SplitContext.Corr

#print axioms Lachesis.FA4SplitContext.Corr.path
