import Kernels.SparseAttention.OutputRegs
import Kernels.SparseAttention.GatherRegs

/-! # Empty-denominator initialization, stage base, and final PV wait -/

namespace Lachesis.SparseAttention.Walk
open Front Lachesis.Flow Output

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {b : Regs} {q : Tree}
  {r i n m a : Nat} {live : Bool}

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option pp.maxSteps 200

private noncomputable def normalized (t : Thread k) (r i : Nat) (live : Bool) (a : Nat) : Regs :=
  [(1557,factor live a),(1560,live.toNat)] ++ base t r i ++ dead 0 live

private theorem oZero (h : Setup k d) (low : ∀ x v, b.lookup x = some v → x < 1557)
    (cont : Walk (env k d t) n 1268 m (normalized t r i live a ++ b) q) :
    Walk (env k d t) (n+66) 1202 m (inRegs t r i live a ++ b) q := by
  have ht := h.ofText t
  cases live
  · refine Go.past ht rfl rfl rfl rfl ?_
    iterate 65 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine carry 75 cont low rfl rfl ?_
    repeat' first | refine And.intro rfl ?_ | exact True.intro
  · refine Go.taken ht rfl rfl rfl (show 1 ≠ 0 by decide) ?_
    refine Go.mono (carry 10 cont low rfl rfl ?_) (by omega)
    repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem oStart (h : Setup k d) (hw : wp t < 4) (low : ∀ x v, b.lookup x = some v → x < 1557)
    (cont : Walk (env k d t) n 1287 m
      ((dead 0 live ++ regs t (i%3) 0 live a ++ base t r i) ++ b) q) :
    Walk (env k d t) (n+85) 1202 m (inRegs t r i live a ++ b)
      (Tree.wait t.1 (229464+8*(i%3)) (i/3+1) <|
        Tree.fence (.proxy (.sp .shared)) <| Tree.fence .tcAfter q) := by
  have ht := h.ofText t
  have hl := flag hw
  have sm0 : AluOp.apply (.mulWide 32 false) [i%3,65536] = 65536*(i%3) := by
    rw [a_wide (by omega) (by decide),Nat.mul_comm]
  have sm1 : AluOp.apply (.add 64) [1099511628800,65536*(i%3)] =
      1099511628800+65536*(i%3) := by rw [a_add]; omega
  have sh : AluOp.apply (.shl 32) [t.2,7] = 128*t.2.val := by
    rw [a_shl (P := 128) rfl]; omega
  have cv : AluOp.apply (.cvt 64 32 false) [128*t.2] = 128*t.2.val := by
    rw [a_cvt]; omega
  have mask : AluOp.apply (.and 64) [128*t.2,8064] = 128*(t.2.val%64) := by
    rw [a_and (by rw [mask8064]; omega),mask8064]; omega
  have start : AluOp.apply (.add 64) [1099511628800+65536*(i%3),128*(t.2.val%64)] =
      generic (i%3) t.2 0 := by rw [a_add]; unfold generic adr offset; omega
  have pv : AluOp.apply (.add 32) [adr (8*(i%3)),229464] = adr (229464+8*(i%3)) := by
    rw [a_add]; unfold adr; omega
  have inv : AluOp.apply (.not 1) [live.toNat] = (!live).toNat := by cases live <;> rfl
  refine oZero h low ?_
  refine Go.alu ht rfl rfl rfl rfl rfl sm0 ?_
  iterate 6 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl sm1 ?_
  refine Go.alu ht rfl rfl rfl rfl rfl sh ?_
  refine Go.alu ht rfl rfl rfl rfl rfl cv ?_
  refine Go.alu ht rfl rfl rfl rfl rfl mask ?_
  refine Go.alu ht rfl rfl rfl rfl rfl start ?_
  refine Go.alu ht rfl rfl rfl rfl rfl pv ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine wait h rfl rfl (Gather.disp rfl (by unfold adr; omega)) rfl rfl
    (by unfold smBytes; omega) (response_phase _) ?_
  refine fence h rfl rfl (fence h rfl rfl ?_)
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl inv ?_
  cases live
  · refine carry 91 cont low rfl rfl ?_
    repeat' first | refine And.intro rfl ?_ | exact True.intro
  · refine carry 27 cont low rfl rfl ?_
    repeat' first | refine And.intro rfl ?_ | exact True.intro

end Lachesis.SparseAttention.Walk
