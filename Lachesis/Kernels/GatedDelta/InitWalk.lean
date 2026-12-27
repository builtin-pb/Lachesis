import Kernels.GatedDelta.InitTable
import Kernels.GatedDelta.Select
import Proofs.Kit.Flow.Arith

/-! # The three routes to the initialization fence

Warp zero issues all the elections. The winner is the same lane
each time. The other eleven warps skip the entire publication. -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- The only two source operands needed to form the addresses are
the base of dynamic shared memory and the thread number. -/
def firstRegs (t : Thread k) : Regs :=
  [(95,1024), (97,t.2), (101,wp t)]

def seeded (t : Thread k) : Regs :=
  [(155,ln t), (179,adr 304), (181,adr 328), (192,adr 312),
   (213,adr 376), (222,adr 432), (234,adr 448)]

namespace Walk
variable {pc n m : Nat} {q : Tree} {b : Regs}

private theorem lane : AluOp.apply (.and 32) [t.2,31] = ln t := by
  exact a_low (k := 5) rfl (by decide)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.maxSteps 200

theorem otherInit (h : Setup k d) (hw : wp t ≠ 0)
    (low : (firstRegs t ++ b).all (fun z => z.1 < 124) = true)
    (cont : Walk (env k d t) n 355 m (seeded t ++ (firstRegs t ++ b)) q) :
    Walk (env k d t) (n+57) 100 m (firstRegs t ++ b) q := by
  have ht := h.ofText t
  have ne : AluOp.apply (.setp .ne 32 false) [wp t,0] ≠ 0 := by
    have lt := h.wp_lt t
    rw [a_ne, ind_one (by omega)]
    decide
  repeat' first
    | refine Go.alu ht rfl rfl rfl rfl rfl (lane (t := t)) ?_
    | refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    | refine Go.taken ht rfl rfl rfl ne ?_
  refine select 39 124 cont low rfl rfl ?_
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.otherInit
