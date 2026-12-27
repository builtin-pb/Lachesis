import Kernels.GatedDelta.Prologue
import Kernels.GatedDelta.Control
import Kernels.GatedDelta.Joins
import Kernels.GatedDelta.HostBuffers
import Kernels.GatedDelta.ProtocolTrace

/-! # Interfaces of the six roles

A tree starts with the first instruction specific to the role. Its
walk is parametric in the three or thirty-five prior warp meetings,
and includes all instructions from there up to and including exit.
The budget charges one body length to a task, one to each of its
chunks, and one to the drain. -/

namespace Lachesis.GatedDelta
open Front Flow

def budget (k : KLaunch) (c : Nat) :=
  (tasks k c + prior k c (tasks k c) + 1) * Site.length

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

namespace Role

def pc : Role → Nat
  | .inverse => 364 | .state => 2141 | .first => 3894 | .second => 4606
  | .loader => 5306 | .output => 6426

def regs (r : Role) (t : Thread k) : Regs :=
  let base := [(294,0),(293,0)] ++ ready t
  match r with
  | .inverse => base
  | _ => [(2304,adr 560),(2303,work k t.1 0)] ++ base

structure Path (d : KDecoded) (t : Thread k) (r : Role) (q : Tree) : Prop where
  walk : ∀ m, Walk (env k d t) (budget k t.1) r.pc m (r.regs t) q
  project : Tree.Projects q (Protocol.trace k t.1 (wp t) (ln t) (decide (elected t)))

end Role

/-- Warps reaching this test have already finished their tasks. -/
theorem Walk.leave (h : Setup k d) {n m : Nat} {b : Regs} (hw : wp t ≠ 11)
    (reg : b.lookup 101 = some (wp t)) :
    Walk (env k d t) (n+4) 6424 m b Tree.quit := by
  have ht := h.ofText t
  have ne : AluOp.apply (.setp .ne 32 false) [wp t,11] ≠ 0 := by
    have lt := h.wp_lt t
    rw [a_ne,ind_one (by omega)]
    decide
  refine Go.alu ht rfl rfl (ns := [wp t,11]) ?_ rfl rfl rfl ?_
  · simp [vals,opd,reg]
  refine Go.taken ht rfl rfl rfl ne ?_
  exact Walk.quit h rfl rfl

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.leave
