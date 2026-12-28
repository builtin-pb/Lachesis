import Kernels.FA4Backward.Main.Chunks

/-! # One half of the dQ dot product

Each 16-term contribution has a new election. The fifth starts at
the register base and needs no additions to either low half. The
first tests the trip counter before selecting its C operand. -/

namespace Lachesis.Backward.Main.Chunks
open Front Setup Script Lachesis.Flow

set_option maxHeartbeats 200000
set_option maxRecDepth 32768

variable {S : Launches} {D : Setup S} {t : S.Thread} {b : Regs} {v q i loop : Nat}

def dqArgs (loop q : Nat) : Regs :=
  [(if loop = 0 then 871 else 1032,4294967280+8*q),
   (if loop = 0 then 873 else 1029,dqLow 181248 q),
   (if loop = 0 then 872 else 1030,dqLow 148480 q)]

def dqPc (loop i : Nat) := 1167+227*loop+13*i-(if 4 < i then 2 else 0)

def dqIssue (D : Setup S) (t : S.Thread) (loop q i : Nat) :=
  picked D t (dqPc loop i) [.mma (.dq t q i (if i = 0 then q != 0 else true))]

/-- First group at PC 1167 or 1394. Only trip one reads C. -/
theorem dq_first (h : Active D t) (he : block t%2 = 0)
    (hl : loop < 2) (hq : q < 2)
    (hb : Live (874+159*loop) b) (args : Keeps b (dqArgs loop q)) :
    Span t (dqPc loop 0) (dqPc loop 1) v v b b 1 (dqIssue D t loop q 0) := by
  interval_cases loop <;> interval_cases q
  all_goals
    refine Span.pick h rfl rfl rfl rfl (by decide)
      (elect_keep hb (by decide) (by decide) (by decide)) ?_
    intro n m log f done cont
    refine expose hb args ?_
    iterate 9 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine h.dq_mma (i:=0) he hq (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro _ _
    exact Go.sel (restore hb args 9 rfl rfl) (cont _)

end Lachesis.Backward.Main.Chunks
