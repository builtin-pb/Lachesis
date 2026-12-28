import Kernels.FA4SplitContext.CorrClip
import Kernels.FA4SplitContext.CorrPrefix
import Kernels.FA4SplitContext.CorrStore
import Kernels.FA4SplitContext.CorrLane

/-! # The branch shared by the sixteen vector groups

The first six guards in a half recompute the lane-relative count.
Guards six and seven reuse the last such count. Each compares to one
plus the group offset, so a successful comparison admits all stripes. -/

namespace Lachesis.FA4SplitContext.Corr
open Front Flow Rows
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {H : History c S p f a}
  {t : S.Thread} {n pc d x j stage off : Nat} {b b' : Regs}

namespace Rows

def sign (r : Rows c) := ind (nonneg r.prefixQ r.job.m)

def take (r : Rows c) (stage : Nat) := allowance stage r.prefixQ r.job.m r.count

def rest (r : Rows c) (tid stage : Nat) := left stage r.prefixQ r.job.m r.count (bank tid)

def lo (r : Rows c) (tid : Nat) : Regs :=
  (4566,r.sign)::(4558,limit c.queries r.prefixQ r.extent)::(4556,r.partBase tid)::r.registers tid

def hi (r : Rows c) (tid : Nat) : Regs :=
  (5196,r.page tid 128)::r.lo tid

def loTail (r : Rows c) (tid : Nat) := (4651,r.rest tid 0)::r.lo tid
def hiTail (r : Rows c) (tid : Nat) := (5303,r.rest tid 128)::r.hi tid

def loIds := 4566::4558::4556::ids
def hiIds := 5196::loIds

theorem capped (r : Rows c) (stage : Nat) :
    AluOp.apply (.cvt 32 64 false) [clip stage r.count] = clip stage r.count := by
  have := clip_count stage r.count
  rw [a_cvt]
  omega

theorem chosen (r : Rows c) (stage : Nat) :
    AluOp.apply .selp [clip stage r.count,0,r.sign] = r.take stage := by
  rw [sign,a_sel_ind]
  rfl

end Rows

theorem gate (ht : t.1.val = 1) (r : Rows c)
    (st : stage = 0 ∨ stage = 128) (ho : off ≤ 112)
    (hp : Nat.blt (pc+1) 5309)
    (cmp : forward.line pc = (none,.alu (.setp .lt 32 true) d [.reg x,.imm (off+1)]))
    (code : forward.line (pc+1) = (some (d,true),.bra j))
    (loc : b.lookup x = some (r.rest t.2.2.val stage))
    (saved : Keeps ((d,ind (toInt 32 (r.rest t.2.2.val stage) < toInt 32 (off+1)))::b) b')
    (next : Proof H t n j b')
    (pass : nonneg r.prefixQ r.job.m →
      r.base + (stage+off+bank t.2.2.val) < c.queries → Proof H t n (pc+2) b') :
    Proof H t n pc b := by
  let pred := toInt 32 (r.rest t.2.2.val stage) < toInt 32 (off+1)
  have lim := Nat.blt_eq.mp hp
  refine alu ht (v:=ind pred) (Nat.blt_eq.mpr (by omega)) cmp
    (ns:=[r.rest t.2.2.val stage,off+1]) ?_ rfl rfl (a_lts ..) ?_
  · simp [vals,opd,loc]
  refine branch ht (v:=ind pred) hp code (by simp) (fun _ => sel saved next) ?_
  intro yes
  obtain ⟨pos,room⟩ := guard_pass (p:=r.prefixQ) (m:=r.job.m) (x:=r.count)
    st (show bank t.2.2.val < 16 by unfold bank; omega) ho (ind_eq.mp yes)
  exact sel saved (pass pos (fits_rows H.contract.queries_le pos (l:=r.extent) room))

theorem group_mad (r : Rows c) {tid stage off : Nat} (pos : 0 < off) :
    AluOp.apply (.madLo 64) [2048,4*off,r.page tid stage] = r.group tid stage off := by
  rw [a_mad,Nat.add_comm,Rows.group,if_neg pos.ne']
  rfl

theorem group_add (r : Rows c) {tid stage off : Nat} (pos : 0 < off) :
    AluOp.apply (.add 64) [r.page tid stage,2048*(4*off)] = r.group tid stage off := by
  rw [Rows.group,if_neg pos.ne']
  rfl

end Lachesis.FA4SplitContext.Corr
