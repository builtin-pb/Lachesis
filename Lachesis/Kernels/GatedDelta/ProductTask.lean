import Kernels.GatedDelta.ProductArgs
import Kernels.GatedDelta.Tasks
import Kernels.GatedDelta.ProtocolSchedule

/-! # What the four service warps share before their first task and between tasks -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {c i n m : Nat}

/-- The arguments and names that the service warps read. -/
def held (t : Thread k) : Regs :=
  [(95,1024),(101,wp t),(0,t.2),(1,t.1),(2,k.nctas),(3,1),(4,1),(7,0),
   (12,0),(13,0),(16,0),(20,0),(23,0),(27,0),(30,0),(34,0),(37,0),(41,0),(46,0),(47,0),(52,0),(53,0),(58,0),(59,0),
   (60,1572864),(61,2097152),(62,2621440),(63,Arr.gate.addr k),(64,Arr.beta.addr k),(65,3670016),(66,Arr.cu.addr k),
   (80,(k.arg 24).field 8 1),(81,(k.arg 24).field 9 1),(82,(k.arg 24).field 4 4),(83,B k),
   (84,(k.arg 25).field 8 1),(85,(k.arg 25).field 9 1),(86,(k.arg 25).field 4 4),(87,(k.arg 25).field 0 4),
   (88,Arr.q.addr k),(89,Arr.key.addr k),(90,Arr.v.addr k),(91,T k),(92,Arr.out.addr k),
   (2303,work k t.1 0),(2304,adr 560)]

set_option maxHeartbeats 1600000 in
/-- What a service warp has at its first line. -/
theorem Setup.held (h : Setup k d) {r : Role} (hr : r ≠ .inverse) (t : Thread k) :
    Keeps (r.regs t) ((103,t.1.val) :: GatedDelta.held t) := by
  have f (i o : Nat) (hi : i ∈ [0,1,2,4] := by decide) (ho : o = 1 ∨ o = 2 := by decide) :
      some (activeFlag k i o) = some 0 := congrArg some (h.flag_zero hi ho)
  have g (i o : Nat) (hi : i ∈ [0,1,2,4] := by decide) (ho : o = 16 ∨ o = 24 := by decide) :
      some (descriptorHalf k i o) = some 0 := congrArg some (h.mask_zero hi ho)
  rw [show r.regs t = Role.first.regs t by cases r <;> first | rfl | exact (hr rfl).elim]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,g 0 24,g 0 16,f 4 2,f 4 1,f 2 2,f 2 1,f 1 2,f 1 1,f 0 2,f 0 1,
    g 1 24,g 1 16,g 2 24,g 2 16,g 4 24,g 4 16,?_⟩
  repeat' first | exact True.intro | refine And.intro rfl ?_ | refine And.intro (congrArg some h.host.height) ?_

namespace Setup
variable (h : Setup k d)
include h

/-- The five lines that divide a task by 32. -/
theorem div32 (hn : n < B k * 32)
    (hm : m = AluOp.apply (.mulHi 32 false) [n,(k.arg 25).field 4 4] ∨ m = AluOp.apply (.mulHi 32 false) [(k.arg 25).field 4 4,n]) :
    AluOp.apply (.shr 32 false) [AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [AluOp.apply (.sub 32) [n,m],
      AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 8 1]],m],AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 9 1]] = n/32 := by
  have := h.batch_le
  have := h.total_le
  exact h.host.dividers.2.quot hn (by omega) (cvt_field rfl) (cvt_field rfl) hm rfl rfl rfl rfl

theorem mod32 (hn : n < B k * 32) :
    AluOp.apply (.sub 32) [n,AluOp.apply (.mulLo 32) [n/32,(k.arg 25).field 0 4]] = n%32 := by
  have := h.batch_le
  have := h.total_le
  exact h.host.dividers.2.remainder (by omega) rfl rfl rfl

/-- The remainder by the number of prompts, which changes nothing. -/
theorem modB (hn : n < B k)
    (hm : m = AluOp.apply (.mulHi 32 false) [n,(k.arg 24).field 4 4] ∨ m = AluOp.apply (.mulHi 32 false) [(k.arg 24).field 4 4,n]) :
    AluOp.apply (.sub 32) [n,AluOp.apply (.mulLo 32) [AluOp.apply (.shr 32 false) [AluOp.apply (.add 32)
      [AluOp.apply (.shr 32 false) [AluOp.apply (.sub 32) [n,m],AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 8 1]],m],
      AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 9 1]],B k]] = n := by
  have := h.batch_le
  have := h.total_le
  have q := h.host.dividers.1.quot hn (by omega) (cvt_field rfl) (cvt_field rfl) hm rfl rfl rfl rfl
  exact (h.host.dividers.1.remainder (by omega) q rfl rfl).trans (Nat.mod_eq_of_lt hn)

end Setup

theorem Setup.seqValue (h : Setup k d) (hc : c < k.nctas) (hi : i < tasks k c) {m m' : Nat} :
    let q := AluOp.apply (.shr 32 false) [AluOp.apply (.add 32) [AluOp.apply (.shr 32 false)
      [AluOp.apply (.sub 32) [task k c i,m],AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 8 1]],m],
      AluOp.apply (.cvt 32 16 false) [(k.arg 25).field 9 1]]
    (m = AluOp.apply (.mulHi 32 false) [task k c i,(k.arg 25).field 4 4] ∨
      m = AluOp.apply (.mulHi 32 false) [(k.arg 25).field 4 4,task k c i]) →
    (m' = AluOp.apply (.mulHi 32 false) [q,(k.arg 24).field 4 4] ∨
      m' = AluOp.apply (.mulHi 32 false) [(k.arg 24).field 4 4,q]) →
    AluOp.apply (.sub 32) [q,AluOp.apply (.mulLo 32) [AluOp.apply (.shr 32 false) [AluOp.apply (.add 32)
      [AluOp.apply (.shr 32 false) [AluOp.apply (.sub 32) [q,m'],AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 8 1]],m'],
      AluOp.apply (.cvt 32 16 false) [(k.arg 24).field 9 1]],B k]] = seqNo k c i := by
  intro q hm
  rw [show q = seqNo k c i from h.div32 ((h.task_iff hc).mpr hi) hm]
  exact h.modB (h.seq_lt hc hi)

theorem first_task (c : Nat) : c = task k c 0 := by simp [task]

/-- The steps left before task `i`: one length of the text for each task and each chunk. -/
def left (k : KLaunch) (c i : Nat) := (tasks k c - i + (prior k c (tasks k c) - prior k c i)) * Site.length

theorem left_step (k : KLaunch) (c : Nat) (hi : i < tasks k c) :
    left k c i = left k c (i+1) + (1 + chunks k c i) * Site.length := by
  have := Protocol.orderedPrior k c hi
  unfold left
  rw [← Nat.add_mul]
  congr 1
  simp only [prior] at *
  omega

theorem budget_left (k : KLaunch) (c : Nat) : budget k c = left k c 0 + Site.length := by
  simp only [budget,left,prior,Nat.sub_zero,Nat.succ_mul]

end Lachesis.GatedDelta
