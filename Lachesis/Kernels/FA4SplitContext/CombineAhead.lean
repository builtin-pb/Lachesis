import Kernels.FA4SplitContext.CombineCopies

/-! # From each unrolled branch to the vector in the ring

Use the actual address computations. The first conversion is unsigned,
the three others signed. The shared displacement wraps at the second
copy site and then rises by 4096 bytes at each site.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow

variable {L Q T : Type} {e : Env Nat L} {Ok : State → StepOut L → Prop}
  {P : Plan L Q T} {K : State → Prop} {n m W : Nat} {b : Regs} {q : Q}

set_option maxHeartbeats 2400000 in
theorem ahead_copy (code : OfText e combine.line 567 W)
    (j : Fin 4) {s t pitch col base sh : Nat} {src dst : List L}
    (hs : s < 9) (atSlot : s%4 = (j.val+3)%4)
    (split : b.lookup (unrolled j).2.1 = some s)
    (stride : b.lookup 4 = some pitch) (lane : b.lookup 209 = some col)
    (piece : b.lookup 198 = some base)
    (stage : b.lookup 184 = some (sh+16*t)) (first : b.lookup 185 = some (sh+16*t+1152))
    (fits : base + (pitch*s+col)*4 < 2^64) (room : sh + ring s t < 2^32)
    (read : e.bytes (.sp .global) 16 16 (base + (pitch*s+col)*4) = some src)
    (write : e.bytes (.sp .shared) 16 16 (sh + ring s t) = some dst)
    (next : ∀ v, ∃ tg q', P.does m q (copiedBytes src dst v) tg m q' ∧
      let r := (unrolled j).2.1
      Go e Ok P K n ((unrolled j).1+9) m
        ((r+6,base+(pitch*s+col)*4)::(r+5,(pitch*s+col)*4)::(r+4,pitch*s+col)::(r+3,s)::b) q') :
    Go e Ok P K (n+5) ((unrolled j).1+4) m b q := by
  have cv : (AluOp.cvt 64 32 (decide (j.val ≠ 0))).apply [s] = s := by
    by_cases h : j.val = 0
    · simp only [h,ne_eq,not_true_eq_false,decide_false,a_cvt]
      omega
    · rw [decide_eq_true h]; exact cvt_s (by omega)
  have mad : (AluOp.madLo 64).apply [pitch,s,col] = pitch*s+col := by
    rw [a_mad,Nat.mod_eq_of_lt (by omega)]
  have shift : (AluOp.shl 64).apply [pitch*s+col,2] = (pitch*s+col)*4 := by
    rw [a_shl (P := 4) (by decide),Nat.mod_eq_of_lt (by omega)]
  have plus : (AluOp.add 64).apply [base,(pitch*s+col)*4] = base+(pitch*s+col)*4 := by
    rw [a_add,Nat.mod_eq_of_lt fits]
  fin_cases j
  all_goals
    simp [unrolled] at split atSlot
    refine Go.alu code rfl rfl ?_ rfl rfl cv ?_
    · simp [vals,opd,split]
    refine Go.alu code rfl rfl ?_ rfl rfl mad ?_
    · simp [vals,opd,List.lookup_cons,stride,lane]
    refine Go.alu code rfl rfl ?_ rfl rfl shift ?_
    · simp [vals,opd]
    refine Go.alu code rfl rfl ?_ rfl rfl plus ?_
    · simp [vals,opd,List.lookup_cons,piece]
    refine copy_step code rfl rfl (.inr rfl) ?_ ?_ read write next
    · exact address rfl (by omega) fits
    · first
      | exact address (x := sh+16*t) (by simp [List.lookup_cons,stage]) (by unfold ring; omega) room
      | exact address (x := sh+16*t+1152) (by simp [List.lookup_cons,first]) (by unfold ring; omega) room

end Lachesis.FA4SplitContext.Combine
