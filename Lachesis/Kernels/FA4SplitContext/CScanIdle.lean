import Kernels.FA4SplitContext.CScanRounds
import Kernels.FA4SplitContext.CombineOutput

/-! # C98–159. Excess blocks terminate after one loop test

The scan saturates at the packed query total. An idle block takes
the branch past the second scan, with x+1 as the stopping sentinel.
-/

namespace Lachesis.FA4SplitContext.CScan
open Front Lachesis.Flow Prepare

variable {L : Type} {e : Env Reg L} {m tid x : Nat}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e combine.line 567 0) (H : Host c p f a)

include H text in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem end_at (hx : x < a.ℓ.grid.1) (ended : 2*c.queries ≤ x) :
    Walk e 25 59 m (scanned c tid x e.lane) [Combine.exitEvent] := by
  have lim := (Combine.tail H hx).2.2
  have cap := H.batch_le
  have once : AluOp.apply (.setp .le 32 true) [x+1,x] = 0 := by
    simp only [setp_s32 (hx:=lim) (hy:=show x < 2^31 by omega),Cmp.test,decide_eq_true_eq]
    split <;> omega
  refine Go.alu (pc:=59) (w:=0) text rfl rfl rfl rfl rfl
    (by rw [a_gts,toInt_small (by omega),toInt_small (by omega),ind_zero (by omega)]) ?_
  refine Go.alu (pc:=60) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=61) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=62) text rfl rfl rfl rfl ?_
  refine Go.alu (pc:=63) (w:=x+1) text rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu (pc:=64) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=65) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=66) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=67) (w:=31) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=68) (w:=1) text rfl rfl rfl rfl rfl
    (by rw [a_ges,toInt_small (by omega),toInt_small (by omega),ind_one (by omega)]) ?_
  refine Go.alu (pc:=69) (w:=c.batch) text rfl rfl rfl rfl rfl
    (by rw [min32 true (by decide) (by omega),min_eq_right (by omega)]) ?_
  refine Go.alu (pc:=70) text rfl rfl rfl rfl rfl (a_mov (x+1)) ?_
  refine Go.taken (pc:=71) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=109) text rfl rfl rfl rfl rfl once ?_
  refine Go.alu (pc:=110) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=111) text rfl rfl rfl rfl ?_
  refine Go.alu (pc:=112) (w:=1) text rfl rfl rfl rfl rfl (by rw [a_ges,ind_one le_rfl]) ?_
  refine Go.alu (pc:=113) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=114) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=115) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=116) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=144) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=145) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  exact Combine.finish (n:=0) text

end Lachesis.FA4SplitContext.CScan

#print axioms Lachesis.FA4SplitContext.CScan.end_at
