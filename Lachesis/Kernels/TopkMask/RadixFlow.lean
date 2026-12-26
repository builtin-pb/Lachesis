import Kernels.TopkMask.Code
import Kernels.TopkMask.RangeAlu
import Proofs.Kit.Flow.Arith
import Proofs.Kit.Lines

/-! # The digit registers in the decoded instruction stream -/

namespace Lachesis.TopkMask.Radix
open Flow

variable {L Q T : Type} {e : Env Nat L} {P : Plan L Q T}
  {Ok : State → StepOut L → Prop} {K : State → Prop}
  {n m : Nat} {b : Regs} {q : Q} (h : OfText e text.line Site.length 0)
include h

/-- K459–463. Save the clipping predicate for every use through K693. -/
theorem digit_start {t i d : Nat} (ht : t < 1024) (hi : i < 21) (hd : d < 4)
    (lane : b.lookup 16 = some t) (row : b.lookup 68 = some i) (digit : b.lookup 304 = some d)
    (cont : Go e Ok P K n 374 m
      ((310, 24-8*d)::(309, 8*d)::(308, 4*i+d)::(307, 4*i)::(306, ind (255<t))::b) q) :
    Go e Ok P K (n+5) 369 m b q := by
  refine Go.alu (pc := 369) (ns := [t,255]) (w := ind (255<t)) h rfl rfl
    (by simp [vals, opd, lane]) rfl rfl ?_ ?_
  · rw [a_gtu, Nat.mod_eq_of_lt (by omega : t < 2^32)]
    rfl
  refine Go.alu (pc := 370) (ns := [i,2]) (w := 4*i) h rfl rfl
    (by simp [vals, opd, List.lookup_cons, row]) rfl rfl ?_ ?_
  · rw [a_shl (P := 4) (by decide)]
    omega
  refine Go.alu (pc := 371) (ns := [d,4*i]) (w := 4*i+d) h rfl rfl
    (by simp [vals, opd, List.lookup_cons, digit]) rfl rfl ?_ ?_
  · rw [a_add]
    omega
  refine Go.alu (pc := 372) (ns := [d,3]) (w := 8*d) h rfl rfl
    (by simp [vals, opd, List.lookup_cons, digit]) rfl rfl ?_ ?_
  · rw [a_shl (P := 8) (by decide)]
    omega
  exact Go.alu (pc := 373) (ns := [24,8*d]) (w := 24-8*d) h rfl rfl rfl rfl rfl
    (a_sub_nat (by omega) (by decide)) cont

/-- K465–468. The live result in register 316 is the index of the
current global slot. -/
theorem slot {u : Nat} (hu : u < 85) (number : b.lookup 308 = some u)
    (cont : Go e Ok P K n 379 m
      ((316,u%3)::(315,AluOp.apply (.mulLo 32) [u/3,3])::(314,u/3)::
       (313,AluOp.apply (.mulHi 32 false) [u,2863311531])::b) q) :
    Go e Ok P K (n+4) 375 m b q := by
  let hi := AluOp.apply (.mulHi 32 false) [u,2863311531]
  let lo := AluOp.apply (.mulLo 32) [u/3,3]
  refine Go.alu (pc := 375) (ns := [u,2863311531]) (w := hi) h rfl rfl
    (by simp [vals, opd, number]) rfl rfl rfl ?_
  refine Go.alu (pc := 376) (ns := [hi,1]) (w := u/3) h rfl rfl rfl rfl rfl
    (slot_div u hu) ?_
  refine Go.alu (pc := 377) (ns := [u/3,3]) (w := lo) h rfl rfl rfl rfl rfl rfl ?_
  exact Go.alu (pc := 378) (ns := [u,lo]) (w := u%3) h rfl rfl
    (by simp [vals, opd, List.lookup_cons, number]) rfl rfl (slot_rem u hu) cont

/-- K478–482. At the first digit the selection overrides the shift by
32 with zero. Later digits keep precisely the high bytes. -/
theorem mask_setup {d : Nat} (hd : d < 4) (digit : b.lookup 304 = some d)
    (bits : b.lookup 309 = some (8*d))
    (cont : let mask := AluOp.apply (.shl 32) [2^32-1,32-8*d]
            Go e Ok P K n 392 m
              ((325,if d = 0 then 0 else mask)::(324,mask)::(323,2^32-1)::
               (322,32-8*d)::(321,ind (d=0))::b) q) :
    Go e Ok P K (n+5) 387 m b q := by
  let mask := AluOp.apply (.shl 32) [2^32-1,32-8*d]
  refine Go.alu (pc := 387) (ns := [d,0]) (w := ind (d=0)) h rfl rfl
    (by simp [vals, opd, digit]) rfl rfl ?_ ?_
  · rw [setp_s32 (by omega) (by decide)]
    simp [Cmp.test, ind]
  refine Go.alu (pc := 388) (ns := [32,8*d]) (w := 32-8*d) h rfl rfl
    (by simp [vals, opd, List.lookup_cons, bits]) rfl rfl (a_sub_nat (by omega) (by decide)) ?_
  refine Go.alu (pc := 389) (ns := [2^32-1]) (w := 2^32-1) h rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 390) (ns := [2^32-1,32-8*d]) (w := mask) h rfl rfl rfl rfl rfl rfl ?_
  exact Go.alu (pc := 391) (ns := [0,mask,ind (d=0)]) (w := if d=0 then 0 else mask)
    h rfl rfl rfl rfl rfl (a_sel_ind _ _) cont

end Lachesis.TopkMask.Radix

#print axioms Lachesis.TopkMask.Radix.digit_start
#print axioms Lachesis.TopkMask.Radix.slot
#print axioms Lachesis.TopkMask.Radix.mask_setup
