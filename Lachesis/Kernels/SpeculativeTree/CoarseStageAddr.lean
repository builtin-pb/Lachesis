import Kernels.SpeculativeTree.CoarseStageSetup

/-! # Only a single iteration of the copy loop, PCs 28–52

m−1−tid < 512 kills the four-way-unrolled second loop entirely. -/

namespace Lachesis.SpeculativeTree.CoarseStage
open Front Flow

theorem disp32 {b : Regs} {r p q : Nat} {z : Int} (h : b.lookup r = some p)
    (hz : (p : Int) + z = q) (hq : q < 2^32) : opd 0 b (.disp r 32 z) = some q := by
  rw [opd,h]
  exact congrArg some (ofInt_add hz hq)

theorem shift {c : Nat} (hc : c < 1024) : (AluOp.shl 32).apply [c,2] = 4*c := by
  rw [a_shl (P:=4) rfl]; omega

private theorem no_bit {n : Nat} (hn : n < 512) : (AluOp.and 32).apply [n,3072] = 0 := by
  have h : n &&& 3072 < 2^10 := lt_of_le_of_lt Nat.and_le_left (by omega)
  rw [a_and (by omega),← Nat.mod_eq_of_lt h,Nat.and_mod_two_pow,
    show 3072 % 2^10 = 0 by decide,Nat.and_zero]

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 2)
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
    {k j : Nat} {rs : List (Nat × Record)}

def pointers (x : Batch) (t : S.Thread) : Regs :=
  let c := t.2.2.val
  let b := t.2.1.val
  [(11,x.ptr .valid),(12,x.ptr .sums),(33,x.chunks-1-c),
   (42,5132+4*c),(44,3084+4*c),(45,slot x b 1 c),
   (47,1036+4*c),(48,slot x b 0 c),(49,2^32-1)] ++ common x t

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

include H ht in
theorem prepare (hc : t.2.2.val < (calls (t.1.val/3)).chunks)
    (P : T.Walk k j 28 0 (copyRegs (calls (t.1.val/3)) t) rs) :
    T.Walk k (j+25) 53 0 (pointers (calls (t.1.val/3)) t) rs := by
  let x := calls (t.1.val/3)
  let b := t.2.1.val
  let c := t.2.2.val
  let m := x.chunks
  let z := m-1-c
  let i := b*m
  let i' := x.size*m + i
  have h := H.final_text (t:=t) ht
  have hx : x.Inputs S.launches[t.1].ℓ := H.inputs t.1
  have hb : b < x.size := ((H.thread_lt t).2.2 ht).1
  have hcm : c < m := hc
  have hm : m ≤ 512 := hx.width.2.2
  have hs := hx.sizes.2.1
  have hi : i+c < x.size*m ∧ x.size*m ≤ 1024*512 := hx.slot_lt hb hc
  have hz : z < 512 := by unfold z; omega
  have hi' : i' < 2^32 := by unfold i'; omega
  have P := P.alu (ns:=[m,b]) (w:=i) h rfl rfl rfl rfl rfl
    (by rw [a_mul,Nat.mul_comm]; exact Nat.mod_eq_of_lt (show i < 2^32 by omega))
  have P := P.alu (ns:=[x.size,b]) (w:=x.size+b) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (by omega))
  have P := P.alu (ns:=[m,x.size+b]) (w:=i') h rfl rfl rfl rfl rfl
    (by rw [a_mul,Nat.mul_comm,Nat.add_mul]; exact Nat.mod_eq_of_lt hi')
  have P := P.alu (ns:=[c]) (w:=2^32-1-c) h rfl rfl rfl rfl rfl
    (by rw [a_not,Nat.mod_eq_of_lt (by omega)])
  have P := P.alu (ns:=[m,2^32-1-c]) (w:=z) h rfl rfl rfl rfl rfl
    (by rw [a_add]; unfold z; omega)
  have P := P.alu (ns:=[z,3072]) h rfl rfl rfl rfl rfl (no_bit hz)
  have P := P.alu (ns:=[0,3072]) (w:=0) h rfl rfl rfl rfl rfl rfl
  have P := P.alu (ns:=[c]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.branch (w:=0) h rfl rfl rfl
  have P := P.alu (ns:=[z,10]) (w:=0) h rfl rfl rfl rfl rfl
    (by rw [a_shr_div (P:=1024) rfl]; omega)
  have P := P.alu (ns:=[0,1]) (w:=1) h rfl rfl rfl rfl rfl rfl
  have P := P.alu (ns:=[1,3]) (w:=1) h rfl rfl rfl rfl rfl rfl
  have P := P.alu (ns:=[c,2]) h rfl rfl rfl rfl rfl (shift (by omega))
  have P := P.alu (ns:=[5132]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[5132,4*c]) (w:=5132+4*c) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (by omega))
  have P := P.alu (ns:=[3084]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[3084,4*c]) (w:=3084+4*c) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (by omega))
  have P := P.alu (ns:=[c,i']) (w:=slot x b 1 c) h rfl rfl rfl rfl rfl (by
    change (c+i')%2^32 = x.size*m+(i+c)
    unfold i'; omega)
  have P := P.alu (ns:=[1036]) h rfl rfl rfl rfl rfl (a_mov _)
  have P := P.alu (ns:=[1036,4*c]) (w:=1036+4*c) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt (by omega))
  have P := P.alu (ns:=[c,i]) (w:=slot x b 0 c) h rfl rfl rfl rfl rfl (by
    change (c+i)%2^32 = i+c; omega)
  have P := P.alu (ns:=[1]) (w:=2^32-1) h rfl rfl rfl rfl rfl rfl
  have P := P.alu (ns:=[1,10]) (w:=1024) h rfl rfl rfl rfl rfl rfl
  have P := P.alu (ns:=[1024,3072]) (w:=1024) h rfl rfl rfl rfl rfl rfl
  have P := P.alu (ns:=[c,1024]) (w:=(AluOp.or 32).apply [c,1024]) h rfl rfl rfl rfl rfl rfl
  exact P.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.CoarseStage
