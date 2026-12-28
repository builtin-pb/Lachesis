import Kernels.FA4SplitContext.Partition
import Proofs.Kit.Flow.Arith
import Proofs.Kit.Flow.Rules

/-! # P137–155, the conversion from work to live split count

Each premise is what a single instruction gives. In particular a NaN
result with arbitrary payload cannot enter the quota, and the signed
integer quotient is corrected for a remainder exactly when needed. -/

namespace Lachesis.FA4SplitContext
open Front Flow
open Lachesis.Float (f32)

theorem max_one {x : Nat} (hx : x < 2^31) :
    AluOp.apply (.max 32 true) [x, 1] = max 1 x := by
  simp only [AluOp.apply, Cmp.on, Cmp.test, toInt_small hx,
    toInt_small (show 1 < 2^31 by decide), Nat.mod_eq_of_lt (show x < 2^32 by omega),
    Nat.mod_eq_of_lt (show 1 < 2^32 by decide), ↓reduceIte, decide_eq_true_eq]
  split <;> omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem Call.quota_of_gives {w r53 r54 p12 r55 r56 r57 r58 r59 r60 r61 : Nat}
    (lo : 127 ≤ w) (hi : w ≤ 8192)
    (e137 : (AluOp.fcvt (.int 32 true) f32 1 1 .rn false false false).gives [148] r53)
    (e138 : (AluOp.flt .fma f32 1 .rn false false).gives [r53, 0x3c000000, 0x3a83126f] r54)
    (e139 : (AluOp.fsetp ⟨true,true,false,false⟩ f32 false 1).gives [r54, 0x3f8ccccd] p12)
    (e140 : AluOp.selp.gives [0x3f8ccccd, r54, p12] r55)
    (e141 : (AluOp.fcvt (.int 32 true) f32 1 1 .rn false false false).gives [w] r56)
    (e142 : (AluOp.flt .mul f32 1 .rn false false).gives [r55, r56] r57)
    (e143 : (AluOp.flt .mul f32 1 .rn false false).gives [r57, 0x41800000] r58)
    (e144 : (AluOp.flt .div f32 1 .rn false false).gives [r58, r53] r59)
    (e145 : (AluOp.fint 32 32 true f32 .rz false).gives [r59] r60)
    (e146 : (AluOp.max 32 true).gives [r60, 1] r61) :
    r61 = quota w := by
  rw [gives_apply] at e137 <;> try rfl
  change r53 = 0x43140000 at e137
  subst r53
  rw [gives_apply] at e138 <;> try rfl
  change r54 = 0x3f9420c5 at e138
  subst r54
  rw [gives_apply] at e139 <;> try rfl
  change p12 = 0 at e139
  subst p12
  rw [gives_apply] at e140 <;> try rfl
  change r55 = 0x3f9420c5 at e140
  subst r55
  obtain ⟨⟨small,big⟩,u,v,x,y⟩ := quota_certificate w lo hi
  rw [gives_apply (Option.isNone_iff_eq_none.mp u)] at e141
  subst r56
  rw [gives_apply (Option.isNone_iff_eq_none.mp v)] at e142
  subst r57
  rw [gives_apply (Option.isNone_iff_eq_none.mp x)] at e143
  subst r58
  rw [gives_apply (Option.isNone_iff_eq_none.mp y)] at e144
  let z := fltInt 32 true f32 .rz false r59
  have eq : max 1 z.toNat = quota w := by
    dsimp only [z]
    rw [e144]
    rfl
  have hz : z = (z.toNat : Int) := by omega
  have size : z.toNat < 2 ^ 31 := by omega
  rw [gives_apply] at e145 e146 <;> try rfl
  rw [e146, e145]
  change AluOp.apply (.max 32 true) [ofInt 32 z, 1] = _
  rw [hz, ofInt_nat (by omega), max_one size, eq]

private theorem ceiling {n t : Nat} (ht : 0 < t) :
    n / t + (if n = t * (n / t) then 0 else 1) = (n + t - 1) / t := by
  have low := Nat.div_mul_le_self n t
  have high := (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self (n / t))
  rw [Nat.succ_mul] at high
  rw [Nat.mul_comm t (n/t)]
  symm
  rw [Nat.div_eq_iff ht]
  split <;> simp only [Nat.add_zero, Nat.succ_mul, Nat.add_mul, Nat.one_mul] <;> omega

set_option maxHeartbeats 900000 in
theorem Host.count_of_gives {c : Call} {p f a : Launched} (H : Host c p f a)
    {b r62 r63 p13 p14 p15 r64 r65 r66 r69 : Nat} (hb : b < c.batch)
    (e147 : (AluOp.div 32 true).gives [c.n b, Call.quota c.work] r62)
    (e148 : (AluOp.mulLo 32).gives [Call.quota c.work, r62] r63)
    (e149 : (AluOp.setp .ne 32 false).gives [c.n b, r63] p13)
    (e150 : (AluOp.setp .gt 32 true).gives [c.n b, 4294967295] p14)
    (e151 : (AluOp.and 1).gives [p14, p13] p15)
    (e152 : AluOp.selp.gives [1, 0, p15] r64)
    (e153 : (AluOp.add 32).gives [r62, r64] r65)
    (e154 : (AluOp.min 32 true).gives [r65, c.splits] r66)
    (e155 : (AluOp.max 32 true).gives [r66, 1] r69) :
    r69 = c.count b := by
  have hn : c.n b ≤ 1024 := by
    have hbnd : c.k (b+1) ≤ c.k c.batch := (H.prefix_mono hb le_rfl).2
    have : c.k c.batch ≤ 65536 := H.selection.2.2.2.2
    unfold Call.n Call.nk
    omega
  have hs := H.splits_bounds.2
  obtain ⟨ht,ht'⟩ := H.quota_bounds
  unfold Call.count
  generalize Call.quota c.work = t at *
  generalize c.n b = n at *
  have nq := Nat.div_le_self n t
  have prod : t * (n/t) ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  rw [gives_apply (div_ok (w:=32) (y:=t) (by omega))] at e147
  change r62 = ofInt 32 ((toInt 32 n).tdiv (toInt 32 t)) at e147
  rw [toInt_small (x:=n) (by omega), toInt_small (x:=t) (by omega), ← Int.ofNat_tdiv,
    ofInt_nat (by omega)] at e147
  rw [gives_apply] at e148 e149 e150 e151 e152 e153 e154 e155 <;> try rfl
  rw [e147, a_mul, Nat.mod_eq_of_lt (by omega)] at e148
  rw [e148, a_ne, Nat.mod_eq_of_lt (show n < 2^32 by omega),
    Nat.mod_eq_of_lt (show t * (n/t) < 2^32 by omega)] at e149
  rw [a_gts, toInt_small (x:=n) (by omega), show toInt 32 4294967295 = -1 by decide,
    ind_one (by omega)] at e150
  have inc : r64 = if n = t * (n/t) then 0 else 1 := by
    rw [e152, e151, e150, e149]
    unfold ind
    by_cases test : n = t * (n/t)
    · rw [if_neg (not_not.mpr test), if_pos test] <;> rfl
    · rw [if_pos test, if_neg test] <;> rfl
  have small : r64 ≤ 1 := by rw [inc]; split <;> omega
  rw [a_add, e147, Nat.mod_eq_of_lt (by omega)] at e153
  have size : r65 < 2^31 := by omega
  rw [min32 true size (by omega)] at e154
  rw [e155, max_one (by omega), e154, e153, inc, ceiling (by omega), min_comm]

end Lachesis.FA4SplitContext
