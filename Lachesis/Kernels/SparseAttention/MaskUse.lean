import Kernels.SparseAttention.MaskUseBits
import Kernels.SparseAttention.SoftStore

/-! # Applying the four mask bytes to the 32 resident scores -/

namespace Lachesis.SparseAttention
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {w : Nat}

namespace MaskUse

def dst (i : Nat) := 243+23*(i/8)+3*(i%8)-(i%8)/7

private def shifted (w s : Nat) := if s = 0 then w else w % 2^32 / 2^s

private theorem shift {s : Nat} (hs : s < 32) (pos : s ≠ 0) :
    AluOp.apply (.shr 32 false) [w,s] = shifted w s := by
  rw [a_shr,Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : s < 2^32),show Nat.min s 32 = s from Nat.min_eq_left hs.le,shifted,if_neg pos]

private theorem cvt (s : Nat) :
    AluOp.apply (.cvt 16 32 false) [shifted w s] =
      shifted w s % 2^16 := by
  rw [a_cvt]; omega

private theorem test {s i : Nat} (h : s+i < 32) :
    (shifted w s).testBit i = w.testBit (s+i) := by
  unfold shifted
  split
  · subst s; simp
  rw [Nat.testBit_div_two_pow,Nat.add_comm i s,Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and]

private theorem lowAt (s : Nat) (hs : s < 32) (x : Nat) :
    AluOp.apply .selp [x,negInf,AluOp.apply (.setp .ne 32 false)
      [AluOp.apply (.and 32) [shifted w s,1],0]] =
      if w.testBit s then x else negInf := by
  rw [first,test (by omega),Nat.add_zero]

private theorem innerAt (s i : Nat) (hs : s < 25) (hi : i < 7) (x : Nat) :
    AluOp.apply .selp [negInf,x,AluOp.apply (.setp .eq 16 false)
      [AluOp.apply (.and 16) [shifted w s % 2^16,2^i],0]] =
      if w.testBit (s+i) then x else negInf := by
  rw [middle _ _ (by omega : i < 16),Nat.testBit_mod_two_pow,
    decide_eq_true (by omega : i < 16),Bool.true_and,test (by omega)]

private theorem highAt (s : Nat) (hs : s < 25) (x : Nat) :
    let a := if s = 0 then w else AluOp.apply (.bfe 32 true) [w,s,8]
    AluOp.apply .selp [negInf,x,AluOp.apply (.setp .gt 16 true)
      [AluOp.apply (.cvt 16 8 true) [a],65535]] =
      if w.testBit (s+7) then x else negInf := by
  dsimp only
  rw [sign]
  split
  · subst s; rfl
  · rw [bfe _ hs]

private theorem topAt (x : Nat) :
    AluOp.apply .selp [negInf,x,AluOp.apply (.setp .gt 32 true)
      [w,4294967295]] = if w.testBit 31 then x else negInf := by
  rw [last]

end MaskUse

def masked (w : Nat) (f : Nat → Nat) : Regs :=
  (List.range 32).map fun i => (MaskUse.dst i, if w.testBit i then f i else negInf)

namespace Walk
open MaskUse

private theorem unpack16 {b : Regs} {q : Tree} {n m : Nat}
    (h : Setup k d) (word : b.lookup 227 = some w)
    (cont : Walk (env k d t) n 238 m
      ((238,shifted w 16 % 2^16)::(237,bits w 0 16)::b) q) :
    Walk (env k d t) (n+1) 237 m b q := by
  have T := h.ofText t
  have hv : opd 0 b (.reg 227) = some w := word
  let v := w
  refine Go.silent (pc' := 238) T rfl
    (show line 237 = (none,.unpack 16 [237,238] (.reg 227)) by rfl) (fun _ _ => rfl)
    (fun s hs => ⟨.all,.all,⟨[],[]⟩,((s.set 237 (bits v 0 16)).set 238 (bits v 16 16)).adv,
      by rw [Instr.step,hs.kn.opd T hv]; rfl⟩) ?_
  rintro s _ _ hs ⟨_,_,hc⟩
  rw [Instr.step,hs.kn.opd T hv] at hc
  cases hc
  rw [show shifted w 16 % 2^16 = bits w 16 16 by unfold shifted bits; simp; omega] at cont
  exact ⟨rfl,_,((hs.set _ _).set _ _).next,cont⟩

local macro "take_bit" T:term:max eq:term:max : tactic =>
  `(tactic| (
    iterate 2 refine Go.alu $T rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu $T rfl rfl rfl rfl rfl $eq ?_))

local macro "seven" T:term:max lo:term:max mid:term:max s:term:max : tactic =>
  `(tactic| (
    take_bit $T ($lo $s (by decide) _)
    take_bit $T ($mid $s 1 (by decide) (by decide) _)
    take_bit $T ($mid $s 2 (by decide) (by decide) _)
    take_bit $T ($mid $s 3 (by decide) (by decide) _)
    take_bit $T ($mid $s 4 (by decide) (by decide) _)
    take_bit $T ($mid $s 5 (by decide) (by decide) _)
    take_bit $T ($mid $s 6 (by decide) (by decide) _)))

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

theorem maskUse (h : Setup k d) {b : Regs} {f : Nat → Nat} {q : Tree} {n m : Nat}
    (live : ∀ x v, b.lookup x = some v → x < 228)
    (src : ∀ i < 32, b.lookup (139+i) = some (f i)) (word : b.lookup 227 = some w)
    (cont : Walk (env k d t) n 332 m (masked w f ++ b) q) :
    Walk (env k d t) (n+104) 228 m b q := by
  have T := h.ofText t
  let args := (227,w)::((List.range 32).map fun i => (139+i,f i))
  have known : Keeps b args :=
    ⟨word,keptMap (b := b) (xs := List.range 32) (f := fun i => (139+i,f i))
      fun i hi => src i (List.mem_range.mp hi)⟩
  have lo := lowAt (w := w)
  have mid := innerAt (w := w)
  have hi := highAt (w := w)
  have narrow := cvt (w := w)
  refine expose args live known fun live' back => ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (narrow 0) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (shift (s := 8) (by decide) (by decide)) ?_
  iterate 2 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (narrow 8) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (shift (s := 16) (by decide) (by decide)) ?_
  iterate 2 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine unpack16 h (w := w) rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (shift (s := 24) (by decide) (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (narrow 24) ?_
  seven T lo mid 0
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (hi 0 (by decide) _) ?_
  seven T lo mid 8
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (hi 8 (by decide) _) ?_
  seven T lo mid 16
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (hi 16 (by decide) _) ?_
  seven T lo mid 24
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (topAt _) ?_
  refine carry 105 (back cont) live' rfl rfl ?_
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.SparseAttention
