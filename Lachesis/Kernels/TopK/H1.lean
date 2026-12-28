import Kernels.TopK.D9

/-! # After the finder: the scatter, or RECOVER1 where the margin's bin holds more than 2,048 of the row -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}

/-- The least number in half precision of the bin `b`, its bits. -/
def bh (b : Nat) : Nat := AluOp.selp.apply [(AluOp.not 16).apply [(AluOp.shl 16).apply [(AluOp.cvt 16 32 false).apply [b], 6]], (AluOp.and 16).apply [(AluOp.shl 16).apply [(AluOp.cvt 16 32 false).apply [b], 6], 32704], (AluOp.setp Cmp.eq 16 false).apply [(AluOp.and 16).apply [(AluOp.cvt 16 32 false).apply [b], 512], 0]]
/-- The bin's exponent is all ones; is zero, or the bin is no positive score's; neither of the two. -/
def c1 (b : Nat) : Nat := (AluOp.setp Cmp.eq 16 false).apply [(AluOp.and 16).apply [bh b, 31744], 31744]
def cX (b : Nat) : Nat := (AluOp.and 32).apply [(AluOp.xor 32).apply [(AluOp.shl 32).apply [b, 6], AluOp.selp.apply [4294967295, 0, (AluOp.setp Cmp.eq 32 false).apply [(AluOp.and 32).apply [b, 512], 0]]], 31744]
def c2 (b : Nat) : Nat := (AluOp.or 1).apply [(AluOp.setp Cmp.lt 32 false).apply [b, 512], (AluOp.setp Cmp.eq 32 false).apply [cX b, 0]]
def c3 (b : Nat) : Nat := (AluOp.and 1).apply [(AluOp.setp Cmp.gt 32 false).apply [b, 511], (AluOp.setp Cmp.ne 32 false).apply [cX b, 0]]
/-- The exact key of a number's 32 bits. -/
def kx (y : Nat) : Nat := AluOp.selp.apply [(AluOp.or 32).apply [y, 2147483648], (AluOp.not 32).apply [y], (AluOp.setp Cmp.gt 32 true).apply [y, 4286578688]]
/-- Where the probe's sub-bins begin. -/
def bs' (y : Nat) : Nat := (AluOp.add 32).apply [(AluOp.max 32 false).apply [kx y, 8192], 4294959104]
abbrev cvB : AluOp := .fcvt (CvtSrc.flt Float.f16) Float.f32 1 1 Float.Mode.rn false false false

section
variable {t : Thread k}
/-- RECOVER1's way, from where it parts from the scatter's: `b0` is the margin's bin, and the word behind it, `ab`, says how many of the row lie above it. -/
def recH (F L s n g b0 : Nat) : Tree := .act (.ld (.sp .shared) 4 1 (win k t + 1668)) fun a => .act (.pick cvB [bh b0]) fun a1 =>
  let one : Tree := T11538 (t := t) F L s n b0 g (a.getD 0 0) ((AluOp.sub 32).apply [2048, a.getD 0 0]) (bs' (a1.getD 0 0)) 1 0 b0
  br (c1 b0) (br (c2 b0) (T10903 (t := t) F F L s n b0 ((AluOp.sub 32).apply [2048, a.getD 0 0]) (bs' (a1.getD 0 0)) (v2 k t) g) one) one
set_option maxRecDepth 100000 in
theorem T2172_next' {F L s n g : Nat} : (T2172 (t := t) F L s n g).next [] = .act (.ld (.sp .shared) 4 4 (win k t + 1664)) fun a => br ((AluOp.setp Cmp.gt 32 false).apply [a.getD 2 0, 2048]) (br ((AluOp.setp Cmp.eq 32 false).apply [g, 0]) (T2195 (t := t) F F s n g (a.getD 0 0) 0) (T2686 (t := t) F s)) (recH (t := t) F L s n g (a.getD 0 0)) := rfl
/-- PROBE1 when its sub-bins are cleared. -/
def prB (F L s n b0 rm bz g : Nat) : Tree := br ((AluOp.setp Cmp.eq 32 false).apply [g, 0]) (T10934 (t := t) F F L s n b0 rm bz g 0) (T11372 (t := t) F L s n b0 rm g bz)
set_option maxRecDepth 100000 in
theorem T10903_eq {F m L s n b0 rm bz i g : Nat} : T10903 (t := t) F (m + 1) L s n b0 rm bz i g = .tau (.act (.st (.sp .shared) 4 (dis 32 ((AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [i, 2]]) 148096) [0]) fun _ => br ((AluOp.setp Cmp.lt 32 false).apply [i, 1024]) (.act (.bar 3929) fun _ => prB (t := t) F L s n b0 rm bz g) (T10903 (t := t) F m L s n b0 rm bz (AluOp.apply (.add 32) [i, 1024]) g)) := rfl
/-- SINGLE1 when its bins are cleared: `pp` whether the bin was probed, `rd` the round, `lo` the bits known, `rm` how many are wanted; `ab` how many lie not above the bin, `lg` whether the row is a long one. -/
def sgB (F s n b0 bz pp rd lo rm g ab lg : Nat) : Tree := br ((AluOp.setp Cmp.ge 32 false).apply [v54 k t, (AluOp.and 32).apply [n, 4294967292]]) (br ((AluOp.setp Cmp.eq 32 false).apply [(AluOp.shr 32 false).apply [(AluOp.add 32).apply [((AluOp.and 32).apply [n, 4294967292]), v2938 k t], 12], 0]) (T11707 (t := t) F F s n b0 bz pp rd lo rm ((AluOp.and 32).apply [n, 4294967292]) 4294967295 0 0 g ab lg (v54 k t)) (T34769 (t := t) F s n g b0 ab bz pp rd lo rm lg ((AluOp.and 32).apply [n, 4294967292]) 4294967295 0 (v54 k t))) (T11813 (t := t) F s n b0 bz pp rd lo rm ((AluOp.and 32).apply [n, 4294967292]) 4294967295 0 g ab lg)
set_option maxRecDepth 100000 in
theorem T11688_eq {F m s n b0 bz pp rd lo rm i g ab lg : Nat} : T11688 (t := t) F (m + 1) s n b0 bz pp rd lo rm i g ab lg = .tau (.act (.st (.sp .shared) 4 (dis 32 ((AluOp.add 32).apply [win k t + 1280, (AluOp.shl 32).apply [i, 2]]) 528) [0]) fun _ => br ((AluOp.setp Cmp.lt 32 false).apply [i, 1024]) (.act (.bar 4610) fun _ => sgB (t := t) F s n b0 bz pp rd lo rm g ab lg) (T11688 (t := t) F m s n b0 bz pp rd lo rm (AluOp.apply (.add 32) [i, 1024]) g ab lg)) := rfl
/-- What follows the probe, or its absence: `r1` says that the probe wrote `lo` and `hm`, `r0` that it did not. -/
theorem T11632_eq {F L s n b0 bz pp g hm ab r0 r1 lo : Nat} : T11632 (t := t) F L s n b0 bz pp g hm ab r0 r1 lo = br ((AluOp.or 1).apply [r1, pp]) (T11688 (t := t) F F s n b0 bz pp (AluOp.selp.apply [1, 0, r1]) (AluOp.selp.apply [lo, 0, r1]) (AluOp.selp.apply [AluOp.selp.apply [ab, 2048, pp], hm, r0]) (v2 k t) g ab ((AluOp.and 1).apply [(AluOp.and 1).apply [(AluOp.setp Cmp.gt 32 true).apply [L, 131071], r1], pp])) (T12855 (t := t) F s n b0 bz pp (AluOp.selp.apply [1, 0, r1]) (AluOp.selp.apply [lo, 0, r1]) (AluOp.selp.apply [AluOp.selp.apply [ab, 2048, pp], hm, r0]) g ((AluOp.and 1).apply [(AluOp.and 1).apply [(AluOp.setp Cmp.gt 32 true).apply [L, 131071], r1], pp]) ((AluOp.add 64).apply [v43 k t, (AluOp.mulWide 32 false).apply [s, 2]])) := rfl
theorem T11538_eq {F L s n b0 g hm ab bz r0 r1 lo : Nat} : T11538 (t := t) F L s n b0 g hm ab bz r0 r1 lo = br (c1 b0) (T11632 (t := t) F L s n b0 bz (c3 b0) g hm ab r0 r1 lo) (T11632 (t := t) F L s n b0 bz 0 g hm ab r0 r1 lo) := rfl
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.T2172_next'
