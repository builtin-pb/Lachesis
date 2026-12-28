import Kernels.FA4SplitContext.PartialMask
import Kernels.FA4SplitContext.PartialMaximum
import Kernels.FA4SplitContext.PartialPacked
import Kernels.FA4SplitContext.PartialEx

/-! # The unrolled arithmetic at its actual instruction sites

A red load decodes as a tensor load and a maximum. In the first
block the two maxima are superseded by the one on masked scores.
Later blocks consume both reduced maxima and all 64 unmasked scores.
-/

namespace Lachesis.FA4SplitContext.Partial.Read
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def firstX (i : Nat) := 1886+i+i/32
def nextX (i : Nat) := 2544+i+17*(i/32)
def firstWord (j : Nat) := 1958+98*j

noncomputable def pairFirst (k : Nat) := dst (2653+3*k)
noncomputable def pairNext (k : Nat) := dst (2984+18*(k/16)-k%16)

theorem masked_sites : masks 2418 firstX firstWord := by decide +kernel
theorem greatest_sites : maxima 2611 (masked 2418) := by decide +kernel

theorem first_pairs : (List.range 32).all fun k =>
    pairAt (2653+3*k) (masked 2418 (2*k)) (masked 2418 (2*k+1)) := by decide +kernel

theorem next_pairs : (List.range 32).all fun k =>
    pairAt (2984+18*(k/16)-k%16) (nextX (2*k)) (nextX (2*k+1)) := by decide +kernel

theorem first_fmas : fmas 2653 3 2749 1846 2191 pairFirst := by decide +kernel
theorem next_fmas : fmas 3022 2 3086 1846 2656 pairNext := by decide +kernel
theorem first_quads : quads 2749 := by decide +kernel
theorem next_quads : quads 3086 := by decide +kernel

theorem first_adds : initial 2894 (P 2749) 2536 2537 := by decide +kernel
theorem next_adds : following 3230 (P 3086) 2538 2652 2972 2973 := by decide +kernel

end Lachesis.FA4SplitContext.Partial.Read
