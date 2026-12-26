import Kernels.GemmFp4.Text
import Proofs.Kit.Host

/-! # FlashInfer's NVFP4 product

The host clauses for a single launch of this tactic. Only the numerical result requires initialized inputs.
See host.md for the call sites and the scope of this assumption. The front end supplies `KLaunch.Admits`
separately. The arrays can span adjacent allocations and the inputs can share bytes. -/

namespace Lachesis.GemmFp4
open Front

/-! ## Reading a launch -/

/-- Bytes `off … off + k − 1` of argument `i` (`KLaunch.args`), least significant first. -/
def word (ℓ : KLaunch) (i off k : Nat) : Nat := bits (ℓ.arg i) (8 * off) (8 * k)

/-- The generic address of parameter `i`, where the launch places a tensor map (`KLaunch.maps`): `A`'s in parameter 2, `B`'s
in 4, their scale factors' in 6 and 8, `out`'s in 10. -/
def param (d : KDecoded) (i : Nat) : Nat := (d.params[i]?.map fun q => paramGeneric + q.base).getD 0

/-- The address of the tensor whose map lies in parameter `i`. -/
def tensor (ℓ : KLaunch) (d : KDecoded) (i : Nat) : Nat := ((ℓ.maps.lookup (param d i)).map (·.base)).getD 0

/-- The address of `alpha`. -/
def alpha (ℓ : KLaunch) : Nat := word ℓ 20 0 8

/-- The problem: `out`'s rows and columns (parameter 11) and the terms of each sum (the second number of parameter 3, `A`'s
shape). -/
def M (ℓ : KLaunch) : Nat := word ℓ 11 0 4
def N (ℓ : KLaunch) : Nat := word ℓ 11 4 4
def K (ℓ : KLaunch) : Nat := word ℓ 3 4 4

/-- The tiles of `k` that cover `n`. -/
def tiles (n k : Nat) : Nat := (n + k - 1) / k

/-- The three numbers by which the kernel divides by `d` with a multiplication and two shifts, `l` being `d`'s logarithm
rounded up: the multiplier `⌊(2^l − d)·2^32 / d⌋ + 1`, the first shift, 1 but for `d = 1`, and the second, the rest of `l`. -/
def divider (d : Nat) : Nat × Nat × Nat :=
  let l := Nat.clog 2 d
  ((2 ^ l - d) * 2 ^ 32 / d + 1, min l 1, l - min l 1)

/-- The map of `rows` rows of `K` 4-bit numbers, `K / 2` bytes each, over `base`: a box of 128 bytes, 256 numbers, by 128
rows, one CTA's half of the pair's 256, with a 128-byte swizzle. Its elements are the numbers, two to a byte. -/
def numbers (base rows K : Nat) : Tmap :=
  { base, axes := [⟨K / 2, 1, 128, 1⟩, ⟨rows, K / 2, 128, 1⟩], span := 128, atom := 16, pack := 2 }

/-- The map of the scale factors of `rows` rows of `K` numbers over `base`, as `scale` in Target.lean lays them out: chunks of 512 bytes
(256 16-bit elements), each the factors of 128 rows by 64 terms, first along the terms, then the rows. A box is one CTA's 128
rows by the tile's 256 terms, unswizzled. -/
def factors (base rows K : Nat) : Tmap :=
  { base, axes := [⟨256, 2, 256, 1⟩, ⟨tiles K 64, 512, 4, 1⟩, ⟨tiles rows 128, 512 * tiles K 64, 1, 1⟩], span := 16,
    atom := 16 }

/-- The map of the bf16 output, `M` rows of `N` elements, over `base`: a box of 32 elements (64 bytes) by 128 rows, a 64-byte
swizzle. -/
def output (base M N : Nat) : Tmap :=
  { base, axes := [⟨N, 2, 32, 1⟩, ⟨M, 2 * N, 128, 1⟩], span := 64, atom := 16 }

/-- The regions the kernel loads, each an address and its bytes: `A` and `B`, half a byte a number, their scale factors, in
whole chunks of 512 bytes, and `alpha`. -/
def loaded (ℓ : KLaunch) (d : KDecoded) : List (Nat × Nat) :=
  [(tensor ℓ d 2, M ℓ * (K ℓ / 2)), (tensor ℓ d 4, N ℓ * (K ℓ / 2)),
    (tensor ℓ d 6, 512 * (tiles (M ℓ) 128 * tiles (K ℓ) 64)), (tensor ℓ d 8, 512 * (tiles (N ℓ) 128 * tiles (K ℓ) 64)),
    (alpha ℓ, 4)]

/-- The bytes of `out`. -/
def written (ℓ : KLaunch) (d : KDecoded) : Nat × Nat := (tensor ℓ d 10, 2 * M ℓ * N ℓ)

/-- All input bytes have their settled values. An isolated numerical result needs this, even though a global load may read leftover contents (D-LO). -/
def Settled (ℓ : KLaunch) (d : KDecoded) : Prop :=
  ∀ x ∈ loaded ℓ d, ∀ j < x.2, (ℓ.allocLoc 1 (x.1 + j)).any (ℓ.init d · != .leftover)

/-- A B300's memory, 275040 MiB (`nvidia-smi`'s total on this node's B300s, T1471, gpu.txt:7): every tensor the host passes lies in it. -/
def memory : Nat := 275040 * 2 ^ 20

/-- The launch beyond what PTX and the front end require. The driver gives the number of resident clusters
(`most`), the scheduler takes at most one cluster per tile. -/
structure Contract (ℓ : KLaunch) (d : KDecoded) : Prop where
  arch : ℓ.arch = Env.b300
  block : ℓ.block = (192, 1, 1)
  cluster : ℓ.cluster = (2, 1, 1)
  dyn : ℓ.dyn = 228352
  sizes : 512 < M ℓ ∧ M ℓ < 2 ^ 31 ∧ 0 < N ℓ ∧ N ℓ % 8 = 0 ∧ 0 < K ℓ ∧ K ℓ % 32 = 0
  fits : M ℓ * (K ℓ / 2) ≤ memory ∧ N ℓ * (K ℓ / 2) ≤ memory ∧ 2 * M ℓ * N ℓ ≤ memory
  grid : ∃ most, 0 < most ∧ ℓ.grid = (2, 1, min (tiles (M ℓ) 256 * tiles (N ℓ) 256) most)
  words : word ℓ 0 0 12 = 0 ∧ word ℓ 12 0 4 = tiles (M ℓ) 128 ∧ word ℓ 13 0 4 = tiles (N ℓ) 256 ∧
    ∀ p ∈ [(14, tiles (M ℓ) 256), (15, tiles (N ℓ) 256)], word ℓ p.1 0 4 = p.2 ∧ word ℓ p.1 4 4 = (divider p.2).1 ∧
      word ℓ p.1 8 1 = (divider p.2).2.1 ∧ word ℓ p.1 9 1 = (divider p.2).2.2
  maps : (ℓ.maps.map (·.1)).Perm ([2, 4, 6, 8, 10].map (param d)) ∧
    ℓ.maps.lookup (param d 2) = some (numbers (tensor ℓ d 2) (M ℓ) (K ℓ)) ∧
    ℓ.maps.lookup (param d 4) = some (numbers (tensor ℓ d 4) (N ℓ) (K ℓ)) ∧
    ℓ.maps.lookup (param d 6) = some (factors (tensor ℓ d 6) (M ℓ) (K ℓ)) ∧
    ℓ.maps.lookup (param d 8) = some (factors (tensor ℓ d 8) (N ℓ) (K ℓ)) ∧
    ℓ.maps.lookup (param d 10) = some (output (tensor ℓ d 10) (M ℓ) (N ℓ))
  aligned : tensor ℓ d 2 % 32 = 0 ∧ tensor ℓ d 4 % 32 = 0 ∧ alpha ℓ % 4 = 0
  inputs : ∀ x ∈ loaded ℓ d, ∀ j < x.2, (ℓ.allocLoc 1 (x.1 + j)).isSome
  room : ∀ j < (written ℓ d).2, (ℓ.allocLoc 1 ((written ℓ d).1 + j)).isSome
  apart : ∀ x ∈ loaded ℓ d, Apart (written ℓ d).1 (written ℓ d).2 x.1 x.2

end Lachesis.GemmFp4
