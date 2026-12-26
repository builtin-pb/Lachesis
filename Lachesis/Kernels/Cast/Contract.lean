import Kernels.Cast.Text
import Proofs.Kit.Sample

/-! # The arguments of TransformerEngine's one-dimensional FP8 cast

The host dispatches whole blocks and may omit three of the scalar pointers.
An active cast needs an initialized maximum if that pointer is present.
See `host.md` for the grouped JAX path this leaves out. -/

namespace Lachesis.Cast
open Front

/-- The arguments, in the kernel's order (te:common/cast/fp8/quantize_fp8.cuh:402–404): six addresses and the number of
elements. The host may pass 0 for `amax`, `scale` and `noop`. -/
def input (ℓ : KLaunch) : Nat := ℓ.arg 0
def output (ℓ : KLaunch) : Nat := ℓ.arg 1
def amax (ℓ : KLaunch) : Nat := ℓ.arg 2
def scaleInv (ℓ : KLaunch) : Nat := ℓ.arg 3
def scale (ℓ : KLaunch) : Nat := ℓ.arg 4
def N (ℓ : KLaunch) : Nat := ℓ.arg 5
def noop (ℓ : KLaunch) : Nat := ℓ.arg 6

/-- The float at `a`, as a buffer (address and bytes); none where the host passes 0. -/
def float? (a : Nat) : List (Nat × Nat) := if a = 0 then [] else [(a, 4)]

/-- The buffers the kernel reads when it casts: `N` bf16 numbers and up to three floats, `amax` among them, which it
updates. -/
def read (ℓ : KLaunch) : List (Nat × Nat) :=
  (input ℓ, 2 * N ℓ) :: float? (scale ℓ) ++ float? (noop ℓ) ++ float? (amax ℓ)

/-- The buffers the kernel writes: `N` FP8 numbers and one or two floats. -/
def written (ℓ : KLaunch) : List (Nat × Nat) := (output ℓ, N ℓ) :: (scaleInv ℓ, 4) :: float? (amax ℓ)

/-- Two buffers share no byte. -/
abbrev Apart (p q : Nat × Nat) : Prop := Front.Apart p.1 p.2 q.1 q.2

/-- Every byte of a buffer is allocated and holds a value when the kernel starts, not leftover contents. -/
def Held (ℓ : KLaunch) (d : KDecoded) (p : Nat × Nat) : Prop :=
  ∀ j < p.2, (ℓ.allocLoc 1 (p.1 + j)).any (ℓ.init d · != .leftover)

/-- The bytes of `x`, a 32-bit number, lie at address `a` when the kernel starts. -/
def Holds (ℓ : KLaunch) (d : KDecoded) (a x : Nat) : Prop :=
  ∀ t < 4, (ℓ.allocLoc 1 (a + t)).map (ℓ.init d) = some (.num (bits x (8 * t) 8))

/-- `1.0` as a float's bits. -/
def one : Nat := 0x3F800000

/-- The host asks for no cast: it passes `noop`, and the float there is 1. PyTorch does so for a weight already cast in
an earlier microbatch (te:pytorch/module/base.py:1049, te:pytorch/quantization.py:530–536). -/
def Skipped (ℓ : KLaunch) (d : KDecoded) : Prop := noop ℓ ≠ 0 ∧ Holds ℓ d (noop ℓ) one

/-- What the host supplies beyond `KLaunch.Admits`. A buffer may span adjacent allocations. -/
structure Contract (ℓ : KLaunch) (d : KDecoded) : Prop where
  block : ℓ.block = (128,1,1)
  cluster : ℓ.cluster = (1,1,1)
  some_ : 0 < N ℓ
  whole : N ℓ % 16384 = 0
  grid : ℓ.grid = (N ℓ / 16384,1,1)
  input_al : input ℓ % 16 = 0
  output_al : output ℓ % 16 = 0
  float_al : ∀ p ∈ [amax ℓ,scaleInv ℓ,scale ℓ,noop ℓ], p % 4 = 0
  inv : scaleInv ℓ ≠ 0
  flag : ∀ p ∈ float? (noop ℓ), Held ℓ d p
  held : ¬Skipped ℓ d → ∀ p ∈ read ℓ, Held ℓ d p
  room : ∀ p ∈ written ℓ, ∀ j < p.2, (ℓ.allocLoc 1 (p.1 + j)).isSome
  apart : (written ℓ).Pairwise Apart
  clear : ∀ p ∈ written ℓ, ∀ q ∈ (input ℓ, 2 * N ℓ) :: float? (scale ℓ) ++ float? (noop ℓ), Apart p q

/-- The target of this text restricts every admitted launch to the B300 architecture. -/
theorem device {ℓ : KLaunch} {d : KDecoded} (hd : decodeKernelText text = .ok d) (ha : ℓ.Admits d) :
    ℓ.arch = Env.b300 := by
  cases Except.ok.inj (text.decoded.symm.trans hd)
  exact ha.target

/-- A float with bits `x` at address `a`, or none where `a` is 0. -/
def floatAlloc (a x : Nat) : List Alloc :=
  if a = 0 then [] else [⟨a, 4, fun t => some (Fin.ofNat 256 (bits x (8 * t) 8))⟩]

/-- **TransformerEngine's launch** for `n` elements, `amax` and `noop` at the addresses given, the float at `noop`
having bits `x`: `input` at `2^32`, `output` at `2^34` and `scaleInv` at `2^36`, both unwritten, and `scale` at `2^37`,
1. -/
def launch (n amax noop x : Nat) : KLaunch :=
  { grid := (n / 16384, 1, 1), block := (128, 1, 1), dyn := 0, arch := Env.b300,
    leader := fun _ _ _ => 0, policy := fun _ => false,
    args := [2 ^ 32, 2 ^ 34, amax, 2 ^ 36, 2 ^ 37, n, noop],
    allocs := [⟨2 ^ 32, 2 * n, fun _ => some 0⟩, ⟨2 ^ 34, n, fun _ => none⟩, ⟨2 ^ 36, 4, fun _ => none⟩] ++
      floatAlloc (2 ^ 37) one ++ floatAlloc amax 0 ++ floatAlloc noop x }

/-- The delayed-scaling launch on 8,192 tokens with 3,584 features on this rank. -/
def sample := launch (8192 * 3584) (2^38) 0 0

end Lachesis.Cast
