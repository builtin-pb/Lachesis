import Kernels.Sampler.Text
import Proofs.Kit.Host

/-! # FlashInfer's joint top-k and top-p sampler

The tensors and host conditions for this specialization are described in `host.md`. The bytewise conditions also cover arrays spanning adjacent allocations. The kernel claim supplies `KLaunch.Admits` separately.
-/

namespace Lachesis.Sampling
open Front
open Front.KLaunch (arg)

/-- The outputs, one per CTA, and the vocabulary. -/
def B (ℓ : KLaunch) : Nat := ℓ.grid.1
def V (ℓ : KLaunch) : Nat := arg ℓ 8

/-- The tensors' addresses, 0 for one that is not passed: the probabilities, a row of `V` floats after another; a
threshold for each row (`topKs`, `topPs`); the sampled ids and whether each is valid; the row of each output; and the
random generator's seeds and offsets. -/
def probs (ℓ : KLaunch) : Nat := arg ℓ 0
def topKs (ℓ : KLaunch) : Nat := arg ℓ 1
def topPs (ℓ : KLaunch) : Nat := arg ℓ 2
def tokens (ℓ : KLaunch) : Nat := arg ℓ 3
def valid (ℓ : KLaunch) : Nat := arg ℓ 4
def indices (ℓ : KLaunch) : Nat := arg ℓ 5
def seeds (ℓ : KLaunch) : Nat := arg ℓ 9
def offsets (ℓ : KLaunch) : Nat := arg ℓ 11

/-- What byte `a` of global memory holds at the launch (`KLaunch.init`): leftover contents where nothing was written or
allocated. -/
def byte (ℓ : KLaunch) (d : KDecoded) (a : Nat) : Val := ((ℓ.allocLoc 1 a).map (ℓ.init d)).getD .leftover

/-- The number in the `n` bytes from `a` at the launch, least significant first. -/
def number (ℓ : KLaunch) (d : KDecoded) (a n : Nat) : Nat :=
  ((List.range n).map fun i => (((byte ℓ d (a + i)).part 8 0).getD 0) * 256 ^ i).sum

/-- The row of `probs` that output `b` is drawn from. -/
def row (ℓ : KLaunch) (d : KDecoded) (b : Nat) : Nat := if indices ℓ = 0 then b else number ℓ d (indices ℓ + 4 * b) 4

/-- The tensors the kernel reads, when `probs` has `rows` rows: each one's address, alignment and bytes. A tensor of one
seed (offset) serves every output, its stride 0 (argument 13, 14); else there is one per output, its stride 1. -/
def inputs (ℓ : KLaunch) (rows : Nat) : List (Nat × Nat × Nat) :=
  (probs ℓ, 16, 4 * rows * V ℓ) ::
    [(topKs ℓ, 4, 4 * rows), (topPs ℓ, 4, 4 * rows), (indices ℓ, 4, 4 * B ℓ),
      (seeds ℓ, 8, 8 * if arg ℓ 13 = 1 then B ℓ else 1),
      (offsets ℓ, 8, 8 * if arg ℓ 14 = 1 then B ℓ else 1)].filter (·.1 ≠ 0)

/-- The tensors the kernel writes: address and bytes. -/
def outputs (ℓ : KLaunch) : List (Nat × Nat) := [(tokens ℓ, 4 * B ℓ), (valid ℓ, B ℓ)]

/-! ## The contract -/

/-- **What FlashInfer's host establishes about a launch**, `probs` having `rows` rows. -/
def Contract (ℓ : KLaunch) (d : KDecoded) : Prop := ∃ rows,
  (0 < B ℓ ∧ ℓ.grid.2 = (1, 1)) ∧
  ℓ.block = (1024, 1, 1) ∧
  ℓ.cluster = (1, 1, 1) ∧
  ℓ.dyn = 2080 ∧
  V ℓ % 4 = 0 ∧
  (arg ℓ 13 ≤ 1 ∧ arg ℓ 14 ≤ 1) ∧
  (∀ b < B ℓ, row ℓ d b < rows) ∧
  (∀ x ∈ inputs ℓ rows, x.1 % x.2.1 = 0 ∧ ∀ j < x.2.2, byte ℓ d (x.1 + j) ≠ .leftover) ∧
  (tokens ℓ % 4 = 0 ∧ (∀ o ∈ outputs ℓ, ∀ j < o.2, (ℓ.allocLoc 1 (o.1 + j)).isSome) ∧
    Apart (tokens ℓ) (4 * B ℓ) (valid ℓ) (B ℓ) ∧ ∀ o ∈ outputs ℓ, ∀ x ∈ inputs ℓ rows, Apart o.1 o.2 x.1 x.2.2)

end Lachesis.Sampling
