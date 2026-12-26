import Kernels.TopK.Text
import Proofs.Kit.Host
import Proofs.Kit.Sample

/-!
# A cluster's top 2,048: the claim

`kernel.ptx` picks, in each of a few rows of 16-bit scores, the 2,048 greatest and writes their indices. A row has a cluster of eight blocks. By the row's length: up to 2,048 scores, every index is written, then -1; up to 16,384, the first block alone counts the scores by their first bits and picks; beyond, each block copies its eighth of the row into shared memory, the blocks add up their counts through one another's shared memory, find the least count that goes in, and write what each has above it; scores at the margin go through a workspace in global memory to the first block, which picks among them, and if there are too many of them the cluster counts again by further bits.

`Contract` is what the host gives, `sample` one call of vLLM's, and `claim` (`Proof.lean`) what is proved: on every launch that the contract admits the kernel is safe, and some run of it comes to its end. `host.md` names the host's line for each clause. Whatever the contract does not name is free: the scores, NaNs and infinities among them, what the output and the workspace held before, what lies in a row behind its last score, and where the arrays are.
-/

namespace Lachesis.TopK
open Front

section
variable (k : KLaunch)

/-! ## The numbers of the call: fields of the one parameter -/

/-- The `w` bytes at offset `o` of the parameter. -/
def par (o w : Nat) : Nat := (k.arg 0).field o w

/-- How many rows there are; and how many scores lie from a row's first to the next row's. -/
def rows := par k 32 4
def stride := par k 36 4

/-- The rows' scores, 16 bits each; the indices, 2,048 words a row; the rows' lengths; the workspace, 2,048 pairs of words a row. -/
inductive Arr | scores | output | lengths | workspace
  deriving DecidableEq

def Arr.addr : Arr → Nat
  | .scores => par k 0 8 | .output => par k 8 8 | .lengths => par k 16 8 | .workspace => par k 24 8

/-- In bytes. -/
def Arr.size : Arr → Nat
  | .scores => rows k * (2 * stride k) | .output => rows k * (4 * 2048) | .lengths => rows k * 4 | .workspace => rows k * (8 * 2048)

/-- An address in the array is a multiple of this. -/
def Arr.align : Arr → Nat | .scores => 16 | .output | .lengths => 4 | .workspace => 8

/-- Row `r`'s length, a signed word: at `2 ^ 31` and beyond it is negative, and the row counts as empty. -/
def length (r : Nat) : Nat := k.word (Arr.lengths.addr k + 4 * r)

/-- **What the host gives.** -/
structure Contract : Prop where
  /-- A cluster of eight blocks for each row, 1,024 threads a block. -/
  grid : k.grid = (rows k, 8, 1)
  block : k.block = (1024, 1, 1)
  cluster : k.cluster = (1, 8, 1)
  /-- The shared memory that the kernel lays out itself. -/
  dyn : k.dyn = 156416
  maps : k.maps = []
  /-- Fewer rows or more go to clusters of another size. -/
  rows_ : 4 < rows k ∧ rows k ≤ 33
  /-- Rows begin at multiples of 16 bytes. They are as wide as the model's context, or wider; a row's number times this is reckoned in 32 bits. -/
  stride_ : 8 ∣ stride k ∧ stride k ≤ 2 ^ 26
  arrays : ∀ x : Arr, x.align ∣ x.addr k ∧ k.Buffer (x.addr k) (x.size k)
  apart : ∀ x y : Arr, x ≠ y → Apart (x.addr k) (x.size k) (y.addr k) (y.size k)
  /-- Each row's length is written, and as many scores. No row is so long that it is streamed, the text's other way, which a row longer than this bound takes: DeepSeek-V3.2's context is a third of it; of a model with a longer context (Kimi K3.1) the claim says nothing for longer rows. -/
  lengths : k.Written (Arr.lengths.addr k) (Arr.lengths.size k)
  scores : ∀ r < rows k, length k r < 2 ^ 31 → length k r ≤ stride k ∧ length k r ≤ 2 ^ 19 ∧ k.Written (Arr.scores.addr k + r * (2 * stride k)) (2 * length k r)

end

/-! ## One call -/

/-- **A decoding step of vLLM's with DeepSeek-V3.2**: eight requests, each 100,001 tokens long so far, in rows as wide as the model's context of 163,840, rounded up to 164,352. Every tensor is an allocation of its own, `2 ^ 22` bytes after the last; the workspace is 1 MiB. Nothing wrote the rows' ends. -/
def sample : KLaunch :=
  let at_ (i : Nat) := 2 ^ 34 + i * 2 ^ 22
  { grid := (8, 8, 1), block := (1024, 1, 1), cluster := (1, 8, 1), dyn := 156416, arch := 100
    args := [at_ 0 + at_ 1 * 256 ^ 8 + at_ 2 * 256 ^ 16 + at_ 3 * 256 ^ 24 + 8 * 256 ^ 32 + 164352 * 256 ^ 36]
    allocs := [
      ⟨at_ 0, 8 * 328704, fun j => if j % 328704 < 200002 then some (if j % 2 = 1 then 0x3f else Fin.ofNat 256 (j / 2)) else none⟩,
      ⟨at_ 1, 8 * 8192, fun _ => none⟩,
      ⟨at_ 2, 4 * 8, fun j => some (match j % 4 with | 0 => 0xa1 | 1 => 0x86 | 2 => 0x01 | _ => 0)⟩,
      ⟨at_ 3, 2 ^ 20, fun _ => none⟩]
    leader := fun _ _ _ => 0, policy := fun _ => false }

theorem sample_contract : Contract sample where
  grid := by decide +kernel
  block := rfl
  cluster := rfl
  dyn := rfl
  maps := rfl
  rows_ := by decide +kernel
  stride_ := by decide +kernel
  arrays x := by
    refine ⟨by cases x <;> decide +kernel, ?_⟩
    unfold KLaunch.Buffer
    cases x <;> decide +kernel
  apart x y := by cases x <;> cases y <;> unfold Apart <;> decide +kernel
  lengths := ⟨_, .tail _ (.tail _ (.head _)), by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
  scores r hr _ := by
    have hr : r < 8 := lt_of_lt_of_eq hr (by decide +kernel)
    have len : length sample r = 100001 := by revert r; decide +kernel
    have s : stride sample = 164352 := by decide +kernel
    have a : Arr.scores.addr sample = (sample.allocs.head (List.cons_ne_nil _ _)).base := by decide +kernel
    rw [len, s]
    refine ⟨by omega, by omega, _, .head _, ?_, ?_, fun j hj => ?_⟩
    · exact a ▸ Nat.le_add_right ..
    · rw [a]; show 2 ^ 34 + 0 * 2 ^ 22 + r * (2 * 164352) + 2 * 100001 ≤ 2 ^ 34 + 0 * 2 ^ 22 + 8 * 328704; omega
    · rw [a]
      show (if (2 ^ 34 + 0 * 2 ^ 22 + r * (2 * 164352) - (2 ^ 34 + 0 * 2 ^ 22) + j) % 328704 < 200002 then _ else none).isSome
      rw [ite_eq_left (by omega)]; rfl

theorem sample_admits : ∃ d, decodeKernelText text = .ok d ∧ sample.Admits d :=
  ⟨_, text.decoded, KLaunch.admits_of_check (by decide +kernel)⟩

end Lachesis.TopK
