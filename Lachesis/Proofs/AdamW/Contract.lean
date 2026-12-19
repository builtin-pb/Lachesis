import Front.Prog
import Proofs.Kit.Host

/-!
# Transformer Engine FusedAdam, four FP32 lists, L2 or AdamW, 32-bit indices

The source references below are to NVIDIA/TransformerEngine at 0e5243c,
under transformer_engine/common/multi_tensor and transformer_engine/pytorch/optimizers.
The capture and the changes to the PTX are recorded in kernels/index.json.

One launch may start or end part way through a tensor. Only the slots
named by this grid matter. Unused entries, struct padding, the original
list index (start_tensor_this_launch), the unused noop pointer and the
values of all floating-point arguments and tensor elements are open.
-/

namespace Lachesis.Adam

open Front

def text : String := include_str "../../../kernels/te-fused-adam.ptx"

variable (ℓ : KLaunch)

/-! TensorListMetadata<4>, passed by value as argument 2 (multi_tensor_apply.cuh:17–31,38–44,92–93).
The first dimension selects g, p, m, v in that order (adam.cu:314–324,644–646).
The 36 slots hold 64-bit pointers and 64-bit element counts. The two
320-entry tables hold unsigned bytes and 32-bit chunk indices. -/

def ptr (i j : Nat) : Nat := (ℓ.arg 2).field (288 * j + 8 * i) 8
def numel (i : Nat) : Nat := (ℓ.arg 2).field (1152 + 8 * i) 8
def slot (b : Nat) : Nat := (ℓ.arg 2).field (1440 + b) 1
def chunk (b : Nat) : Nat := (ℓ.arg 2).field (1760 + 4 * b) 4

def first (b : Nat) : Nat := chunk ℓ b * ℓ.arg 0
def Used (i : Nat) : Prop := ∃ b < ℓ.grid.1, slot ℓ b = i

/-- The host's launch and the caller's obligations for its tensor lists. -/
structure Contract (d : KDecoded) : Prop where
  /-- Ordinary kernel launch with one argument per parameter and disjoint allocations
  (multi_tensor_apply.cuh:92–93, Front.KLaunch.Admits). -/
  admits : ℓ.Admits d
  /-- An ordinary launch, with no cluster dimension: each CTA its own cluster (multi_tensor_apply.cuh:92–93,
  S:1681–1685). -/
  cluster : ℓ.cluster = (1, 1, 1)
  /-- Scalar grid and block dimensions, one CTA per table entry, at most 320,
  512 threads per CTA (multi_tensor_apply.cuh:18–19,82–93, adam.cu:18,724–728). -/
  grid : ℓ.grid.2 = (1, 1) ∧ ℓ.grid.1 ≤ 320
  block : ℓ.block = (512, 1, 1)
  /-- The plain pointers and values at multi_tensor_apply.cuh:92–93, adam.cu:724–728
  include no tensor maps. -/
  maps : ℓ.maps = []
  /-- The optimizer passes 0 for L2 or 1 for AdamW (fused_adam.py:123,174,852–864,964–966).
  Both select the same entry, with the mode passed by value (adam.cu:22–25,351–368,724–728,
  multi_tensor_apply.cuh:92–93). -/
  mode : ℓ.arg 10 < 2
  /-- multi_tensor_apply.py:31–34 passes 2048 * 32. Allow other positive chunks too,
  up to the bound below so that `i_start += 2048` cannot wrap
  (adam.cu:329,372, multi_tensor_apply.cuh:77–82,93). -/
  chunkSize : 0 < ℓ.arg 0 ∧ ℓ.arg 0 ≤ 2^31 - 2048
  /-- At depth four there are 36 slots. Each assigned chunk starts before
  the end, including a final short chunk (multi_tensor_apply.cuh:18,67–90).
  Zero-sized tensors are filtered (multi_tensor_apply.py:24–29). -/
  work : ∀ b < ℓ.grid.1, slot ℓ b < 36 ∧ first ℓ b < numel ℓ (slot ℓ b)
  /-- Each pair is assigned at most once per launch. When the block table fills
  mid-tensor the next launch continues in slot zero at the next chunk
  (multi_tensor_apply.cuh:82–114). -/
  unique : ∀ b < ℓ.grid.1, ∀ c < ℓ.grid.1, slot ℓ b = slot ℓ c → chunk ℓ b = chunk ℓ c → b = c
  /-- requires_64bit_indexing dispatches at INT_MAX (adam.cu:620–628,687–699,716–728).
  The size recorded is the gradient's (multi_tensor_apply.cuh:68). -/
  small : ∀ i, Used ℓ i → numel ℓ i < 2^31 - 1
  /-- Caller obligations. The host copies the four pointers (multi_tensor_apply.cuh:68–70,103–106,
  fused_adam.py:794–798,964–966). Each must cover that many initialized, naturally
  aligned floats, since the kernel reads all four (adam.cu:337–341). -/
  tensors : ∀ i, Used ℓ i → ∀ j < 4, ptr ℓ i j % 4 = 0 ∧ ℓ.Written (ptr ℓ i j) (4 * numel ℓ i)
  /-- The caller supplies disjoint views for different list entries. The host
  passes the same p, m, v pointers for loads and stores (multi_tensor_apply.cuh:68–70,
  adam.cu:314–324,338–341,374–376). These two obligations are not alias or
  capacity checks performed by the launcher. -/
  disjoint : ∀ i, Used ℓ i → ∀ j < 4, ∀ i', Used ℓ i' → ∀ j' < 4, (i,j) ≠ (i',j') →
    Apart (ptr ℓ i j) (4 * numel ℓ i) (ptr ℓ i' j') (4 * numel ℓ i')

end Lachesis.Adam
