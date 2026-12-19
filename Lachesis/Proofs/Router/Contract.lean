import Proofs.Router.Decode

/-!
# FlashInfer v0.7.6.post1, DeepSeek-V3, routing from FP32 logits

References below are to `csrc/fused_moe/trtllm_backend/trtllm_fused_moe_routing_{runner,deepseek}.cu`,
`include/flashinfer/trtllm/fused_moe/RoutingKernel.h` and the standalone
`csrc/trtllm_fused_moe_routing_binding.cu`. The kernel takes one 224-byte
struct by value. Offsets are those of the loads in the pinned PTX.

This is the 256-expert, eight-group, four-group shortlist, top-eight
problem. The dispatch template also gets used for other model shapes.
Only the first kernel of the pipeline is in the claim.
-/

namespace Lachesis.Router

open Front

inductive Tensor where
  | logits | bias | counts | packed | weights | replay
  deriving DecidableEq, Repr

variable (ℓ : KLaunch)

/-- The optional shared experts appended to each row, runner:169,191,196. -/
def fused := (ℓ.arg 0).field 124 4

def biasType := (ℓ.arg 0).field 184 4

/-- RoutingKernel.h:137–216,283–324, deepseek:67–113. -/
def ptr : Tensor → Nat
  | .logits => (ℓ.arg 0).field 88 8
  | .bias => (ℓ.arg 0).field 176 8
  | .counts => (ℓ.arg 0).field 8 8
  | .packed => (ℓ.arg 0).field 168 8
  | .weights => (ℓ.arg 0).field 72 8
  | .replay => (ℓ.arg 0).field 144 8

def Tensor.input : Tensor → Bool
  | .logits | .bias => true
  | _ => false

/-- Element size in bytes. A packed word has the BF16 weight first, then
the 16-bit expert index (the two stores at PCs 640–641 and 653–654). -/
def width : Tensor → Nat
  | .bias => if biasType ℓ = 1052672 then 2 else 4
  | .weights | .replay => 2
  | _ => 4

/-- Contiguous arrays, indexed in elements. Only the replay output omits
the appended experts (deepseek:159–175,342–370, binding:124–164). -/
def elements : Tensor → Nat
  | .logits => ℓ.grid.1 * 256
  | .bias => 256
  | .counts => 2 * (256 + fused ℓ)
  | .packed | .weights => ℓ.grid.1 * (8 + fused ℓ)
  | .replay => ℓ.grid.1 * 8

def bytes (x : Tensor) := width ℓ x * elements ℓ x

/-- The DeepSeek-V3 launch and its caller's obligations. No bound on a
floating-point argument, input, approximation result or intermediate score. -/
structure Launch (d : KDecoded) : Prop where
  admits : ℓ.Admits d
  /-- Clusters of one CTA (S:1681–1685); a launch at another cluster shape is not covered. -/
  cluster : ℓ.cluster = (1, 1, 1)
  /-- One block per token, one warp per group. No dynamic shared memory
  or tensor maps (deepseek:390–394,569–574). Admits gives 0 < tokens < 2^31. -/
  grid : ℓ.grid.2 = (1, 1)
  block : ℓ.block = (256, 1, 1)
  dyn : ℓ.dyn = 0
  maps : ℓ.maps = []
  tokens : (ℓ.arg 0).field 96 4 = ℓ.grid.1
  /-- FromLogits dispatch (runner:186–196, deepseek:489–510). -/
  scores : ptr ℓ .logits ≠ 0
  ids : (ℓ.arg 0).field 80 8 = 0
  bias : ptr ℓ .bias ≠ 0 → biasType ℓ = 1052672 ∨ biasType ℓ = 1056776
  experts : (ℓ.arg 0).field 100 4 = 256
  groups : (ℓ.arg 0).field 188 4 = 8
  perGroup : (ℓ.arg 0).field 192 4 = 32
  shortlist : (ℓ.arg 0).field 196 4 = 4
  topK : (ℓ.arg 0).field 200 4 = 8
  total : (ℓ.arg 0).field 136 4 = 8 + fused ℓ
  /-- deepseek:63,549–568 checks the combined width. -/
  limit : 8 + fused ℓ ≤ 32
  /-- Output indices are unsigned (deepseek:342–343,367). Array capacities
  alone do not imply that every element number fits a 32-bit word. -/
  rows : ptr ℓ .packed ≠ 0 ∨ ptr ℓ .weights ≠ 0 → ℓ.grid.1 * (8 + fused ℓ) ≤ 2^32
  replay : ptr ℓ .replay ≠ 0 → ℓ.grid.1 * 8 ≤ 2^32
  /-- Caller-supplied buffers. Allow null for every optional pointer
  checked by the entry. Only the two inputs need initial values. -/
  buffers : ∀ x, ptr ℓ x ≠ 0 → ptr ℓ x % width ℓ x = 0 ∧ ℓ.Buffer (ptr ℓ x) (bytes ℓ x)
  written : ∀ x, x.input = true → ptr ℓ x ≠ 0 → ℓ.Written (ptr ℓ x) (bytes ℓ x)
  /-- The two read-only views may overlap. Each output has its own bytes. -/
  apart : ∀ x y, x.input = false → x ≠ y → ptr ℓ x ≠ 0 → ptr ℓ y ≠ 0 →
    Apart (ptr ℓ x) (bytes ℓ x) (ptr ℓ y) (bytes ℓ y)

/-- The count pass also needs its signed indices to fit, including the
increment after the last write (deepseek:171–174). The binding accepts
larger grids. See `Overflow` for a counterexample. -/
structure Contract (d : KDecoded) : Prop extends Launch ℓ d where
  stride : ptr ℓ .counts ≠ 0 → 256 * ℓ.grid.1 + elements ℓ .counts ≤ 2^31

variable {ℓ} {d : KDecoded}

theorem Launch.nctas (h : Launch ℓ d) : ℓ.nctas = ℓ.grid.1 := by
  simp [KLaunch.nctas, PTX.vol, h.grid]

theorem Launch.nthreads (h : Launch ℓ d) : ℓ.nthreads = 256 := by
  rw [KLaunch.nthreads, h.block]; rfl

/-- The host can pass a positive token count whose count pass starts at a
negative index. At 8,388,609 CTAs, the first thread of the last CTA takes
the store path. PCs 46, 53 and 66 use signed comparison and wide multiply. -/
theorem count_overflow :
    let i := AluOp.apply (.madLo 32) [8388608, 256, 0]
    i = 2^31 ∧ AluOp.apply (.setp .ge 32 true) [i, 512] = 0 ∧
      AluOp.apply (.mulWide 32 true) [i, 4] = 2^64 - 2^33 := by
  decide +kernel

#print axioms count_overflow

end Lachesis.Router
