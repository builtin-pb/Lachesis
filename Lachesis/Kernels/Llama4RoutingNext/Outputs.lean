import Kernels.Llama4RoutingNext.Results
import Proofs.Kit.Value.Final

/-!
# What the kernel leaves

The kernel is FlashInfer's with one edit of its source, `E-bound-store.patch` (`host.md`, The text).

The batch has `tokens` rows, of which the first `active` hold tokens: all of them, or as many as the caller's count says, none if it is below zero. At the end of every complete run the arrays hold a division of the **active** tokens of this GPU's experts among **places**, each expert's in tiles of its own, one expert after the other. It is what a launch that starts after this one's end reads. With the early start the next launch may begin once every CTA has run its trigger, which each thread does after its own last write (`kernel.ptx:3035`, with no barrier and no fence before it, so the block's other threads may still be writing); the front end reads the trigger as nothing, so that order is not stated here.

The readers, in FlashInfer's source (7a651a1fef): `G` = the grouped multiplies, compiled ahead, so that only their inputs' names and checks are in the tree (`csrc/trtllm_batched_gemm_runner.cu:497-567`); `A` = the activation between them, for FP8, and `F` = the finalize kernels, which add each token's results up (`csrc/fused_moe/trtllm_backend/trtllm_fused_moe_dev_kernel.cu`). The first multiply gathers the rows of its input by `tokenAt`; every later array of rows is indexed by places. For NVFP4, `Q` = the quantizer between the multiplies (`csrc/nv_internal/tensorrt_llm/kernels/quantization.cuh:955-966`). A caller who asks for no finalize, or for the activation's output too, is handed `placeOf` itself (`csrc/trtllm_fused_moe_kernel_launcher.cu:1930-1946`).

**The rows past the active ones**, the input's rows from the count on (not the padded places, which are marked -1), get no place and appear in no array: `A` and `F` read the count themselves, clamp it as this kernel does, and stop there. `Q` reads `placeOf` for every row and never the count, but no entry that quantizes so takes a count. Their words in `placeOf` are not written, not even with -1, and hold what they held before: a caller who is handed `placeOf` must stop at the count too, and a kernel that skips only -1, as the all-reduce fusion does (`include/flashinfer/comm/trtllm_moe_allreduce_fusion.cuh:1330-1334`), would not.

`Result` is one run's outcome, for the division `place` that the run chose. **What the run may choose**: which of an expert's tokens has which of the expert's places, and nothing else. No reader whose source we have asks for an order.

`Confined` says that nothing else is written in global memory: beyond the maps, only the kernel's own sums behind the experts' counts (`Out`), not the count, nor the ids, nor the experts' counts, nor a map's words past the tiles in use. A reader must not depend on those words: the first multiply does load one word past the end of `tokenAt`, for which the host makes it one longer (`csrc/trtllm_fused_moe_kernel_launcher.cu:1709-1714`).
-/

namespace Lachesis.Llama4RoutingNext
open Front

variable (k : KLaunch)

section
variable {E : Type} (G : Exec (ids (Fin k.nctas × Fin k.nthreads) Nat Nat Loc) E)

/-- At the end, word `i` of the array `x` holds `v`, and no other number. -/
def Final (x : Arr) (i v : Nat) : Prop := ∃ ls, bytesAt k (x.addr k + 4 * i) 4 = some ls ∧ ∀ w, Ends G ls w ↔ w = v

/-- **What a run leaves**, `place i` being the place of the active token `i`. The number `2 ^ 32 - 1` is the kernel's -1. The bounds that `E-bound-store` added skip none of these tokens, tiles and places: each lies within them (`Result.in_bounds`). -/
structure Result (place : Nat → Nat) : Prop where
  /-- An expert's active tokens and the places from its first on, as many, are one to one. So no two tokens share a row, in which `A` and the multiplies write, and there is a token in each row that a tile's `limit` lets the multiplies compute. -/
  own : ∀ e, Local k e → Set.BijOn place {i | i < active k ∧ id_ k i = e} (Set.Ico (first k e) (stop k e))
  /-- Each active token's place, or -1 where another GPU has its expert: `A`, `F` and `Q` skip -1 and read the row of any other number (`A` :306-318, :571; `F` :1111-1172). -/
  placeOf : Arr.placeOf.addr k ≠ 0 → ∀ i < active k, Final k G .placeOf i (if Local k (id_ k i) then place i else 2 ^ 32 - 1)
  /-- Each place's token: the first multiply gathers its input row, `G`'s `routeMap`. -/
  tokenAt : Arr.tokenAt.addr k ≠ 0 → ∀ i < active k, Local k (id_ k i) → Final k G .tokenAt (place i) i
  /-- The places without a token in the tiles in use hold -1: the gather reads whole tiles and skips -1 (`RoutingKernel.cuh:193-195`), and `A` skips such a row (:573). -/
  unused : Arr.tokenAt.addr k ≠ 0 → ∀ e < experts k, ∀ p, stop k e ≤ p → p < first k (e + 1) → Final k G .tokenAt p (2 ^ 32 - 1)
  /-- The same as `tokenAt`, for the first multiply's bias rows, `G`'s `permutedIdxToBiasRowIdx`. Its places without a token are not written: they hold what they held before. -/
  indexAt : Arr.indexAt.addr k ≠ 0 → ∀ i < active k, Local k (id_ k i) → Final k G .indexAt (place i) i
  /-- Each tile's expert, counted from this GPU's first: the multiply's weights, and `A`'s constants for a row (:88, :579). -/
  batch : ∀ e < experts k, ∀ j < tilesOf k e, Final k G .batch (upTo k e + j) (e - start k)
  /-- Where each tile's tokens end: at the tile's end, or at its expert's last token. The multiply computes the rows before it. -/
  limit : ∀ e < experts k, ∀ j < tilesOf k e, Final k G .limit (upTo k e + j) (min ((upTo k e + j + 1) * tile k) (stop k e))
  /-- The tiles in use, none without an active token of this GPU's: the multiplies' CTAs past them leave at once, as the array's name says (`mPtrNumNonExitingCtas`). -/
  tiles : Final k G .tiles 0 (upTo k (experts k))
  /-- Their places, which the multiplies and `A` are given (`G` :561, `A` :722). -/
  size : Final k G .size 0 (first k (experts k))
  /-- Behind the experts' counts, the same counts, added up block by block. No kernel after this one reads them. -/
  counts : ∀ e < experts k, Final k G .counts (experts k + e) (tokensOf k e)

/-- The words that a run may write. -/
def Out : Arr → Nat → Prop
  | .live, _ | .packed, _ => False
  | .counts, i => experts k ≤ i ∧ i < 2 * experts k
  | .size, i | .tiles, i => i = 0
  | .placeOf, i => i < active k
  | .tokenAt, i => i < first k (experts k)
  | .indexAt, i => ∃ e, first k e ≤ i ∧ i < stop k e
  | .batch, i | .limit, i => i < upTo k (experts k)

/-- **Nothing else is written** in global memory: not even by a run that is stopped. -/
def Confined : Prop := ∀ e l, G.Writes e → ¬G.IsInit e → G.In e l → l.ByteAt none → ∃ x i, x.addr k ≠ 0 ∧ Out k x i ∧ ∃ j < 4, k.allocLoc 1 (x.addr k + 4 * i + j) = some l
end

/-- **What the kernel computes**, on every launch that the contract admits, whatever number the caller's count is: of whatever its threads issue, as `Prog.Safe` judges it. -/
def Results : Prop := ∀ (k : KLaunch) (d : KDecoded), decodeKernelText text = .ok d → Contract k → k.Admits d →
  ∀ runs, (k.prog d).Issued runs → ∀ (E : Type) (G : Exec _ E), (k.prog d).Executes runs G → G.Admitted →
    Confined k G ∧ ((k.prog d).Complete runs → ∃ place, Result k G place)

end Lachesis.Llama4RoutingNext
