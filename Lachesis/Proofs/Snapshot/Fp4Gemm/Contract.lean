import Front.Prog

/-! # The launches of FlashInfer's NVFP4 matrix product (`kernels/fi-mm-fp4-cutedsl.ptx`)

FlashInfer's NVFP4 matrix product as vLLM calls it for the linear layers of an NVFP4 checkpoint: `out = alpha · A · Bᵀ`,
where `A` is the step's `M` tokens of `K` activations, `B` the layer's weight, `N` rows of `K`, and `out` is `M × N`, bf16.
NVFP4 stores a number in 4 bits (E2M1), two to a byte, and with every 16 consecutive numbers of a row one 8-bit scale
factor (E4M3) that multiplies them; `alpha` is one float for the whole product.

The host is vLLM's `FlashInferCuteDslNvFp4LinearKernel`, its first choice for these layers on a Blackwell GPU
(vllm:vllm/model_executor/kernels/linear/__init__.py:638–640, …/linear/nvfp4/flashinfer.py:119–166), which calls
FlashInfer's `mm_fp4(backend="cute-dsl")` (fi:gemm/gemm_base.py:10909, :9864–10376). `Contract` states what the two
establish about the launch, each clause citing its lines: `vllm:` is vLLM's repository at 082951b789, `fi:` is
`flashinfer/` at f0f9df2bc4 (v0.7.6.post1, vLLM's pin), with `kernel:` for `fi:gemm/kernels/dense_blockscaled_gemm_sm100.py`
and `common:` for `…/dense_blockscaled_gemm_sm100_common.py`, and `cute:` is nvidia-cutlass-dsl 4.8.1's `cutlass/`. The order
and bytes of the 21 parameters, the maps' fields and the dividers' numbers were read from the host function that the
index entry's recipe compiles beside the kernel; nothing was run on a GPU.

**The text on a B300.** FlashInfer compiles for the device it runs on (fi:jit/cute_dsl_core.py:83–98), `sm_103a` on a B300,
where the entry was compiled for `sm_100a`. The recipe run for `sm_103a` gives the same text but its `.target` line, so the
entry's text is pinned. Past 512 tokens FlashInfer's own choice of kernel depends on the device only through its SM count, 148
on a B300 as the entry assumed.

**What the text fixes, and when the host launches it.** Compiled in are the tile (256 rows by 256 columns by 256 terms, a
pair of CTAs), the cluster (2 × 1), the ring's 5 stages, bf16 output, one `alpha`, and `L2::evict_last` loads, which
FlashInfer uses only past two tiles of tokens, `M > 512` (fi:gemm/gemm_mm_fp4_cute_dsl.py:580–585). The matrices' sizes are
not: `M`, `N` and `K` are each launch's, and FlashInfer keeps the compiled kernel under a key without them
(fi:gemm/gemm_base.py:10253–10257).
For sizes past 512 tokens FlashInfer chooses among kernels of several tiles by a formula. The contract asks nothing of that
choice: it admits every size at which this kernel is a candidate.

**Left free:** the sizes beyond the conditions below; the number of clusters launched at once, which the device's driver
gives; the buffers' addresses, aligned as stated, and which inputs overlap; the inputs' values; `out`'s initial contents;
the grid's `%gridid`; the parameter bytes the kernel never loads, but for `out`'s shape, which names `M` and `N` here; and the
maps' encoding (`KLaunch.mapOf`).

**One clause is a choice of scope, not the host's:** the device. A B200 launches this text too, but the model has no measured
`sm_100` arithmetic for this MMA (`Numerics.paths`, D15), so every launch there would be undefined. -/

namespace Lachesis.Fp4
open Front

/-- The kernel's text with its six edits (`kernels/index.json`). -/
def text : String := by_elab
  return Lean.mkStrLit (← IO.FS.readFile "../kernels/fi-mm-fp4-cutedsl.ptx")

#guard text.length == 39237 && text.hash == 8191011042303395999

/-! ## Reading a launch -/

/-- Bytes `off … off + k − 1` of argument `i` (`KLaunch.args`), least significant first. -/
def word (ℓ : KLaunch) (i off k : Nat) : Nat := bits (ℓ.args.getD i 0) (8 * off) (8 * k)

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

/-- The map of the scale factors of `rows` rows of `K` numbers over `base`, as `scale` lays them out: chunks of 512 bytes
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

/-- The region's bytes are allocated and hold values, not leftover contents (`KLaunch.init`). -/
def Held (ℓ : KLaunch) (d : KDecoded) (x : Nat × Nat) : Prop :=
  ∀ j < x.2, (ℓ.allocLoc 1 (x.1 + j)).any (ℓ.init d · != .leftover)

/-- Two regions share no byte. -/
abbrev Apart (x y : Nat × Nat) : Prop := x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1

/-- A B300's memory, 275040 MiB (`nvidia-smi`'s total of our B300s, hardware/b300-2026-12-07/T1471/outputs/
gpu.txt:7): every tensor the host passes lies in it. -/
def memory : Nat := 275040 * 2 ^ 20

/-! ## The contract -/

/-- **What vLLM and FlashInfer establish about a launch**, on a device that runs at most `most` of its clusters at once. -/
def Contract (ℓ : KLaunch) (d : KDecoded) : Prop := ∃ most,
  -- The front end's launch (`KLaunch.Admits`): PTX's ranges, the entry's directives (`.reqntid 192`), one argument per
  -- parameter within its bytes, disjoint allocations, each map well formed, in a parameter, its tensor 16-byte aligned in an
  -- allocation. CUDA refuses a launch outside PTX's ranges, so none runs.
  ℓ.Admits d ∧
  -- A B300, our choice of scope (above): vLLM takes this path on every compute capability 10.x
  -- (vllm:…/linear/nvfp4/flashinfer.py:125–133).
  ℓ.arch = Env.b300 ∧
  -- 192 threads a CTA: four epilogue warps, one for the MMAs and one for the loads (kernel:244–254, :595).
  ℓ.block = (192, 1, 1) ∧
  -- Clusters of 2 × 1 CTAs, each one pair (kernel:596; the text's compiled choice, fi:gemm/gemm_base.py:10317–10320).
  ℓ.cluster = (2, 1, 1) ∧
  -- The dynamic shared memory is `SharedStorage` (kernel:519–566, :597): 13 mbarriers and a word in 1024 bytes, `out`'s four
  -- stages of 8192 bytes, and the ring's five of 16384 (`A`), 16384 (`B`), 2048 and 4096 (their factors).
  ℓ.dyn = 228352 ∧
  -- The sizes. More than 512 tokens: fewer take another kernel (the file's opening). `M` is a 32-bit `int`, which the
  -- compiled call checks. FlashInfer refuses an `N` that is no multiple of 8 (fi:gemm/gemm_base.py:9288–9291) and offers the
  -- kernel only where `A`'s and `B`'s rows are multiples of 16 bytes, 32 numbers (kernel:1888–1899, asked at
  -- fi:gemm/kernels/utils.py:93–123 and fi:gemm/gemm_base.py:7393–7408); vLLM pads both `N` and `K` to multiples of 32
  -- (vllm:vllm/model_executor/layers/quantization/utils/nvfp4_utils.py:68–101). `N > 0`: the host divides by the count of
  -- tiles along `N` to make the kernel's divider. `K > 0`: vLLM reshapes the activations to rows of their last dimension
  -- (vllm:vllm/_custom_ops.py:1543–1544, …/linear/nvfp4/base.py:67), which PyTorch refuses for an empty one.
  (512 < M ℓ ∧ M ℓ < 2 ^ 31 ∧ 0 < N ℓ ∧ N ℓ % 8 = 0 ∧ 0 < K ℓ ∧ K ℓ % 32 = 0) ∧
  -- `A`, `B` and `out` each lie in the device's memory, so `N` and `K` are below `2^31` too.
  (M ℓ * (K ℓ / 2) ≤ memory ∧ N ℓ * (K ℓ / 2) ≤ memory ∧ 2 * M ℓ * N ℓ ≤ memory) ∧
  -- The scheduler's grid (kernel:1702–1737, cute:utils/static_persistent_tile_scheduler.py:348–365): a cluster for each tile
  -- of `out`, or as many as the driver says run at once (fi:gemm/gemm_mm_fp4_cute_dsl.py:104–105, fi:cute_dsl/utils.py:229–259),
  -- which then take the tiles in turn. 74 on a device of 148 SMs.
  (0 < most ∧ ℓ.grid = (2, 1, min (tiles (M ℓ) 256 * tiles (N ℓ) 256) most)) ∧
  -- The parameters' words the kernel loads (kernel:569–593):
  -- * the MMA's settings (0): no accumulation to begin with, neither operand negated, no factor's address;
  -- * the scheduler's (cute:utils/static_persistent_tile_scheduler.py:171–245): `out`'s CTAs along `M` (12), 128 rows
  --   each, and along `N` (13), 256 columns each; the dividers by the tiles along `M` (14) and `N` (15).
  (word ℓ 0 0 12 = 0 ∧ word ℓ 12 0 4 = tiles (M ℓ) 128 ∧ word ℓ 13 0 4 = tiles (N ℓ) 256 ∧
    ∀ p ∈ [(14, tiles (M ℓ) 256), (15, tiles (N ℓ) 256)], word ℓ p.1 0 4 = p.2 ∧ word ℓ p.1 4 4 = (divider p.2).1 ∧
      word ℓ p.1 8 1 = (divider p.2).2.1 ∧ word ℓ p.1 9 1 = (divider p.2).2.2) ∧
  -- The tensor maps (common:145–242) and no other. The host builds each from the sizes alone, as if packed, which `A` and `B`
  -- are: `A` is the quantizer's own output or padded and made contiguous, the weight is padded and made contiguous at
  -- loading, and FlashInfer allocates `out` (vllm:vllm/_custom_ops.py:78–81, …/utils/nvfp4_utils.py:84, :98, :119;
  -- fi:gemm/gemm_base.py:11068–11073).
  ((ℓ.maps.map (·.1)).Perm ([2, 4, 6, 8, 10].map (param d)) ∧
    ℓ.maps.lookup (param d 2) = some (numbers (tensor ℓ d 2) (M ℓ) (K ℓ)) ∧
    ℓ.maps.lookup (param d 4) = some (numbers (tensor ℓ d 4) (N ℓ) (K ℓ)) ∧
    ℓ.maps.lookup (param d 6) = some (factors (tensor ℓ d 6) (M ℓ) (K ℓ)) ∧
    ℓ.maps.lookup (param d 8) = some (factors (tensor ℓ d 8) (N ℓ) (K ℓ)) ∧
    ℓ.maps.lookup (param d 10) = some (output (tensor ℓ d 10) (M ℓ) (N ℓ))) ∧
  -- `A` and `B` are 32-byte aligned and `alpha` 4-byte, which the compiled call checks, as it does `out`'s 16
  -- (fi:gemm/gemm_mm_fp4_cute_dsl.py:258–292, fi:gemm/gemm_base.py:10338). It checks no scale factors' address, whose 16
  -- `ℓ.Admits` asks: vLLM passes each at the start of a tensor of its own (vllm:vllm/_custom_ops.py:56–58, :80,
  -- …/utils/nvfp4_utils.py:46–53), which PyTorch aligns further.
  -- All inputs hold values. The launch may start while the kernel that writes `A` still runs (kernel:600), but the text waits
  -- for that kernel (`griddepcontrol.wait`, line 191) before its first load of an input, and the model takes a launch's
  -- memory as it then stands. The scale factors do so in whole chunks: vLLM's quantizers write
  -- 0 for the rows and terms that pad them (vllm:csrc/quantization/fp4/nvfp4_quant_kernels.cu:69–103,
  -- …/activation_nvfp4_quant_fusion_kernels.cu:113–117, vllm:vllm/model_executor/layers/fusion/act_nvfp4_quant.py:134–144),
  -- and it pads the weight's with 0
  -- (vllm:…/utils/nvfp4_utils.py:43–53). One of vLLM's options, off by default (`fuse_attn_quant`, vllm:vllm/config/vllm.py:214,
  -- :370), breaks this: the attention then writes `A` itself, but not the rows past the step's tokens.
  (tensor ℓ d 2 % 32 = 0 ∧ tensor ℓ d 4 % 32 = 0 ∧ alpha ℓ % 4 = 0 ∧ ∀ x ∈ loaded ℓ d, Held ℓ d x) ∧
  -- `out` is allocated, and apart from every input: FlashInfer allocates it afresh, vLLM passing none
  -- (fi:gemm/gemm_base.py:11067–11073, vllm:vllm/utils/flashinfer.py:1086–1097), while the caller holds the inputs. Its initial
  -- contents are left free.
  (∀ j < (written ℓ d).2, (ℓ.allocLoc 1 ((written ℓ d).1 + j)).isSome) ∧ ∀ x ∈ loaded ℓ d, Apart (written ℓ d) x

end Lachesis.Fp4
