import Proofs.Kit.Admits
import Mathlib.Tactic.MkIffOfInductiveProp

/-! # vLLM CUTLASS FP8 m256plus

The host is vLLM's `cutlass_scaled_mm` at 082951b789: the Python op (vllm:vllm/_custom_ops.py:787–834), the only
caller of the C++ op of that name, which multiplies FP8 e4m3 `A` (`M×K`, row-major) by `B` (`K×N`, column-major) into
bf16 `out` (`M×N`, row-major) with per-token or per-tensor `a_scales` and per-channel or per-tensor `b_scales`, no
bias, and for `M > 256`, outside its batch-invariant mode (vllm:csrc/quantization/w8a8/cutlass/c3x/
scaled_mm_sm100_fp8.cu:24–26), launches CUTLASS v4.7.1's `GemmUniversal` with the 256×128×128 two-CTA MMA tile,
clusters of 2×2 CTAs and the cluster-launch-control scheduler. `Contract` states what that host establishes about the
launch, each field citing its lines: `vllm:` is vLLM's repository at 082951b789, `cutlass:` is CUTLASS's
`include/cutlass/` at v4.7.1. The parameter block's layout (offsets, sizes, `SharedStorageSize`) was read from the
compiler on the kernel's translation unit (`kernels/recipes/vllm-fp8-gemm.cu`) by static
assertions; nothing was run.

Left free: the matrix sizes beyond the conditions below, the buffers' addresses (aligned as stated), the inputs'
values, `out`'s initial contents, whether each scale is per-tensor or per-row/column, the grid's `%gridid`, the
parameter block's padding and the maps' encoding (`KLaunch.mapOf`). The grid does not depend on the device's SM count:
the scheduler launches one CTA per output half-tile and ignores `hw_info.sm_count`, which the host leaves 0
(cutlass:gemm/kernel/sm100_gemm_tma_warpspecialized.hpp:263–268), so the contract holds for every SM count a B300
reports.

The device memory bound applies to each matrix separately.
-/

namespace Lachesis.Gemm
open Lachesis Lachesis.Front

/-- The compiled two-CTA entry, with the CUTLASS source patches recorded in the production index. -/
def text : String := by_elab
  return Lean.mkStrLit (← IO.FS.readFile "../kernels/vllm-cutlass-scaled-mm-fp8-m256plus.ptx")

#guard text.length == 93978 && text.hash == 10113920224395299170

/-! ## Reading a launch -/

/-- Bytes `off … off + k − 1` of the kernel's one parameter, CUTLASS's `Params` (2048 bytes), least significant first,
as the launch initializes it (`KLaunch.init`). -/
def word (ℓ : KLaunch) (off k : Nat) : Nat := bits (ℓ.args.getD 0 0) (8 * off) (8 * k)

/-- The problem shape the host writes at bytes 4–15 (`Params::problem_shape`, `(M, N, K, 1)` as 32-bit integers,
vllm:csrc/quantization/w8a8/cutlass/c3x/scaled_mm_sm100_fp8_dispatch.cuh:210–212). -/
def M (ℓ : KLaunch) : Nat := word ℓ 4 4
def N (ℓ : KLaunch) : Nat := word ℓ 8 4
def K (ℓ : KLaunch) : Nat := word ℓ 12 4

/-- The parameter block's generic address, where the launch places its tensor maps (`KLaunch.maps`). -/
def block (d : KDecoded) : Nat := (d.params.head?.map fun q => paramGeneric + q.base).getD 0

/-- The scheduler's clusters along `M` and `N` (`problem_tiles_m_`, `problem_tiles_n_`): `2·⌈M/256⌉` CTAs along `M`, two
per 256-row MMA tile, and `⌈N/128⌉` along `N` rounded up to the cluster's 2, each over the cluster's 2
(cutlass:gemm/kernel/sm100_tile_scheduler.hpp:593–604, gemm/kernel/tile_scheduler_params.h:1920–1921). -/
def tilesM (m : Nat) : Nat := (m + 255) / 256
def tilesN (n : Nat) : Nat := ((n + 127) / 128 + 1) / 2

/-- The heuristic raster order is `AlongN` unless there are more clusters along `N` than along `M`, or `AlongN`'s grid
would put more than 65535 CTAs along `y` (cutlass:gemm/kernel/tile_scheduler_params.h:337–343, :1881–1897). -/
def alongN (m n : Nat) : Bool := decide (tilesN n ≤ tilesM m) && decide (2 * tilesM m ≤ 65535)

/-- The host's grid: the CTAs along `M` and `N`, swapped under `AlongN`, and one batch
(cutlass:gemm/kernel/sm100_tile_scheduler.hpp:222–252, the cluster's two sides equal). -/
def hostGrid (m n : Nat) : Nat × Nat × Nat :=
  if alongN m n then (2 * tilesN n, 2 * tilesM m, 1) else (2 * tilesM m, 2 * tilesN n, 1)

/-- The map of an FP8 operand of `rows` rows of `K` bytes, K-major (`A`, `rows = M`; `B`, `rows = N`), over `base`:
axes `K` (1-byte elements, a 128-byte box row), the rows (stride `K`, a box of `box` rows) and the batch (one, stride 0:
cutlass:../../tools/util/include/cutlass/util/packed_stride.hpp:84–89), a 128-byte swizzle. CuTe builds the box from
the shared tile, 128 × 128 for `A` and 128 × 64 for `B` per CTA, and halves `A`'s rows across the two CTAs it
multicasts to (cutlass:gemm/collective/sm100_mma_warpspecialized.hpp:355–418, ../cute/atom/copy_traits_sm100_tma.hpp:
754–758, ../cute/atom/copy_traits_sm90_tma.hpp:735–855, :990–1001); the swizzle is the shared layout's
`Swizzle<3,4,3>` (the kernel's mangled name). -/
def operand (base rows K box : Nat) : Tmap :=
  { base, axes := [⟨K, 1, 128, 1⟩, ⟨rows, K, box, 1⟩, ⟨1, 0, 1, 1⟩], span := 128, atom := 16 }

/-- The map of the bf16 output, `M` rows of `N` elements, over `base`: a box of 32 elements (64 bytes) by 128 rows, the
epilogue's 128 × 32 subtile, a 64-byte swizzle (`Swizzle<2,4,3>`), and the batch axis (one, stride 0)
(cutlass:epilogue/collective/sm100_epilogue_tma_warpspecialized.hpp:270–282). -/
def output (base M N : Nat) : Tmap :=
  { base, axes := [⟨N, 2, 32, 1⟩, ⟨M, 2 * N, 128, 1⟩, ⟨1, 0, 1, 1⟩], span := 64, atom := 16 }

/-- A B300's memory, 275040 MiB (`nvidia-smi`'s total of our B300s, hardware/b300-2026-12-07/T1471/outputs/
gpu.txt:7): every tensor the host passes lies in it. -/
def memory : Nat := 275040 * 2 ^ 20

/-- Byte `n` is allocated and holds a value, not leftover contents (`KLaunch.init`). -/
def Held (ℓ : KLaunch) (d : KDecoded) (n : Nat) : Prop := (ℓ.allocLoc 1 n).any (ℓ.init d · != .leftover)

/-- `a_scales`' floats: `M` when its flag (byte 1288) is set, else one; `b_scales`' likewise, `N` by byte 1304. -/
def scalesA (ℓ : KLaunch) : Nat := if word ℓ 1288 1 = 1 then M ℓ else 1
def scalesB (ℓ : KLaunch) : Nat := if word ℓ 1304 1 = 1 then N ℓ else 1

/-! ## The contract -/

/-- The sizes. `M > 256` selects this kernel (vllm:…/scaled_mm_sm100_fp8_dispatch.cuh:269, :290–293). `N` is a
multiple of 16: `out`'s row stride is a multiple of 16 and equals `N` (vllm:csrc/quantization/w8a8/cutlass/
scaled_mm_entry.cu:206, :233). `K` is a multiple of 16: TMA alignment (cutlass:gemm/collective/
sm100_mma_warpspecialized.hpp:422–440) and `B`'s column stride (scaled_mm_entry.cu:233–234). `K > 0`: the Python
op views `A` as `a.view(-1, a.shape[-1])` (vllm:vllm/_custom_ops.py:821), which PyTorch refuses for `K = 0` (`-1`
beside a 0: PyTorch 2.14, vLLM's pin (vllm:requirements/cuda.txt:7), 2.14.1's include/ATen/InferSize.h:89–94). A
word of `M` or `N` at `2^31` or more is a negative `int`, whose CTA count, every division truncating toward zero
(cutlass:../cute/int_tuple.hpp:344, cutlass:fast_math.h:153–154), is 0 or at least `2^31` along `x` or `y` in
either raster order (cutlass:gemm/kernel/sm100_tile_scheduler.hpp:602–604), and `N = 0` gives no CTA along `N`:
CUDA launches none of these. -/
abbrev Sizes (ℓ : KLaunch) : Prop :=
  (256 < M ℓ ∧ M ℓ < 2 ^ 31 ∧ 0 < N ℓ ∧ N ℓ < 2 ^ 31 ∧ N ℓ % 16 = 0 ∧ 0 < K ℓ ∧ K ℓ % 16 = 0)

/-- `A`, `B` and `out` each lie in the device's memory (`memory`), so `K < memory / 256`, below `2^31`. -/
abbrev Fits (ℓ : KLaunch) : Prop :=
  (M ℓ * K ℓ ≤ memory ∧ K ℓ * N ℓ ≤ memory ∧ 2 * M ℓ * N ℓ ≤ memory)

/-- The parameter block's words (`Params`, cutlass:gemm/kernel/sm100_gemm_tma_warpspecialized.hpp:225–232):
* mode `kGemm` = 0 (bytes 0–3, vllm:csrc/quantization/w8a8/cutlass/c3x/cutlass_gemm_caller.cuh:42) and the batch
  count 1 (16–19, vllm:…/scaled_mm_sm100_fp8_dispatch.cuh:212);
* the mainloop's fallback cluster shape, `hw_info`'s, 0 × 0 × 0 (1152–1163), and the runtime operand types, left 0
  (1168–1183) (cutlass:gemm/collective/sm100_mma_warpspecialized.hpp:410–417; kernel_hardware_info.h:49–55);
* the scheduler (1920–1975, cutlass:gemm/kernel/tile_scheduler_params.h:1845–1852, :1918–1925, :1898–1904): the
  clusters along `M`, `N` and the batch, the cluster's 2 and 2 as fast dividers (divisor 2, multiplier `2^31`,
  shift 0: cutlass:fast_math.h:368–377), the swizzle divider unused (0, 0, 0, the host's `max_swizzle_size` 0),
  the raster order (`AlongM` 0, `AlongN` 1, cutlass:gemm/kernel/tile_scheduler_detail.hpp:38–41) and the log
  swizzle 0;
* `hw_info`, all 0 (1976–2011): the host's default (vllm:…/c3x/cutlass_gemm_caller.cuh:41). -/
abbrev Words (ℓ : KLaunch) : Prop :=
  (word ℓ 0 4 = 0 ∧ word ℓ 16 4 = 1 ∧ word ℓ 1152 12 = 0 ∧ word ℓ 1168 16 = 0 ∧
    word ℓ 1920 4 = tilesM (M ℓ) ∧ word ℓ 1924 4 = tilesN (N ℓ) ∧ word ℓ 1928 4 = 1 ∧
    word ℓ 1932 4 = 2 ∧ word ℓ 1936 4 = 2 ^ 31 ∧ word ℓ 1940 4 = 0 ∧
    word ℓ 1944 4 = 2 ∧ word ℓ 1948 4 = 2 ^ 31 ∧ word ℓ 1952 4 = 0 ∧ word ℓ 1956 12 = 0 ∧
    word ℓ 1968 4 = (if alongN (M ℓ) (N ℓ) then 1 else 0) ∧ word ℓ 1972 4 = 0 ∧ word ℓ 1976 36 = 0)

/-- The tensor maps, encoded by `cuTensorMapEncodeTiled` in the parameter block
(cutlass:../cute/atom/copy_traits_sm90_tma.hpp:1047–1059: no interleave, 128-byte L2 promotion, no float fill):
`A`'s at 128 and again at 640 (the fallback cluster's, the same cluster), `B`'s at 384 and 896, `out`'s as `C`
at 1408 and as `D` at 1664 (vllm:…/scaled_mm_sm100_fp8_dispatch.cuh:232–235 passes `out` as both), and no
other. Strides are the packed ones (vllm:…/scaled_mm_sm100_fp8_dispatch.cuh:214–220), which equal the tensors'
(vllm:csrc/quantization/w8a8/cutlass/scaled_mm_entry.cu:202–216). -/
abbrev Maps (ℓ : KLaunch) (d : KDecoded) (a b c : Nat) : Prop :=
  ((ℓ.maps.map (·.1)).Perm ([128, 384, 640, 896, 1408, 1664].map (block d + ·)) ∧
    ℓ.maps.lookup (block d + 128) = some (operand a (M ℓ) (K ℓ) 64) ∧
    ℓ.maps.lookup (block d + 640) = some (operand a (M ℓ) (K ℓ) 64) ∧
    ℓ.maps.lookup (block d + 384) = some (operand b (N ℓ) (K ℓ) 64) ∧
    ℓ.maps.lookup (block d + 896) = some (operand b (N ℓ) (K ℓ) 64) ∧
    ℓ.maps.lookup (block d + 1408) = some (output c (M ℓ) (N ℓ)) ∧
    ℓ.maps.lookup (block d + 1664) = some (output c (M ℓ) (N ℓ)))

/-- The scales (the epilogue's fusion parameters at 1280–1327, cutlass:epilogue/collective/
sm100_epilogue_tma_warpspecialized.hpp:286–293, :315): `a_scales`' address (1280–1287) and whether it has one
float per row (byte 1288), `b_scales`' (1296–1303) and whether it has one per column (byte 1304), each flag
`numel ≠ 1` (vllm:csrc/cutlass_extensions/epilogue/scaled_mm_epilogues_c3x.hpp:66–73, :140–148;
broadcast_load_epilogue_c3x.hpp:85–91, :298–304). Each has 1 or as many floats as rows (columns)
(vllm:csrc/quantization/w8a8/cutlass/c3x/scaled_mm_helper.hpp:15–25), at a multiple of 4 bytes, as PyTorch
places a `float` tensor (its storage aligned, its offset whole elements); vLLM checks no address. -/
abbrev Scales (ℓ : KLaunch) : Prop :=
  (word ℓ 1288 1 ≤ 1 ∧ word ℓ 1304 1 ≤ 1 ∧ word ℓ 1280 8 % 4 = 0 ∧ word ℓ 1296 8 % 4 = 0)

/-- The inputs: `A`'s `M·K` bytes, `B`'s `K·N` and the scales' floats are allocated and hold values: they are the
op's inputs, `A` and `B` 16-byte aligned (vllm:csrc/quantization/w8a8/cutlass/scaled_mm_entry.cu:209–215),
packed (:205–215) and contiguous (c3x/scaled_mm_helper.hpp:25). -/
abbrev Inputs (ℓ : KLaunch) (d : KDecoded) (a b : Nat) : Prop :=
  (a % 16 = 0 ∧ b % 16 = 0 ∧ (∀ j < M ℓ * K ℓ, Held ℓ d (a + j)) ∧ (∀ j < K ℓ * N ℓ, Held ℓ d (b + j)) ∧
    (∀ j < 4 * scalesA ℓ, Held ℓ d (word ℓ 1280 8 + j)) ∧ (∀ j < 4 * scalesB ℓ, Held ℓ d (word ℓ 1296 8 + j)))

/-- The output: `out`'s `2·M·N` bytes are allocated, 16-byte aligned (scaled_mm_entry.cu:209–215), and share no
byte with an input: the Python op allocates `out` afresh (vllm:vllm/_custom_ops.py:831) and passes it beside
inputs it holds; the C++ op's schema likewise marks `out` alone as written (vllm:csrc/torch_bindings.cpp:
118–121). Its initial contents are left free. -/
abbrev Output (ℓ : KLaunch) (a b c : Nat) : Prop :=
  c % 16 = 0 ∧ (∀ j < 2 * M ℓ * N ℓ, (ℓ.allocLoc 1 (c + j)).isSome) ∧
    (c + 2 * M ℓ * N ℓ ≤ a ∨ a + M ℓ * K ℓ ≤ c) ∧ (c + 2 * M ℓ * N ℓ ≤ b ∨ b + K ℓ * N ℓ ≤ c) ∧
    (c + 2 * M ℓ * N ℓ ≤ word ℓ 1280 8 ∨ word ℓ 1280 8 + 4 * scalesA ℓ ≤ c) ∧
    (c + 2 * M ℓ * N ℓ ≤ word ℓ 1296 8 ∨ word ℓ 1296 8 + 4 * scalesB ℓ ≤ c)

/-- The fixed contract for given input and output pointers. -/
def Host (ℓ : KLaunch) (d : KDecoded) (a b c : Nat) : Prop :=
  -- The front end's launch (`KLaunch.Admits`): PTX's ranges, the entry's directives (`.maxntid 256`), one argument
  -- within the parameter's 2048 bytes, disjoint allocations, each map well formed, in the parameter block, its tensor
  -- 16-byte aligned in an allocation. CUDA refuses a launch outside PTX's ranges, so none runs.
  ℓ.Admits d ∧
  -- A B300: the host takes this path on compute capability 10.0 to 11.x (vllm:csrc/quantization/w8a8/cutlass/
  -- scaled_mm_entry.cu:254–256); the B300 is our choice of scope, as the model has no measured `sm_100` arithmetic.
  ℓ.arch = Env.b300 ∧
  -- 256 threads a CTA: four one-warp roles and a 128-thread epilogue (cutlass:gemm/kernel/
  -- sm100_gemm_tma_warpspecialized.hpp:137–146, :399–401).
  ℓ.block = (256, 1, 1) ∧
  -- Clusters of 2 × 2 × 1 CTAs (vllm:…/scaled_mm_sm100_fp8_dispatch.cuh:106), launched as the cluster dimension with
  -- no fallback, so no preferred-cluster attribute (cutlass:gemm/device/gemm_universal_adapter.h:395–400, :509–519;
  -- cluster_launch.hpp:166–193). Each CTA's peer is the other of its pair along `x`.
  ℓ.cluster = (2, 2, 1) ∧
  -- The dynamic shared memory is `SharedStorageSize`, 230400 bytes (cutlass:gemm/device/gemm_universal_adapter.h:384;
  -- cluster_launch.hpp:204).
  ℓ.dyn = 230400 ∧
  Sizes ℓ ∧
  Fits ℓ ∧
  -- The scheduler's grid (`hostGrid`; cutlass:gemm/device/gemm_universal_adapter.h:381, gemm/kernel/
  -- sm100_gemm_tma_warpspecialized.hpp:384–396).
  ℓ.grid = hostGrid (M ℓ) (N ℓ) ∧
  Words ℓ ∧
  Maps ℓ d a b c ∧
  Scales ℓ ∧
  Inputs ℓ d a b ∧
  Output ℓ a b c

def Contract (ℓ : KLaunch) (d : KDecoded) : Prop := ∃ a b c, Host ℓ d a b c

section

variable {ℓ : KLaunch} {d : KDecoded} {a b c : Nat}

theorem Host.admits (h : Host ℓ d a b c) : ℓ.Admits d := h.1
theorem Host.arch (h : Host ℓ d a b c) : ℓ.arch = Env.b300 := h.2.1
theorem Host.threads (h : Host ℓ d a b c) : ℓ.block = (256, 1, 1) := h.2.2.1
theorem Host.cluster (h : Host ℓ d a b c) : ℓ.cluster = (2, 2, 1) := h.2.2.2.1
theorem Host.smem (h : Host ℓ d a b c) : ℓ.dyn = 230400 := h.2.2.2.2.1
theorem Host.sizes (h : Host ℓ d a b c) : Sizes ℓ := h.2.2.2.2.2.1
theorem Host.capacity (h : Host ℓ d a b c) : Fits ℓ := h.2.2.2.2.2.2.1
theorem Host.grid (h : Host ℓ d a b c) : ℓ.grid = hostGrid (M ℓ) (N ℓ) := h.2.2.2.2.2.2.2.1
theorem Host.words (h : Host ℓ d a b c) : Words ℓ := h.2.2.2.2.2.2.2.2.1
theorem Host.maps (h : Host ℓ d a b c) : Maps ℓ d a b c := h.2.2.2.2.2.2.2.2.2.1
theorem Host.scales (h : Host ℓ d a b c) : Scales ℓ := h.2.2.2.2.2.2.2.2.2.2.1
theorem Host.inputs (h : Host ℓ d a b c) : Inputs ℓ d a b := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem Host.output (h : Host ℓ d a b c) : Output ℓ a b c := h.2.2.2.2.2.2.2.2.2.2.2.2

end

/-- Static obligations on the decoded program. The sole shared declaration is the dynamic
array at line 14. The edit requires 1024-byte alignment. -/
@[mk_iff layout_iff]
structure Layout (d : KDecoded) : Prop where
  params : d.params.map (fun v => (v.base, v.size)) = [(262144, 2048)]
  globals : (d.V.vars.filter (·.space == .global)).isEmpty = true
  dirs : d.dirs = [.maxntid (256, 1, 1), .minnctapersm 1]
  peers : d.peers = true
  paired : d.paired = true
  shared : d.ext = some "_ZN7cutlass4smemE" ∧
    d.V.vars.filter (·.space == .shared) = [⟨"_ZN7cutlass4smemE", .shared, 1024, 0, 1024, []⟩]

instance (d : KDecoded) : Decidable (Layout d) := decidable_of_iff _ (layout_iff d).symm

-- Quick check on the decoded text. The proofs below take the static facts explicitly.
#guard (decodeKernelText text).toOption.any fun d => decide (Layout d)

/-! ## Three launches the contract admits

vLLM's launches for Llama-3.1-70B's linear layers in FP8 (hidden size 8192, MLP size 28672, 64 query and 8 key-value
heads of 128), with per-token and per-channel scales: `qkv_proj` (`N = 10240`, `K = 8192`) at 512 tokens, in a grid of
4 × 80 CTAs; `gate_up_proj` (`N = 57344`, `K = 8192`) at 8192 tokens, 64 × 448; `down_proj` (`N = 8192`, `K = 28672`) at
8192 tokens, 64 × 64, rasterized along `N`. -/

/-- `A` at `2^32`, `B` at `2^34`, `out` at `2^36` (its bytes leftover), `a_scales` at `2^38` and `b_scales` at
`2^39`. -/
def buffers (m n k : Nat) : List Alloc :=
  [⟨2 ^ 32, m * k, fun _ => some 0⟩, ⟨2 ^ 34, k * n, fun _ => some 0⟩, ⟨2 ^ 36, 2 * m * n, fun _ => none⟩,
    ⟨2 ^ 38, 4 * m, fun _ => some 0⟩, ⟨2 ^ 39, 4 * n, fun _ => some 0⟩]

/-- The maps by their offsets in the parameter block. -/
def tensorMaps (m n k : Nat) : List (Nat × Tmap) :=
  [(128, operand (2 ^ 32) m k 64), (384, operand (2 ^ 34) n k 64), (640, operand (2 ^ 32) m k 64),
    (896, operand (2 ^ 34) n k 64), (1408, output (2 ^ 36) m n), (1664, output (2 ^ 36) m n)]

/-- The parameter block: each word at its byte offset, the maps as the bits the launch reads them in (`mapBits`,
`mapOfBits`). -/
def paramBlock (m n k : Nat) : Nat :=
  let words : List (Nat × Nat) := [(4, m), (8, n), (12, k), (16, 1), (1280, 2 ^ 38), (1288, 1), (1296, 2 ^ 39),
    (1304, 1), (1920, tilesM m), (1924, tilesN n), (1928, 1), (1932, 2), (1936, 2 ^ 31), (1944, 2), (1948, 2 ^ 31),
    (1968, if alongN m n then 1 else 0)] ++ (tensorMaps m n k).map fun p => (p.1, mapBits p.2)
  (words.map fun p => p.2 * 2 ^ (8 * p.1)).sum

/-- **vLLM's launch** for `M × N × K`. -/
def launch (m n k : Nat) : KLaunch :=
  { grid := hostGrid m n, block := (256, 1, 1), dyn := 230400, args := [paramBlock m n k], allocs := buffers m n k,
    maps := (tensorMaps m n k).map fun p => (paramGeneric + 262144 + p.1, p.2), mapOf := mapOfBits,
    cluster := (2, 2, 1) }

/-- Allocations pairwise disjoint as a list are disjoint by index (`KLaunch.Admits`). -/
theorem allocs_disjoint {ℓ : KLaunch}
    (hpw : ℓ.allocs.Pairwise fun A A' => A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base) (k k' : Nat)
    (A A' : Alloc) (hk : ℓ.allocs[k]? = some A) (hk' : ℓ.allocs[k']? = some A') (hne : k ≠ k') :
    A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base := by
  obtain ⟨hk1, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  obtain ⟨hk2, rfl⟩ := List.getElem?_eq_some_iff.1 hk'
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact List.pairwise_iff_getElem.1 hpw k k' hk1 hk2 h
  · exact (List.pairwise_iff_getElem.1 hpw k' k hk2 hk1 h).symm

/-- A byte of an allocation among disjoint ones is named at its offset in it. -/
theorem allocLoc_in {ℓ : KLaunch}
    (hpw : ℓ.allocs.Pairwise fun A A' => A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base) {i : Nat} {A : Alloc}
    (hA : ℓ.allocs[i]? = some A) {a n : Nat} (hlo : A.base ≤ a) (hhi : a + n ≤ A.base + A.size) :
    ∀ j < n, ℓ.allocLoc 1 (a + j) = some (.heap i (a + j - A.base)) := fun j hj =>
  allocLoc_eq ℓ hA (by omega) (by omega) (Nat.mod_one _) Nat.one_pos fun k A' hk hne =>
    allocs_disjoint hpw k i A' A hk hA hne

/-- A byte of an allocation among disjoint ones, all of whose bytes start as numbers, holds a value. -/
theorem holds_in {ℓ : KLaunch} {d : KDecoded}
    (hpw : ℓ.allocs.Pairwise fun A A' => A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base) {i : Nat} {A : Alloc}
    (hA : ℓ.allocs[i]? = some A) (hi : ∀ b, (A.init b).isSome) {a n : Nat} (hlo : A.base ≤ a)
    (hhi : a + n ≤ A.base + A.size) : ∀ j < n, Held ℓ d (a + j) := fun j hj => by
  simp only [Held, allocLoc_in hpw hA hlo hhi j hj, Option.any_some, bne_iff_ne, ne_eq]
  exact init_alloc hA (hi _)

set_option maxHeartbeats 2000000 in
/-- Three admitted launches on the decoded layout. -/
theorem launches {d : KDecoded} (hd : Layout d) :
    ∀ s ∈ [(512, 10240, 8192), (8192, 57344, 8192), (8192, 8192, 28672)], Contract (launch s.1 s.2.1 s.2.2) d := by
  obtain ⟨hp,hg,hdirs,hpeers,_,_⟩ := hd
  obtain ⟨q, hq⟩ : ∃ q, d.params = [q] := by
    rcases e : d.params with _ | ⟨q, _ | _⟩ <;> rw [e] at hp <;> simp at hp
    exact ⟨q, rfl⟩
  rw [hq] at hp
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hp
  obtain ⟨hb, hs⟩ := hp
  have hblock : block d = paramGeneric + 262144 := by simp [block, hq, hb]
  have hargs : ∀ m n k, paramBlock m n k < 256 ^ 2048 → ∀ p x, (p, x) ∈ d.params.zip (launch m n k).args →
      x < 256 ^ p.size := by
    intro m n k hlt p x h
    simp only [hq, launch, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at h
    rwa [h.1, h.2, hs]
  have hoff : ∀ ℓ : KLaunch, (∀ A ∈ ℓ.allocs, A.base + A.size ≤ sharedGeneric) → ∀ A ∈ ℓ.allocs, ∀ c t n,
      A.base ≤ n → n < A.base + A.size → (d.vars ℓ.dyn).locateIn ℓ.clusters c t .generic 1 n = none :=
    fun ℓ hlow A hA c t n _ h2 => KDecoded.locateIn_low hg (by have := hlow A hA; omega) _ _ _ _
  intro s hs'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
  rcases hs' with rfl | rfl | rfl <;> dsimp only <;>
  · refine ⟨2 ^ 32, 2 ^ 34, 2 ^ 36, ⟨by decide, by decide, by simp [launch, hq], hargs _ _ _ (by decide +kernel),
      by decide, allocs_disjoint (by decide), hoff _ (by decide), by decide, fun p hp => ?_,
      by rw [hdirs, hpeers]; decide⟩, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by unfold Maps; rw [hblock]; decide +kernel, by decide +kernel,
      ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩, by decide, ?_, by decide +kernel⟩
    · simp only [launch, tensorMaps, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · exact ⟨by decide, ⟨q, _, by rw [hq]; exact List.mem_singleton.2 rfl, by rw [hb]; omega,
          by rw [hb, hs]; omega, by rw [hb]; decide +kernel⟩, by decide⟩
    · exact holds_in (by decide) (i := 0) rfl (fun _ => rfl) (by decide) (by decide +kernel)
    · exact holds_in (by decide) (i := 1) rfl (fun _ => rfl) (by decide) (by decide +kernel)
    · exact holds_in (by decide) (i := 3) rfl (fun _ => rfl) (by decide +kernel) (by decide +kernel)
    · exact holds_in (by decide) (i := 4) rfl (fun _ => rfl) (by decide +kernel) (by decide +kernel)
    · exact fun j hj => by rw [allocLoc_in (by decide) (i := 2) rfl (by decide) (by decide +kernel) j hj]; rfl

theorem inhabits {d : KDecoded} (hd : Layout d) : ∃ ℓ, Contract ℓ d :=
  ⟨_, launches hd (512,10240,8192) List.mem_cons_self⟩

end Lachesis.Gemm
