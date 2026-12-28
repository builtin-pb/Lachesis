# The call

FlashInfer's joint top-k and top-p sampler (`top_k_top_p_sampling_from_probs` with `filter_apply_order="joint"`, a3387d7baa, Apache-2.0) is **this kernel** as SGLang (6d3b39e41e) calls it on a B300 to draw the next tokens of a batch in which some request asks for top-k or top-p, and none for min-p or a seed. Its text is edited, in three places: one corrects a real error, by which a large batch read another request's probabilities, and two bring the text into our model (`edits.patch`, below). The claim is of one launch, whose inputs are written before it begins. **The text is nvcc 13.3's, and SGLang's own image runs another build**: FlashInfer's prebuilt wheel, made from the shipped source, without the edits, by CUDA 13.4.1; nvcc 13.4's text differs from this one in a few instructions, and nothing is proved of it (below, Whose build).

**Which calls take this text:** `filter_apply_order="joint"`, `deterministic=True` (the default), `indices` absent or int32, and a vocabulary that 4 divides. SGLang's call is one (`python/sglang/srt/layers/sampler.py:426-432`); the recorded launch is 32 requests of 151,936 tokens (Qwen3), a top-k and a top-p for each, no `indices`.

**Left out**, each another kernel or another build:

- FlashInfer's own default order, `"top_k_first"` (P2565). It means something else too: there top-p cuts what is left of the row after top-k, renormalized.
- SGLang's other batches: with min-p, another kernel of FlashInfer's; with a seed, or with none of the three limits, PyTorch's sampler (`sampler.py:216, 368, 390-404`).
- `indices` of int64; `deterministic=False`.
- A vocabulary that 4 does not divide, such as GPT-2's 50,257 or MiniCPM-V's 151,666.

Files: line numbers refer to FlashInfer a3387d7baa, before edits; H is `include/flashinfer/sampling.cuh`, C is `csrc/sampling.cu`, P is `flashinfer/sampling.py`.

`S:` is a line of PTX's text (`reference/ptx-isa-9.4.txt`), and a name such as D-LO a place where our model differs from PTX or chooses a reading (`Lachesis/SURFACE.md`).

## What the host gives

P2540–2554 and P2776–2790 select the joint operation. The Python default for deterministic sampling is true (P2566). P610–620 and C312–313,327–335 give float probabilities and 32-bit IDs when indices are absent or int32. The other ID width runs a different text. H2063–2073 tries split rows only where H1663–1666 allows them, on compute capability major 9. With automatic device selection `flashinfer/compilation_context.py` lines 293–295,311–314,359–366 select `sm_103a` for 10.3. The text fixes the allowed architecture through `KLaunch.Admits.target` (S:47975–47992).

| Clause of `Contract` | Source and caller obligations |
|---|---|
| Positive B, grid (B,1,1) | P615,621 and C317 give the number of outputs. H2079 launches one block each. A zero grid cannot run. |
| Block (1024,1,1), cluster (1,1,1) | H80–83,2076–2080,2092. Plain CUDA launch with no cluster attribute or required cluster shape (S:1681–1685). |
| 2,080 dynamic shared bytes | H98–99,1244–1249,2078,2089–2092 allocate the size of the instantiated temporary storage. The two pairs fit the storage union. |
| V divisible by four | C318,328 and H2074,2085–2088 select four floats per vector by gcd. The contract reads the passed 32-bit dimension. No assertion about conversion of larger tensor sizes. |
| Seed and offset strides 0 or 1 | C35–59,314–315,336–341 check each tensor's device, type, dimension and length (one or B). H1234–1239 broadcasts a singleton or selects one 64-bit word per output. A null pointer selects a scalar. |
| Each selected row exists | P615,621 and H1240 give the output's own row when indices are absent. With indices, P2611–2616 requires a valid row from the caller. C312–313 checks types only. Rows may repeat. |
| Input ranges, alignment, initialization | H1228–1230,2081–2083 order the arguments. P610–620 and C304,307,328–334 give a contiguous matrix of floats, optional int32 indices of length B and optional int32 and float thresholds per row (C319–320 and `csrc/sampling_utils.h` lines 27–39). H1240–1242,1265–1267 use those layouts. The caller supplies written device bytes with natural alignment, contiguous threshold and index arrays, and a 16-byte aligned probability base for vector loads (S:5605–5614). In particular a contiguous view can begin at an unaligned offset. Inputs may overlap. |
| Output ranges, alignment, separation | P616,621–622,630–644 and C305–313,332 allocate a fresh int32 and a fresh boolean per output. The two arrays are disjoint from each other and the inputs. Their initial contents are free. |

The launch conditions common to all kernels, including the grid and argument limits and disjoint allocations outside the generic windows, are in `KLaunch.Admits`. No assumption about normalized probabilities, thresholds or random words enters safety.

## Building the text

Apply `edits.patch` with `-p1` in a tree with the FlashInfer header under `include` and toolkit CUB under `cccl`. Put these directories first on the include path. If only the two edited headers are copied, follow them with the original FlashInfer include directory and its `flashinfer` subdirectory for sibling headers. Compile a translation unit that calls the sampler, as `csrc/sampling.cu` does, with nvcc 13.3.73, `-arch=sm_103a` and `-fmad=false`; keep the header, extern shared declaration and the one sampler entry. Omit unused globals, constants and CUB's empty entry. The resulting PTX assembles with `ptxas -arch=sm_103a`.

**The edits** (`edits.patch`), and the flag `-fmad=false`, which writes the rounding on every float operation that the compiler makes:

* **E-row64** corrects the kernel. As shipped a row's place, `row_idx * d`, is a 32-bit product (H1240, 1266; `mul.lo.s32` at line 198 of the shipped PTX, S:9573–9596). Past 2³² entries it wraps, so with 151,936 tokens the rows from 28,268 on are drawn, in part or whole, from another row's probabilities; row 32,768 at width 131,072 reads row 0. The edit widens the row at H1240 and takes the drawn id as unsigned where it is added (H1294). **That each output reads its own inputs alone is so of the edited text, not of the FlashInfer that one installs.** It takes more than 17 GB of probabilities to get there.
* **E-reduce-pairs** changes nothing that the kernel computes. It adds the two weights and the two counts separately (H1320–1340). As shipped they travel as pairs of a float and an int through 64-bit registers of which one half was never written (62 places), which our model alone calls a fault (D82), though that half is dropped.
* **E-cub-rn** marks the addition in `cub/warp/specializations/warp_reduce_shfl.cuh:211`, ten inline assembly sums that the flag does not reach. A kernel claim asks for every rounding in writing (D-UNF, S:11662–11667). Neither `bra.uni` is guarded (D-UNI).

**Whose build.** The text is nvcc 13.3.73's, for `sm_103a`. SGLang's released image does not compile this kernel: it is built on CUDA 13.4.1 with FlashInfer's prebuilt wheel `cu134` (SGLang's `.github/workflows/_docker-build-and-publish.yml:173-175`, `docker/Dockerfile:324, 333`), which CUDA 13.4.1 makes (FlashInfer's `ci/cuda-versions.json`). The module `sampling` is in it (`flashinfer/aot.py:1189` at v0.7.6.post1), and FlashInfer loads it before it would compile anything (`flashinfer/jit/core.py:580-614`). Without the wheel the nvcc of the machine compiles. This is read from the sources; the wheel itself was not opened. The same source with the same edits, compiled by each with the CUB that FlashInfer pins (statements of the kernel; barriers, shuffles, reductions and atomics are the same in the same order in all four, and our front end reads them all):

| nvcc | statements | against this text |
|---|---:|---|
| 13.3.73 | 1,485 | the same but for names: the pinned CUB changes nothing |
| 13.4.59 | 1,485 | 3 other opcodes |
| 13.2.78 | 1,482 | about 9 other opcodes |
| 13.0.88 | 1,573 | about 100 moves more, and some 30 other opcodes, words typed `.f32` for `.b32` |

**Time.** This kernel's own time, not a served model's, on a B300 with nothing else running, against the library's build: the mean of 5 processes, with the least and the greatest.

| Load | As shipped, µs | With the edits |
|---|---:|---:|
| 4 requests | 122.3 | −1.0 % (−1.0 to −1.0) |
| 32 requests | 155.1 | −1.2 % (−1.2 to −1.1) |
| 128 requests | 173.9 | −1.2 % (−1.3 to −1.1) |

