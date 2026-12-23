# Lachesis in detail

The short version is in [README.md](README.md).

Lachesis is a formal model of NVIDIA's PTX in Lean 4. To test that it matches real GPUs, we checked it against more than 2,000 litmus tests: small PTX programs whose expected outcomes come from runs on A100, H200 and B300 GPUs, or from the manual's text. Wherever the checker reaches a verdict, the model allows the outcomes our GPUs showed, except in a few compiler bugs, each recorded by its test, and where the compiler fuses an unmarked float multiply and add, as PTX lets it, which Lachesis reads unfused and flags with a warning. We then used it to prove that FlashAttention-4's forward kernel for Blackwell, with small edits, never races, faults or hangs, and that on bounded inputs every output element it writes lies within an explicit error bound of exact attention. Measured on a B300 with real and random inputs, its outputs stayed well inside that bound. We also proved eight more production kernels safe, together with what they compute, among them the FP8 and 4-bit matrix multiplications that vLLM runs on Blackwell, whose blocks work in pairs on one tensor-core product.

Such proofs need precise semantics, yet PTX's manual is prose, and it says little about many orderings that kernels rely on, above all around the asynchronous units of recent GPUs: TMA (Tensor Memory Accelerator) copies, mbarriers, thread-block clusters and Blackwell's tensor-core instructions (`tcgen05`). A kernel that gets one of these orders wrong can pass every test and still fail rarely, so only a proof shows it right, and a model precise enough for proofs has to decide what the text leaves open. Lachesis is such a model: it states the semantics of PTX ISA 9.4 as Lean definitions, in three parts:

- the steps each thread may take;
- a memory model over whole executions. It works per byte, with PTX's scopes, and with its proxies, the separate paths by which units such as TMA reach memory;
- a front end that reads PTX text straight into the model, from a litmus test of a few threads to a whole compiled kernel.

To decide what the text leaves open, we took the reading our hardware tests support wherever the manual is thin or ambiguous, and marked it as a departure from the text.

Lachesis's front end reads PTX as compilers emit it: debug line information, `.v8` vector accesses, mixed-precision FMA, clusters laid out in x, y and z, `tanh.approx.f32` within PTX's stated error, the `sin` and `cos` approximations (left unconstrained, as are float-to-integer conversions) and, with a warning, `bra.uni` read as `bra` and a float `add`, `sub` or `mul` without a rounding mode read as unfused round-to-nearest (`.rn`).

## Results

Two results show that the model is faithful and useful: its verdicts on litmus tests, and its kernel proofs.

### Litmus tests against our GPUs

A litmus test checks the model against our GPUs on one small program. The tests in `litmus/` each place a few threads in CTAs (thread blocks) and clusters, and name an outcome: the values their loads return, or memory's final state. Take `litmus/memory/mp-release-gpu-flag-fence-acq-rel-cta-stale-plain.litmus`. In it, thread 0 of CTA 0 writes data `d` and then releases a flag `f`. Thread 0 of CTA 1 loads `d` once, waits for the flag, issues a fence and loads `d` again (a line `thread C T` begins thread T of CTA C):

```
thread 0 0
  st.global.u32 [d], 1;
  st.release.gpu.global.u32 [f], 1;
thread 1 0
  ld.global.u32 %r0, [d];
  LP:
  ld.relaxed.gpu.global.u32 %r1, [f];
  setp.eq.u32 %p1, %r1, 0;
  @%p1 bra LP;
  fence.acq_rel.cta;
  ld.global.u32 %r2, [d];
reads 1 0 1 0
```

The outcome `reads 1 0 1 0` names a thread, numbered from 0 in file order, and the values its loads return in program order: the reader, thread 1, reads 0, then 1 (the flag is set), then 0 again. Its second load of `d` is stale. That stale read appeared on all three of our GPUs. It is allowed because the fence's `.cta` scope does not reach a thread in another CTA, and the hardware uses that freedom: the first load left `d` in the reader's L1 cache, and nothing invalidated it. The model agrees: its checker, `evtchk`, admits the outcome and judges the program racy, since nothing orders the reader's plain loads of `d` after the write.

Wherever the checker reaches a verdict, the model allows the outcome a GPU showed, with two exceptions, both the doing of ptxas, NVIDIA's PTX assembler. In a few tests ptxas miscompiled the program; the test then expects what PTX says and names the bug. In four others it fused an unmarked float multiply into an add or subtract, which the front end reads unfused for convenience and flags with a warning; no kernel theorem rests on that reading, as every proved kernel's text marks each such operation with its rounding, which the claim of each production kernel states. In the other direction, it judges bad, or refuses, all but a few of the programs that a GPU broke or that PTX calls racy or undefined; the ones it certifies clean are known gaps, listed in `Lachesis/SURFACE.md`. When it refuses a construct, the model names it rather than guess its meaning: a program that uses one does not load, so it is never judged safe. About a tenth of the tests stay undecided, though, mostly because they run past the checker's time limit.

### FlashAttention-4: safe and accurate

Beyond small tests, we used the model to prove real kernels safe and accurate. The largest is FlashAttention-4's one-CTA, non-causal forward kernel (`kernels/fa4-1cta.ptx`), compiled from FlashAttention's CuTe DSL source for fp16 inputs and a head dimension of 128; the proofs assume it runs on a B300 (`sm_103a`), whose measured tensor-core arithmetic the model uses. Of its theorems, the one to read first is `Lachesis.FA4.Out.host_attention` in `Lachesis/Proofs/FA4/Theorem.lean`. It decodes the kernel's PTX once and, for every launch that FlashAttention's host code sets up (any batch, head count, query length and grid size within 32-bit indexing, and up to 2^20 keys), proves three things:

- **Safe** (`Prog.Safe`): no execution races or faults, and none hangs or runs forever. A fault is a step PTX leaves undefined, such as an out-of-bounds or misaligned access, or a resource such as Tensor Memory left held at exit.
- **Realizable:** some complete run exists, so the bound below is not vacuous.
- **Accurate:** if the inputs are finite, the softmax scale is positive and V's entries are at most 2^15 in magnitude (`Values`), every complete run leaves each output and log-sum-exp element finite and within the error bounds below of exact attention over the reals, on every row whose score size κ (below) is at most 2^10.

`attention`, in the same file, proves the same for every launch the kernel's contract admits (`Contract`: valid sizes and tensor maps, output columns a multiple of 8, initialized inputs, outputs allocated apart from them, no index overflow); `host_attention` follows from it at the host's own sizes. Both theorems concern the kernel with small edits, mostly fences and waits added where PTX, or our strict model, needs an order the code does not state; `kernels/index.json` gives each edit's reason.

**The error bound.** To state the bound, note that each output element is a weighted mean: exact attention at row i and column e is O = Σⱼ pⱼ V[j,e], with softmax weights pⱼ computed exactly from the same half-precision inputs (`attnO`). Write A = Σⱼ pⱼ |V[j,e]| for the same mean of the magnitudes (`meanAbsV`), M for the column's largest |V[j,e]|, B = ⌈keys/128⌉ for the number of 128-key blocks the kernel steps through, and κ for the row's score size: the largest c·Σₖ |Q[i,k]|·|K[j,k]| over the keys j, where c is the kernel's single-precision multiplier, the softmax scale times log₂ e, and each nonzero entry counts as at least 2⁻¹⁴ (`κ`). In these terms, the theorem bounds each output element Ô by (`Precision.half.error`):

```
|Ô − O|  ≤  ε·A + δ·M + 2⁻²⁵,     ε = 3·2⁻¹¹ + (B + κ)·2⁻¹⁷,     δ = 5B·2⁻²⁰
```

and each log-sum-exp element within 2⁻¹³ + B·2⁻¹⁹ + κ·2⁻¹⁸ of the exact one, plus 2⁻²² of its magnitude (`logError`).

Each term of ε pays for one source of error. The constant 3·2⁻¹¹ is three units of half precision's rounding error (2⁻¹¹): one for rounding the probabilities P to half before the P·V product, one for rounding the output to half, and one for the exponentials, the reciprocal and the remaining single-precision roundings. B·2⁻¹⁷ pays for accumulating across the key blocks: the tensor cores' sums of P·V and the running row sum, with the rescaling each new row maximum brings. κ·2⁻¹⁷ pays for the scores, which the tensor cores compute with an error proportional to the size of their products, and which the exponential turns into relative errors in the weights. Unlike ε's terms, the absolute terms δ·M and 2⁻²⁵ do not scale with A. The first comes from rounding probabilities: a probability rounded to half can lose up to 2⁻²⁵ however small it is, which charges |V| rather than the weight; over a block's 128 keys that is 4·2⁻²⁰·M, and the fifth 2⁻²⁰ covers smaller absolute terms. The second is the output's own rounding near zero, where half's spacing is 2⁻²⁴.

A bound relative to A, rather than to |O|, is the standard form for sums and inner products: rounding perturbs each term by a small relative amount, so the error scales with the sum of the terms' magnitudes, not with the sum itself (Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002, §3.1 and Chapter 4). Divided by |O|, the main term becomes ε·A/|O|, and A/|O| is the condition number of the weighted sum: it is large only where V's signed entries cancel, and there even one rounding of each term can cost a relative error of that size. Our B300 runs show this. In a synthetic column whose V entries, thousands in magnitude, nearly cancel, exact attention is −0.0103 and the kernel wrote 0.369: an error 37 times the exact value, yet 4% of the bound, because A there is 6,177.

At common sizes the bound is small: at 8,192 keys (B = 64), with the usual softmax scale 1/√128 and query and key entries at most 1 in magnitude, κ ≤ 16.33, so each output element is within 0.21% of A (about four units of half precision's rounding error), plus 0.031% of M and 3·10⁻⁸. Each log-sum-exp element is within 0.00031, plus its exact value divided by 2²².

**Measured against the bound.** To see how close real outputs come to the bound, we ran the edited kernel on a B300 and checked every output element against it. We used 141 input configurations, from random and structured inputs (peaked scores, outliers, subnormals) with up to 131,072 keys to real activations of Mistral-7B over 32,768 tokens: about 200 million output elements in all. None exceeded its bound. On these inputs, at its tightest the bound was about twice the measured error, and the typical element used under 1% of it (`hardware/b300-2026-12-14/T1552/`).

We then built inputs to push each term of the bound as far as the kernel's arithmetic allows, and predicted every output with a CPU simulation of that arithmetic before the run. Every output the B300 wrote matched its prediction bit for bit, and none exceeded its bound: on outputs of normal size the error reached 0.65 of the bound, and on a subnormal output it used the absolute term 2⁻²⁵ in full (`hardware/b300-2026-12-14/T1554/`). So on outputs of normal size the bound is within a factor of about 1.5 of what the kernel can reach, and its absolute term is reached exactly.

**Determinism and batch invariance.** On the rows the error bound covers, `determinism` and `batch_invariance` (`Lachesis/Proofs/FA4/Invariance.lean`) prove that the final output and log-sum-exp bits do not depend on the run. `determinism` compares two complete executions of one launch. `batch_invariance` compares two launches that agree at the same batch index in both: the same sequence lengths, head count, softmax scale and Q, K and V bits there. Their addresses, strides, padding, other batches, batch count and number of persistent CTAs may all differ, and nothing ties the two executions' schedules or memory events together. Both theorems assume that in both executions every approximate instruction (`ex2`, `rcp`, `lg2`) returns one fixed function of its instruction and inputs. Our GPU tests support this for the instructions as they run: each is one run-time function within PTX's bounds under ptxas 12.9 to 13.3, with identical error counts and worst cases on A100, H200 and B300 (T908), and the same across lanes, warps and CTAs (T909). But ptxas may fold a constant input to a different value, even at one PTX instruction on some paths (T1363), so the assumption concerns the compiled binary. In the binaries our B300 runs of the error bound used (ptxas 12.9 and 13.3), each of the kernel's 229 approximate instructions compiles to a single run-time instruction, none folded. `common_choices` shows the assumption is never vacuous: every such function that PTX allows is realized by a complete run of every launch the contract admits.

### The causal kernel, an optimizer, a merge and a router

We proved four more kernels, each for every launch its contract admits; their PTX is in `kernels/`.

- **FlashAttention-4's causal forward kernel with cluster launch control** (`kernels/fa4-clc-causal.ptx`; compiled from FlashAttention's CuTe DSL source for bf16 inputs and a head dimension of 128), with small edits recorded in `kernels/index.json`. Its CTAs are persistent: each starts on its own tile, then asks the hardware (`clusterlaunchcontrol.try_cancel`) to cancel a cluster that has not started and takes over its tile, until a request fails; the causal mask gives each tile its own number of key blocks. `Lachesis.FA4Clc.causal` (`Lachesis/Proofs/FA4Clc/Theorem.lean`) proves it safe, with a complete run, for every launch its contract admits and every cancellation outcome the model allows. `Lachesis.FA4Clc.causal_attention`, in the same file, adds that when the tensor maps have the usual layout, the grid covers every query row, and the inputs are finite with |Q|, |K| ≤ 2¹⁶ and |V| ≤ 2¹⁵, every output element and log-sum-exp of a row whose scaled scores stay moderate (`κ` ≤ 2¹⁰) ends within an explicit bound of exact causal attention; for an 8,192-key row with |Q|, |K| ≤ 1 and the usual scale, the output error is at most 0.0095 A + 0.00004 M + 2⁻¹³⁴ (A the attention-weighted mean of |V|, M its largest value), and the log-sum-exp error at most 0.00031 plus 2⁻²² of its value. `partial_grid` shows the coverage condition is needed: the contract alone admits a grid that skips rows.

- **NVIDIA TransformerEngine's FusedAdam** (`kernels/te-fused-adam.ptx`; four fp32 tensor lists, 32-bit indices, built with fast math), with small edits, chiefly its unmarked float adds, subtracts and multiplies marked `.rn` so that ptxas keeps them unfused. `Lachesis.Adam.safe` and `Lachesis.Adam.realizable` (`Lachesis/Proofs/AdamW/Theorem.lean`) prove it safe in both its AdamW and L2 modes, with a complete run, for chunks of up to about 2³¹ elements (TransformerEngine's Python optimizer uses 65,536). Beyond safety, if an element's inputs are finite and its intermediate values stay in the ranges `Values` states, `Lachesis.Adam.output` (`Lachesis/Proofs/AdamW/Output.lean`) proves that element's final parameter and moments finite and within an error budget Φ of the exact real update, which Φ computes from those inputs. For a first AdamW step on a parameter near 0.02, with learning rate 10⁻³, β₁ = 0.9 and β₂ = 0.999, the budget is 1.6·10⁻⁷ of the parameter, under three units of single precision's rounding error (2⁻²⁴).
- **SealKV's narrow split-KV merge** (`kernels/sealkv-reduce.ptx`, from Dao-AILab's SealKV, which compresses the KV cache to a few bits for LLM inference). It combines the split decoder's fp32 partial outputs and log-sum-exps into bf16 output, one warp per row; built with `-fmad=false`, which marks every float operation's rounding, and with five accumulations of the source respelled `fmaf`, so that ptxas's machine code is that of the original build. `Lachesis.SealKV.narrow_merge` (`Lachesis/Proofs/SealKV/Theorem.lean`) proves it safe, with a complete run, and, under premises on the stored partials and log-sum-exps, every merged element finite and within an explicit bound of the exact merge over the reals. At 13 split pieces or fewer, the bound is 0.394% of the column's largest partial plus a subnormal floor, of which bf16's own rounding of the result is 0.391%.
- **FlashInfer's DeepSeek-V3 router** (`kernels/fi-routing-dsv3.ptx`, `routingMainKernel`), which picks each token's 8 experts out of 256 in 8 groups; its source is unedited, built with `-fmad=false` beside FlashInfer's own flags, which marks every float operation's rounding. `Lachesis.Router.router` (`Lachesis/Proofs/Router/Theorem.lean`) proves it safe, writing global memory only in its output arrays, and with a complete run. It also proves that every complete run clears the expert-count histogram, if one is given, and, whenever the scores the kernel computed are finite, writes for each token exactly the eight best experts by those scores, in descending order with ties to the lower index, from the four best groups. As the model lets `tanh.approx` return any value within PTX's 2⁻¹¹ relative error, this ranks the scores the kernel computed rather than the logits themselves.

### Matrix multiplication, sampling and FP8 casting

The next four kernels order their work in ways the ones above do not. In both matrix multiplications, two thread blocks share each tensor-core product and load data for each other, and buffers of shared and Tensor Memory are refilled while earlier uses are still in flight; in the FP8 one, clusters also take tiles at run time. The sampler's 1,024 threads loop until each draw is accepted, a number of rounds that depends on the data. The cast passes each block's input and output through four stages of asynchronous copies. For each kernel the theorems state the claim (safe, with a complete run, for every launch its contract admits) and, for every complete run, what it computes and how far that is from exact arithmetic. All rest on Lean's three standard axioms alone, with no compiled check.

Their proofs are in [`Lachesis/Proofs/Snapshot/`](Lachesis/Proofs/Snapshot/).

- **vLLM's FP8 matrix multiplication** (`kernels/vllm-cutlass-scaled-mm-fp8-m256plus.ptx`, `cutlass_scaled_mm` on CUTLASS v4.7.1). `Lachesis.Gemm.claim_within` (`Fp8Gemm/Theorem.lean`) covers, on a B300, every size vLLM launches this build on, the one for `bf16` output without a bias: more than 256 rows, columns and inner dimension multiples of 16, each matrix within the GPU's memory, with one scale for a matrix or one for each row and column. Write O for an element's exact value and S for the total size of its scaled terms, the sum of their magnitudes with each subnormal FP8 number counted as the smallest normal one. Where the element's row, column and scales are finite and S, taken with a row scale of at least 1, is at most 2¹¹⁹, the output is within just over 2⁻⁸ of |O|, `bf16`'s rounding, plus 5⌈K/32⌉·2⁻²² of S, plus a floor below 10⁻³⁸ at scales of ordinary size: at an inner dimension K of 8,192, 0.39% of |O| and 0.031% of S.
- **FlashInfer's 4-bit matrix multiplication** (`kernels/fi-mm-fp4-cutedsl.ptx`, `mm_fp4` with the CuTe DSL backend, which vLLM calls for NVFP4 checkpoints). FlashInfer compiles this kernel by shape; the file is the build it picks for Llama-3.1-70B's query, key and value projection at 8,192 tokens. `Lachesis.Fp4.claim_within` (`Fp4Gemm/Theorem.lean`) proves that build for every launch on a B300 of more than 512 rows, columns a multiple of 8 and inner dimension a multiple of 32, each matrix within the GPU's memory. With no NaN among the scale factors, a finite `alpha` and S ≤ 2¹²⁰ (a subnormal scale factor counted as the smallest normal one), each element is within just over 2⁻⁸ of |O| plus 5⌈K/256⌉·2⁻²³ of S plus a floor below 10⁻³⁹: at K = 8,192, 0.39% of |O| and 0.002% of S. Both contracts ask that the inputs were written.
- **FlashInfer's top-k top-p sampler** (`kernels/fi-topk-topp-sampling.ptx`, `top_k_top_p_sampling_from_probs` with `filter_apply_order="joint"`, as SGLang calls it). It draws a token from each row of probabilities by rejection, without sorting the row. The theorems are in `Sampling/Theorem.lean`:
  - `Lachesis.Samp.kernel` and `samples`: it is safe for any batch and any vocabulary that is a multiple of 4, and it uses exactly the numbers cuRAND's generator gives for its seed.
  - `Lachesis.Samp.random_draws`: if those numbers were independent and uniform, any token, or set of tokens, would come with its top-k top-p chance to within δ/(a − δ), where a is the share of the row that the kept tokens hold and δ = 6·10⁻⁷·(1,000 + kept) + 3·((V + 65,536)/2³² + the row sum's distance from 1), for a vocabulary of V. For up to 131,072 tokens whose probabilities sum to 1 within 10⁻⁵, that is 0.2 percentage points where at most 1,000 tokens are kept and hold at least 0.7 of the row (`off_typical`). It grows with the number kept, to about 1.1 points at 15,000 and under 9 where nothing is cut, and says nothing for a small top-k on a nearly flat row. The top-p it meets is within 0.005% of the one asked for.
  - `Lachesis.Samp.accurate`: for each seed, the token written is one that rejection sampling in exact arithmetic writes, with top-p and each random fraction off by at most (V + 65,536)/2³².

  The last two need V < 2³¹, probabilities in [0, 1] of which one is at least 2⁻¹²⁶, `top_k` at least 1 and a normal positive `top_p`. That the generator's numbers behave like random ones is assumed, and nothing is said of two outputs together. Four conditions of the contract are the caller's to meet: every row index is in range, the inputs were written, `probs` is 16-byte aligned, and the thresholds and indices are contiguous and on the GPU.
- **NVIDIA TransformerEngine's FP8 cast** (`kernels/te-cast-fp8.ptx`, `quantize_1D`, one scale for a tensor). `Lachesis.Cast.kernel_claim`, `kernel_output` and `kernel_accurate` (`Fp8Cast/Theorem.lean`) cover `bf16` tensors of a multiple of 16,384 numbers, in the text a B300 runs, the file with its target read as `sm_103a`. Each FP8 number times the stored inverse scale is within 6% of its input, or within 0.001/scale where that is more, an input beyond ±448/scale counting as ±448/scale; and the running maximum, if it starts as a magnitude, ends as the exact one, NaNs skipped. The last theorem asks for a finite scale of at least 2⁻¹²⁰ and a launch not told to skip. The contract asks that a running maximum, where one is passed, was initialized.

The first three are edited in their source and recompiled; the cast is not edited. The files name the target they were compiled for, `sm_100a`, while the matrix multiplications' theorems speak of a B300, which runs `sm_103a` code: compiled for `sm_103a`, each of the four kernels has the same PTX instructions. All four are compiled so that no float multiply and add fuse. Costs are medians on a B300, with outputs bit for bit the same; the cast, whose machine code is TransformerEngine's own, needed no run:

| Kernel | Edits | Time they cost |
|---|---|---|
| FP8 matrix multiplication | eight: stronger alignment and scopes, `tcgen05` fences, no one-shot barrier probes, ordered tile requests, and each block of a pair loading its partner's data | 2.7–4.0%, nearly all of it the last |
| 4-bit matrix multiplication | six: the same kinds, and every lane, not one, freeing Tensor Memory | 2.2–4.4% for one launch, 1.2–2.9% back to back |
| Sampler | three: sums reduced in pairs; a row's place computed in 64 bits; and one rounding spelled out | none: −1.2% to +0.2% |
| FP8 cast | none | none: the same machine code |

`kernels/index.json` gives each edit's reason, its patch in `kernels/edits/` and the command that rebuilds the file here from the patched source.

### Small kernels

Eleven small kernels, each showing a pattern that real kernels use, are proved from their PTX text too, each for every launch its contract admits:

| Theorem (namespace `Lachesis`) | File (`Lachesis/Proofs/Small/`) | Pattern |
|---|---|---|
| `K1.guarded_store` | `K1/Theorem.lean` | a store guarded by the thread's index |
| `K2.loop_exit` | `K2/Theorem.lean` | a counting loop, and the input on which it never exits |
| `K4.scan` | `K4/Theorem.lean` | a running float sum over an array |
| `KScale.scaled_store` | `KScale/Theorem.lean` | a correctly rounded float scaling |
| `BarHandoff.claim` | `BarHandoff/Theorem.lean` | a hand-off between two warps through `bar.sync` |
| `T04.claim` | `T04/Theorem.lean` | a CTA-wide tree reduction in `bar.sync` rounds: thread 0 of each CTA stores the CTA's tree of float additions to its output element, wherever the tree is a number |
| `MbHandoff.claim` | `MbHandoff/Theorem.lean` | a hand-off through an mbarrier: a releasing arrive, an acquiring wait loop |
| `CopyHandoff.claim` | `CopyHandoff/Theorem.lean` | a TMA bulk copy completing on an mbarrier |
| `RingKernel.claim` | `RingKernel/Theorem.lean` | a two-slot mbarrier ring over any number of rounds |
| `MmaHandoff.claim` | `MmaHandoff/Theorem.lean` | a `tcgen05.mma` into Tensor Memory, handed over through `tcgen05.commit` |
| `LastArriver.claim` | `LastArriver/Theorem.lean` | many CTAs adding to one counter, the last reading what all wrote |

The last seven are proved safe in the same sense as FlashAttention-4 (`Prog.Safe`), together with what they output. For the first four, by contrast, the proofs give the output of every complete run and show (with each file's `defined`) that no step is undefined and no complete run faults or hangs; on one input `K2`'s loop never exits, so no run completes.

### Safe programs run

A claim about every complete run would hold vacuously if no run completed. `Exist.realizable_of_safe` (`Lachesis/Proofs/Exist/Theorem.lean`) rules this out: every safe program meeting `Fit` has complete runs of all its threads with an admitted execution. Its serial form, `serial_of_safe`, orders the events so that each read takes the last write to each of its locations. `Fit` (`Lachesis/Proofs/Exist/Fit.lean`) covers what a single step cannot check, such as the lanes of one warp agreeing on a CTA barrier's count. Every kernel proved safe here meets it by `fit_of_decoded` (`Decoded.lean`).

## Build and run

Every proof and litmus verdict above can be rebuilt on one machine. You need [elan](https://github.com/leanprover/elan), which installs the Lean version that `Lachesis/lean-toolchain` names. From the repository's root:

```
cd Lachesis
lake exe cache get                    # Mathlib's prebuilt files
lake build Lachesis Sources evtchk    # model and front end, every proof, the checker
```

The full build took 47 minutes on 32 cores of our machine, within 64 GB of memory and with Mathlib prebuilt. If Lean stops with "failed to create thread", set `LEAN_NUM_THREADS=4` and build again: the modules already built are kept. To build one kernel's proof, name its module: `lake build Proofs.FA4.Theorem` for FlashAttention-4, `Proofs.AdamW.Output`, `Proofs.SealKV.Theorem` or `Proofs.Router.Theorem` for others, and `Proofs.Snapshot.Fp8Gemm.Theorem`, or `Fp4Gemm`, `Sampling` or `Fp8Cast` in its place, for these four. To build only the model and the checker, run `lake build Lachesis evtchk`.

Once built, `evtchk` checks a test:

```
lake exe evtchk ../litmus/memory/mp-release-gpu-flag-fence-acq-rel-cta-stale-plain.litmus
```

`evtchk` prints one line per file:

```
PASS	../litmus/memory/mp-release-gpu-flag-fence-acq-rel-cta-stale-plain.litmus	allowed	bad [race], outcome admitted, search stopped at the witness	execs 2	programs 1	36 ms	checked	outcome checked 30 ms, race checked 30 ms	race thread 0 instruction 0 (st) / thread 1 instruction 3 (ld)
```

It gives whether the verdict meets the expectation (`PASS`), the file, its expectation, the model's verdict (here the program races and the outcome is admitted), the search's size and time, whether the runs found passed the proved check (`checked`), and the racing pair of instructions.

`evtchk` takes any number of files. To check every test, give each a time limit and run several at once; on our 256-core machine this took about 16 minutes:

```
find ../litmus -name '*.litmus' | xargs -P 24 -n 1 .lake/build/bin/evtchk --time 90
```

The `checked` field matters because the search is untrusted. When it finds a run that shows the outcome, a race or a fault, a check proved in Lean (`Lachesis/Tools/Cert.lean`) judges that run by the model's definitions, and the line says `checked` if the check accepts it. But a verdict that no such run exists (an outcome forbidden, a program clean) rests on the search alone.

## Layout

The repository is laid out as follows. Each linked folder opens with a short README.

- [`Lachesis/`](Lachesis/): the Lean project.
  - [`Lachesis/Model/`](Lachesis/Model/) and [`Lachesis/Front/`](Lachesis/Front/): the model and the front end, the trusted part. `Lachesis/trusted.txt` lists its modules.
  - [`Lachesis/Tools/`](Lachesis/Tools/): the checker and the proved check of the runs it finds.
  - `Lachesis/Proofs/`: the kernel proofs, one folder per kernel with its headline theorem in `Theorem.lean`: `Proofs/FA4/`, `Proofs/FA4Clc/`, `Proofs/AdamW/`, `Proofs/SealKV/`, `Proofs/Router/`, the matrix multiplications, the sampler and the cast under `Proofs/Snapshot/`, the small kernels under `Proofs/Small/`, and the proof kit they share, `Proofs/Kit/`.
  - `Lachesis/Tests/`: decided litmus programs.
- [`litmus/`](litmus/): the litmus tests, one folder per topic.
- [`kernels/`](kernels/): the PTX the kernel proofs read: the nine production kernels; four of the small kernels, `k1-guarded-store`, `k2-loop-exit`, `k4-row-scan` and `t04-bar-tree-reduce`, each beside a broken copy that the proofs show computes the wrong output or stalls. `kernels/index.json` records each kernel's edits with their reasons and how each production kernel was compiled, `kernels/edits/` and `kernels/recipes/` hold the source patches and the files compiled; `NOTICE` gives their upstream sources. The other small kernels carry their PTX in their Lean files.
- `hardware/`: the hardware tests' sources and records. `hardware/INDEX.md` summarizes what they showed. One raw batch, `hardware/b300-2026-11-03/`, keeps only its READMEs and small outputs; its `TRIMMED.tsv` lists the compiler output and large logs left out. Some records list their files' hashes; `hardware/REWRITTEN.tsv` names each file whose copy here differs from the hash its record lists, and why: mostly private paths and names removed for the release.

## Trust and limits

A theorem here rests on Lean and the trusted part of Lachesis alone. You trust Lean's kernel, the model and the front end (the modules `Lachesis/trusted.txt` lists), and `native_decide`, which decides finite checks by running compiled code and so trusts Lean's compiler. You also read the definitions a theorem's statement uses, such as FlashAttention-4's `Contract` and `Values`: they are what it claims. Nothing else is trusted: the proofs use no `sorry`, and `#print axioms`, which each theorem file runs as it builds, lists only `propext`, `Classical.choice`, `Quot.sound` and the axioms `native_decide` adds. The model itself may differ from PTX, and `Lachesis/SURFACE.md` lists where, with each one's status:

- every place the model departs from the manual;
- every premise it adds;
- every construct it refuses;
- every known gap left open.

Each of these is also marked in the Lean. Likewise, the model cites the manual by line (`S:` citations); `reference/README.md` explains how to rebuild the text those lines number.

The main limits:

- **ptxas is assumed correct.** The proofs are about PTX, so compiled code that breaks an order PTX's text gives counts as a compiler bug.
- **Each theorem covers one grid:** its inputs are in place at launch, and no other grid writes its memory while it runs.
- **"Never hangs" assumes fair progress:** a thread waiting on memory eventually reads the latest write, and all CTAs of a launch run at once. The latter matters only where a CTA waits on another, since the GPU starts the rest as earlier ones finish.
- **Some orders come from our tests alone.** The manual does not grant them, but our GPUs never broke them; an order seen on one machine only is marked provisional.
- **Tensor-core arithmetic follows [MMA-Sim](https://arxiv.org/abs/2511.10909)**, a model fitted to hardware measurements; for `tcgen05`, to B300 measurements only. Integer `mma.sync` computes PTX's exact sum, clamped or wrapped, as the B300 did in every cell; `tcgen05`'s `.kind::i8`, which PTX gives only on `sm_100a` and `sm_110a`, not the B300, is read the same way unmeasured. FP8 `mma.sync` computes what ptxas 13.3 and 12.9 compile it to for the B300, two f16 MMAs and an add, which the hardware matched in every cell; another ptxas could compile it differently.
- **Some constructs are refused**, for example Hopper's `wgmma`; `Lachesis/SURFACE.md` lists them. A kernel that uses one cannot be checked until the model defines it.

## License

Apache-2.0 (`LICENSE`), the hardware records included. The exceptions are the production kernels in `kernels/` and some hardware-test sources, which come from other projects under their own licenses; `NOTICE` lists them.
