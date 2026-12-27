# Lachesis in detail

The short version is in [README.md](README.md).

Lachesis is a formal model of NVIDIA's PTX in Lean 4. To test that it matches real GPUs, we checked it against more than 2,000 litmus tests: small PTX programs whose expected outcomes come from runs on A100, H200 and B300 GPUs, or from the manual's text. Wherever the checker reaches a verdict, the model allows the outcomes our GPUs showed, except in a few compiler bugs, each recorded by its test, and where the compiler fuses an unmarked float multiply and add, as PTX lets it, which Lachesis reads unfused and flags with a warning. We then used it to prove twenty-two production kernels safe, all but one with edits: that they never race, fault or hang, and, for all but one, what they compute; for most of those that round, also how far that is from exact arithmetic.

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

Wherever the checker reaches a verdict, the model allows the outcome a GPU showed, with two exceptions, both the doing of ptxas, NVIDIA's PTX assembler. In a few tests ptxas miscompiled the program (below); the test then expects what PTX says and names the bug. In four others it fused an unmarked float multiply into an add or subtract, which the front end reads unfused for convenience and flags with a warning; no kernel theorem rests on that reading, as every proved kernel's text marks each such operation with its rounding, which the claim of each production kernel states. In the other direction, it judges bad, or refuses, all but a few of the programs that a GPU broke or that PTX calls racy or undefined; the ones it certifies clean are known gaps, listed in `Lachesis/SURFACE.md`, three of them faulty programs that it calls clean (below). When it refuses a construct, the model names it rather than guess its meaning: a program that uses one does not load, so it is never judged safe. About one test in fourteen stays undecided, though, mostly because they run past the checker's time limit.

### Tests that record a compiler bug

**By PTX's plain text**, thirteen tests record a program that ptxas miscompiles:

- eleven of arithmetic, in `litmus/numerics/`: `abs-bf16x2-of-saturated-f32-sign-kept-by-ptxas`, `bfe-s32-start-past-msb-fills-field-sign`, `bfi-b32-field-past-msb-inserts-low-bits`, `copysign-self-then-and-sign-cleared-by-ptxas`, `cvt-rni-s32-f64-just-above-half-folded-to-zero-by-ptxas`, `lop3-repeated-operand-then-and-folded-wrongly-by-ptxas`, `marked-packed-mul-sub-rounds-separately`, `rem-after-lop3-predicate-output-gives-not-divisor-by-ptxas`, `set-f32-guard-false-old-value-converted-by-ptxas`, `set-s32-bf16-guard-false-old-value-sign-extended-by-ptxas` and `shr-u64-count-from-f32-result-converted-by-ptxas`; the `cvt` and the packed product we saw only in the compiled code, not in a run;
- `litmus/queries/try-wait-loop-answer-selp-after-loop-false`: after a wait loop, the answer that ended it reads false;
- `litmus/collectives/bar-sync-loop-latch-into-retry-block-split-neighbour-slot-stale`: a barrier lets a warp go before all its lanes have come. The checker runs out of time on this one.

**By our reading of PTX alone**, three more name a compiler bug, the ones in `litmus/queries/` whose names end in `compiler-bug`: a single query of an mbarrier answers true because of a bulk copy that its own thread issues after it. PTX orders an asynchronous operation after its thread's earlier instructions (S:7227–7230), but says of the copy's signal that it establishes no order with them (S:7240–7244); the tests take the first to hold for the signal too. They are not among the miscompiled tests counted above, and no exception to what the model allows: in it a query outside a wait loop orders nothing, so it admits all three outcomes.

### Three faulty programs that the model calls clean

[`litmus/standing.md`](litmus/standing.md) names them first in its list.

- **An unmarked multiply and add that ptxas fuses** (D-UNF): touches no proof here, since every text spells its roundings.
- **Two lanes of a warp that meet at one aligned line on different passes of a loop** (D-PASS): no proved kernel does it. That is shown in Lean for CUTLASS's and DeepGEMM's matrix products, FlashAttention and the experts on eight GPUs, by lists of lines or by reading for the others; for `GatedDelta` and `SparseAttention`, whose loops hold many such lines, by a program that follows which branches can part a warp's lanes.
- **A write passed on through a restricted acquire fence** (D-RACQ): touches no proof here. PTX says that the effect of `fence.acquire.sync_restrict::shared::cluster` "only applies to operations performed on objects in .shared::cluster state space" (S:27052–27054). The model takes this of the operations that the fence acquires; it can also be read of the thread's operations after the fence, and then a thread that waits for a write and only tells another of it passes nothing on. Where a proof here rests on such a fence, what follows it is the waiting thread's own access to shared memory, which both readings order; the threads that pass on what they waited for acquire in full.

### Twenty-two production kernels

The kernels are in [`Lachesis/Kernels/`](Lachesis/Kernels/), a folder for each edited text, twenty-four in all, since two kernels are proved with two different sets of edits: the text proved (`kernel.ptx`), the patches that made it from the library's source, the proof, and `host.md`, which holds each condition of the theorem against the lines of the library that launches the kernel, and gives the reason for each change. We compiled each text from the library's source with those changes; a library's prebuilt package may hold another compiler version's text, which the proof does not cover, and `host.md` says so where we know it.

**What each claim says.** Each kernel's `claim` is a `KernelClaim` ([`Front/Prog.lean`](Lachesis/Front/Prog.lean)), and those for eight GPUs, for the top-k mask and for DeepSeek-V3's router a `LaunchesClaim`, the same of several launches:

- The text decodes, and spells the rounding of every float `add`, `sub` and `mul`, so that no compiler may fuse them.
- Some launch meets the kernel's `Contract`: the conditions on sizes, buffers and inputs that the host must meet, and nothing about what the kernel does.
- **Safe** (`Prog.Safe`): in every launch that meets it, no execution races or faults, and none hangs or runs forever. A fault is a step PTX leaves undefined, such as an out-of-bounds or misaligned access, or a resource such as Tensor Memory left held at exit.
- **Realizable:** some complete run exists, so what is said of every run is not empty.

Beside it stands what every complete run computes. Where a bound is stated, the inputs are finite and leave room: no sum of term magnitudes comes near single precision's largest number. An error bound is relative to the size of the terms added, not to their sum, as is usual for inner products (Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002, §3.1): where the terms nearly cancel, it is larger than the result. Unless it says otherwise, a kernel writes nothing in global memory but its outputs.

**FlashAttention**

- **The causal forward pass** (`Kernels/FA4Causal/`): bf16, as its host compiles it on a B300, for head dimensions 120 and 128, as many key heads as query heads, up to 65,535 heads and as many sequences, up to 2^31 − 256 queries and keys, and fewer than 2^31 tiles in all and to a group of heads. The host picks this text above 128 query rows with the log-sum-exp. Its blocks are persistent: each asks the hardware for tiles of blocks that have not started. `results`: each output and each log-sum-exp ends within a stated error of attention at the host's rounded scale, where the inputs are moderate and the row's largest sum of |Q| |K|, scaled, is at most 2^10 (`Exact.lean`). Every row of Q, K and V must have been written.

**Other attention**

- **FlashMLA's sparse attention** (`Kernels/SparseAttention/`; vLLM's copy, commit b18ed7442d): the prefill step of DeepSeek-V3.2 on a B300 with a bf16 cache. For each token a list of up to 2,048 entries names rows of the cache, 576 numbers each, and up to 64 heads attend over them; any number of tokens, and any lists. `results`: for each half of 32 heads whose queries and fetched cache rows are written and ordinary (finite, at most 2^16 in size, with a base-two scale from 2^-16 to 1), an output is within (9/2^10 + s/2^14) A + m/2^11 of exact attention over the list's valid entries. Here A is the exact average of the values' sizes, m the largest of them, at least 2^-100, and s, at most 1,024, bounds each row's sum of |Q| |K|, scaled. The log-sum-exp is within 1/2^11 + s/2^15. A row named twice counts twice; a list without a valid entry gives zeros. Nothing is said of whether the list names the best rows. Left out: FP8 caches, lists of another width, and the merge across GPUs. The edited kernel gave the shipped one's bytes in 66 comparisons on a B300, in 0.3 to 0.8% more time.
- **FlashInfer's gated linear attention** (`Kernels/GatedDelta/`; v0.7.6.post1): the prefill of the gated delta rule as vLLM runs it for Qwen3.6-35B-A3B on a B300 with FP32 states: any number of prompts of any lengths in one call, each from its own saved state or from zero. `results`: each prompt's outputs and final state come from one run of the recurrence, rounded as the kernel rounds it (`Spec.lean`). `rebatch`: what a prompt gets also satisfies the recurrence for that prompt in any other batch. It need not be the same bits, since PTX leaves some approximate instructions room, and its distance from the exact recurrence is not stated. Left out: steps that save a state on the way, which vLLM's prefix cache, on by default, asks of longer prompts, and other head counts and types. The edited kernel gave the shipped one's bytes in 40 comparisons on a B300; its median times were 5% less to 5% more on a shared GPU, and up to 9% more on an idle one before the last edit.

**Matrix multiplication**

- **CUTLASS's FP8 product as vLLM runs it** (`Kernels/Gemm/`): a linear layer on a B300, for more than 256 rows, and columns and inner dimension that 16 divides, up to a grid of 65,535 blocks along y. The host itself is right while M N, M K and N K stay below 2^31. `results`: each number is its sum, scaled, within a stated error of the exact one (`Computes.lean`).
- **The same with other edits** (`Kernels/GemmListener/`), which cost less at most sizes we measured: the same contract and results. Every load copies as CUTLASS's does; an idle thread waits for it and tells the blocks that need to know.
- **CUTLASS's FP8 product as SGLang runs it** (`Kernels/GemmSgl/`): more than 256 rows, columns a multiple of 8, inner dimension a multiple of 16, with a scale for each row and each column. It loads 128 numbers of the inner dimension at a time where SGLang loads 64; this corrects nothing, and is faster at the launch we measured. The results are the same.
- **FlashInfer's 4-bit product** (`Kernels/GemmFp4/`; v0.7.6.post1): two NVFP4 matrices, as vLLM calls it with CuTe DSL for a linear layer on a B300, for more than 512 rows, N a multiple of 8 and K of 32. FlashInfer compiles a text for each choice of tile and cluster; this one is for tiles of 256 by 256 on two blocks, and vLLM's tuner may pick another. `results`: each number is the kernel's own sum, scaled, within a stated error of the exact product of the 4-bit matrices, where the inputs are written before the launch begins (`Bound.lean`). In vLLM's ordinary call the launch may start while the kernel that quantizes A still runs: the product waits for that kernel before it reads (`waits_for_inputs`), but the two together are not proved.
- **DeepGEMM's grouped FP8 product** (`Kernels/MoeGemm/`, `Kernels/MoeGemmSecond/`): the two products of DeepSeek-V3's experts as vLLM compiles them for a B300 with `--moe-backend deep_gemm`, 32 experts a GPU, 4,096 × 7,168 and 7,168 × 2,048. `claim_within`: each number of the output's tiles is within |exact|/2^8 + 253/2^20 (the second: 73/2^20) of the terms' size + 1/2^133 of the exact one, where that size is at most 2^126. The host must have written the token buffers whole; ours zeroes them, one change to the host's code. Left out: launches whose room for an expert's tokens is no multiple of 128 where that expert's last tile runs over it.

**A whole expert layer**

- **DeepGEMM's Mega MoE on one GPU** (`Kernels/MegaMoe/`): as vLLM runs it for ZAYA1-8B on a B300 with `--moe-backend deep_gemm_mega_moe`, 16 experts, all 148 blocks running at once, for the numbers of rows that take tiles of 240 (16,384, a full step, among them) in the buffer of a full step. `results`: each output row is made by its expert's two products and the activation between them. `accurate`: each output lies in an interval that also holds the exact layer's value. The interval is computed from the row's numbers, by replaying its first product, so there is no one figure for all rows. On three random rows, 32 outputs of each, simulated on a CPU, the mean error was 2.5% of the outputs' mean size and the mean bound 0.6% above the mean error. Two premises are ours: no tensor lies in the 2 GiB from 2^42 on, and the two halves of a matrix that vLLM moves adjoin.
- **DeepGEMM's Mega MoE on eight GPUs** (`Kernels/MegaMoeEightGpus/`): eight B300s that work in one another's memory on DeepSeek-V4-Pro's layer of 384 experts and one that every GPU has, as vLLM serves it with one scheduler for all eight. The program is any number of calls one after another. Each is eight launches that write the GPUs' rows (`writer.ptx`, which stands in for the host's) and the eight kernels, for the numbers of rows a GPU that take tiles of 192 (938 to 1,429 and 1,924 to 2,048), the same on every GPU, with matrices of its own for each call. `results` gives each output's distance from the exact layer a stated bound for the worst case: on random numbers its median was 3 to 6 times the output. `accurate` gives a far narrower one, an interval as above: on three random rows, 32 outputs of each, the mean error was 2.5% of the outputs' mean size and the mean bound 0.7% above the mean error. One premise is ours: no buffer begins in the last 2^33 bytes below 2^40. We did not run eight GPUs.

**Sparse attention**

- **vLLM's top-k** (`Kernels/TopK/`): `cooperative_topk_cs8`, a cluster of eight blocks for each row, which picks the 2,048 best scores for DeepSeek-V3.2: 5 to 33 rows of up to 2^19 scores, into a packed output. `results`: each output row holds distinct indices, 2,048 or as many as there are scores, then −1, and no score left out is greater than one taken, a NaN above every number. Which of equal scores are taken, and in what order the indices stand, are left open. It also writes its workspace.
- **DeepGEMM's scores** (`Kernels/SparseScores/`): the kernel that makes those scores in vLLM's prefill step on a B300, for up to 2^31 − 384 keys. `claim` alone: safe, with a complete run. What scores it leaves is not proved yet.

**Routing**

- **FlashInfer's router for Llama 4** (`Kernels/Llama4Routing/`; v0.7.6.post1): the last of three launches, for more than 256 tokens and up to 128 experts, from the experts and counts that the two before it left. `claim_outputs`: every complete run gives each token whose expert is on this GPU a place among that expert's tiles, and leaves the maps that say so. Which of an expert's tokens has which place is left open. We moved an earlier proof of this kernel from nvcc 13.3's text to 13.0's, which is the one here, and then to 13.4's; those are the 38 and the 8 minutes of the README, with the contract and the results unchanged.
- **The same kernel as FlashInfer changed it by December 23** (`Kernels/Llama4RoutingNext/`): the same of the tokens within a count that each thread reads on the GPU, whatever it is; nothing is written for the rows from the count on.
- **FlashInfer's router for DeepSeek-V3** (`Kernels/DeepSeekRouter/`; v0.7.6.post1): two launches on one GPU, the second of which may start before the first has ended, as vLLM calls them with bf16 scores and SGLang with FP32 ones, for 1 to 256 tokens and all 256 experts on the GPU. `results`: for finite scores and biases, the biases at most 2^64 in size, the choice is exactly DeepSeek's rule on the scores as the kernel rounds them, the four best of eight groups and the eight best experts in those. Where the biases are at most 16 in size it is also near the rule on the exact scores: with D the most that rounding the bias to bf16 moves it, at most 1/32, and d = D + 1/4000, a group left out is better by at most 4d, and an expert left out of a chosen group by at most 2d (`Margin` in `Spec.lean`). The maps between tokens and places are each other's inverses, and unused places are marked −1. How the weights are computed is stated, not how far they are from exact. Both edits are for our model, and add 0.3 to 1.2% to the second launch as another compiler version builds it.

**Between eight GPUs**

Each of these claims is of eight B300s that work in one another's memory, over any number of calls one after another, and assumes that all blocks of a launch run at once, which no host line ensures. We ran none of these kernels on eight GPUs.

- **FlashInfer's exchange of tokens** (`Kernels/MoeDispatch/`; v0.7.6.post1, one-sided over NVLink): as vLLM calls it for a mixture-of-experts model of DeepSeek-V3's shape, 256 experts and eight a token, where the busiest GPU has more than 256 tokens and none more than 16,384. A call is six launches on each GPU: five of FlashInfer's and, in place of the experts, one of ours (`expert.ptx`) that reads what came and gives back any numbers. `results`: each token's row arrives once, bit for bit, at each GPU that owns one of its experts, where both maps say; unused places are marked −1; each output row is the sum, as the last kernel rounds it, of one answer from each such GPU; and the workspace is ready for the next call. Nothing is said of the experts' numbers, or of the sum's distance from the exact one. Left out: steps of at most 256 tokens on every GPU, which use another protocol, and the change between the two. The edits also take out the kernels' watchdog, so that a wait has no timeout. Their cost is not measured.
- **FlashInfer's all-reduce with RMSNorm** (`Kernels/AllReduce/`; 0.7.8): two launches on each GPU, as SGLang runs them for DeepSeek-V3's sum after the experts, 75 to 2,048 rows of 7,168 numbers a call, from a moment when no GPU uses that workspace. `results`: every GPU gets the same sum, added in one order; the residual is added and the row divided by its root mean square and multiplied by the norm's weight; each output byte is written once; the workspace is ready for the next call. For finite inputs whose sizes add up to at most 2^50, and a weight no larger than that (`Inputs.Moderate`), both outputs are within a stated bound of the exact ones (`Spec.lean`). Left out: smaller calls, which run other kernels, and the sum after attention. Above 1,688 rows a GPU cannot hold all the blocks that may wait for one another, so there the proof that it never hangs assumes more than a B300 has room for. The edits took up to 3.7% more time with two ranks on two B300s, and 1.4 to 4.3% with eight ranks on two.
- **SGLang's all-reduce** (`Kernels/AllReduceSgl/`): three launches on each GPU, a copy in, a sum that reads all eight workspaces at once, a copy out. It is for bf16 tensors of any multiple of 32 bytes that fits the workspace; SGLang uses it above 8 MiB and up to 16, which for Llama 3.3 70B are decode steps of 513 to 1,024 running requests. `results`: every GPU gets the same bits, each number a sum of the eight inputs in some order and with some rounding at each step, as PTX lets `multimem.ld_reduce` add; how far that is from the exact sum is not stated. Tensors must begin at multiples of 32 bytes, where the host checks 16. Left out: steps that replay a CUDA graph, default prefills among them. The edits added 9.6 µs (17%) to a call of 513 rows on two B300s.
- **The same with other edits** (`Kernels/AllReduceSglOneFence/`): one thread of each GPU issues one fence for all blocks, and each launch starts after the one before has ended. The results are the same; a launch that starts early is outside the contract. A version edited by hand added 2.3 µs (4%) to that call; the build from source, which is the one proved, has no quiet measurement.

**Sampling, casting, optimizing**

- **FlashInfer's top-k mask** (`Kernels/TopkMask/`; v0.7.6.post1): as vLLM calls it on a B300 before it draws the next tokens, in a step where some request asks for top-k and some for top-p and none is greedy, has a seed of its own or wants processed logprobs; up to 1,024 rows of 115,180 to 172,764 logits, a multiple of 4, which three blocks share: Llama 3's, DeepSeek-V3's and Qwen3's vocabularies are among them. The claim is of any number of calls on one stream, with a buffer that the host zeroes once. `results`: each logit that fewer than k of its row exceed is kept, bit for bit, all ties among them, and every other becomes minus infinity; subnormals compare as zero, and what a NaN does is stated too (`Spec.lean`). Its waits end only if a group's three blocks are on the GPU together, which the host does not ensure.
- **FlashInfer's top-k top-p sampler** (`Kernels/Sampler/`): as SGLang calls it on a B300 where some request asks for top-k or top-p and none for min-p or a seed, for a vocabulary that 4 divides. `results`: each output's token is drawn from its own row, one that exact top-k and top-p would keep but for a margin of (V + 65,536)/2^32 for a vocabulary of V. If the generator's numbers were truly random, its chances would be within a stated bound of exact sampling's: for a row that sums to 1 within 10^-5, 0.2 percentage points where at most 1,000 tokens are kept that hold 0.7 of the row, 10.1 where nothing is cut from 151,936 (`Law.lean`). That the generator's numbers behave so is not proved, and nothing is said of two outputs together.
- **TransformerEngine's FP8 cast** (`Kernels/Cast/`): bf16 to FP8 E4M3 on a B300 with one scale for the tensor (delayed scaling, Megatron-LM's default, or current scaling; TransformerEngine's own default there, MXFP8, is another kernel). The source is as shipped; a compiler flag writes the rounding on 128 products and changes no byte of the machine code. `results`: each number is the cast of its own input, within 6% of it or 0.001/S at a usable scale S, clipped to ±448/S, and the running maximum is exact, from an old one of 0 or more; or nothing is written, where the host's flag skips the cast.
- **TransformerEngine's FusedAdam** (`Kernels/Adam/`): FP32 gradients, parameters and moments, in its AdamW and L2 modes, one launch of up to 320 chunks. The one edit writes the rounding on 52 operations; the shipped machine code fuses eight more operations than this text's, so the bounds are of this text. `results`: each parameter and its two moments end within a computed bound of Adam's exact update, where the numbers are finite and no step of the computation leaves a stated range. At a first step with rate 10^-3 and gradient 10^-4 the parameter moves by about 10^-3 and the bound is 3.2 · 10^-9 (`step_one_bounds`).

**What we edited, and where the claims lean on our reading of PTX.** The libraries ship their kernels without our edits. In the table, *PTX* counts the edits that PTX's rules ask for, and *model* those that only our stricter model or its parser asks for; *rounding* means that each float operation's rounding is spelled out, so that the compiler may not fuse two into one; *overflow* fixes a 32-bit index, and *stage size* and *unrolling* are for speed. `host.md`, beside each kernel, gives the reason for each. Where the model grants what PTX's text does not say, or picks one reading, it has a name in [`Lachesis/SURFACE.md`](Lachesis/SURFACE.md): the last column has those that each proof uses, beside fair progress (D-FAIR), on which every claim that a kernel ends rests. The rules about all programs, such as D-UB and D-NTA, are not repeated in the rows.

| Kernel | Edits | Departures from PTX's text it rests on |
|---|---|---|
| `FA4Causal` | PTX 5, model 2, rounding | D15, D-APART, D-BW, D-CLCF, D-CR, D-EXIT, D-FP, D-INIT, D-SAME, D-SMR, D-ULP |
| `Gemm` | PTX 3, model 5, rounding | D15, D-APART, D-C1, D-CLCF, D-CR, D-EXIT, D-FP, D-INIT, D-PLACE, D-SAME |
| `GemmListener` | PTX 3, model 5, rounding | D15, D-APART, D-C1, D-CLCF, D-CR, D-EXIT, D-FP, D-INIT, D-PLACE, D-SAME |
| `GemmSgl` | PTX 4, model 5, rounding, stage size | D15, D-APART, D-C1, D-CLCF, D-CR, D-EXIT, D-FP, D-INIT, D-PLACE, D-SAME |
| `GemmFp4` | PTX 4, model 3, rounding | D15, D-APART, D-C1, D-CR, D-EXIT, D-FP, D-INIT, D-PLACE, D-SAME |
| `MoeGemm`, `MoeGemmSecond` | PTX 6 | D15, D-APART, D-BW, D-C1, D-CR, D-EXIT, D-FP, D-INIT, D-PLACE |
| `SparseScores` | PTX 4, model 2 | D15, D-APART, D-BW, D-C1, D-CR, D-EXIT, D-FP, D-INIT |
| `MegaMoe` | PTX 11, model 6 | D15, D-APART, D-BW, D-C1, D-CR, D-FP, D-INIT, D-PLACE, D-SAME, D-SMR, D-ULP |
| `MegaMoeEightGpus` | PTX 14, model 5 | D15, D-APART, D-BW, D-C1, D-CR, D-FP, D-INIT, D-P64, D-PLACE, D-SAME, D-SMR, D-ULP, D-VA |
| `TopK` | PTX 2, model 7 | D-INIT, D-SAME |
| `Llama4Routing`, `Llama4RoutingNext` | model 1 | none |
| `TopkMask` | PTX 1 | none |
| `Sampler` | overflow 1, model 1, rounding | D-SAME |
| `Cast` | none | D-INIT |
| `Adam` | rounding | D-ULP |
| `SparseAttention` | PTX 8, model 4, rounding | D15, D-CLCF, D-CR, D-EXIT, D-FP, D-INIT, D-NC, D-ULP |
| `GatedDelta` | PTX 10, model 3, rounding | D15, D-BW, D-CR, D-FP, D-INIT, D-SAME, D-SMR, D-ULP |
| `DeepSeekRouter` | model 1, rounding | D-ULP |
| `MoeDispatch` | PTX 4, model 4, rounding | D-BW, D-VA |
| `AllReduce` | PTX 5, model 2, rounding | D57, D-ULP, D-VA |
| `AllReduceSgl` | PTX 3 | D-VA |
| `AllReduceSglOneFence` | PTX 3, unrolling | D-VA |

One to know is D-SAME: lanes may store one number to one place at once, which by PTX's letter is a race. Two readings have no name. `GatedDelta` changes a copy's tensor map after `cp.async.bulk.wait_group.read`, as CUTLASS does; by PTX's letter the map may not change until the whole copy has completed (S:20645–20647). `AllReduceSgl` counts a launch that starts while two others are unfinished as a dependent of both, where PTX speaks only of "a dependent grid" (S:28640–28643). A claim is also of its launch alone, its inputs in place when it starts, but for the claims of several launches.

### A bound for a four-bit cache

[`Lachesis/Proofs/FourBitCache/`](Lachesis/Proofs/FourBitCache/claim.md) proves something about numbers, not about a kernel. The keys and values of an attention cache are rounded to four bits, each with a random offset (dithering), and `independent` bounds the expected distance of attention's output from the unrounded one, for every cache of finite bf16 numbers and every query fixed before the offsets are drawn. It has to store those offsets, some 12 bits a number in all; `sharedMasks` does the same for offsets made from a few shared random masks, which cost almost nothing to store, and `simple` gives a looser bound with fewer terms. The arithmetic after the stored scale is exact, and the offsets are truly random. Nothing is said of a kernel that does this, of a generator of random numbers, or of a model's accuracy; and where attention is sharp the bounds can be too large to be of use. On Qwen3-8B plain rounding gave smaller errors than dithering in 1,168 of 1,536 pairs of a head and a prompt; what dithering adds is the guarantee.

### Safe programs run

A claim about every complete run would hold vacuously if no run completed. `Exist.realizable_of_safe` (`Lachesis/Proofs/Exist/Theorem.lean`) rules this out: every safe program meeting `Fit` has complete runs of all its threads with an admitted execution. Its serial form, `serial_of_safe`, orders the events so that each read takes the last write to each of its locations. `Fit` (`Lachesis/Proofs/Exist/Fit.lean`) covers what a single step cannot check, such as the lanes of one warp agreeing on a CTA barrier's count. Every kernel proved safe here meets it.

## Build and run

Every proof and litmus verdict above can be rebuilt on one machine, running Linux. You need [elan](https://github.com/leanprover/elan), which installs the Lean version that `Lachesis/lean-toolchain` names. From the repository's root:

```
cd Lachesis
lake exe cache get                    # Mathlib's prebuilt files
lake build Lachesis Kernels evtchk    # model and front end, every kernel's proof, the checker
lake build Sources                    # the small programs decided in Lean, the bound for a four-bit cache, and the rest of the proof library
```

On 16 cores of a busy machine the first of the two builds took 67 minutes and the second 8, within 80 GB of memory. If `lake exe cache get` fails with "error adding trust anchors from file", as on Red Hat's systems, its downloader does not find the system's certificates: `export CURL_CA_BUNDLE=/etc/pki/tls/certs/ca-bundle.crt` first. If Lean stops with "failed to create thread", set `LEAN_NUM_THREADS=4` and build again: the modules already built are kept. To build one kernel's proof, name its module: `lake build Kernels.Llama4Routing.Claim` (for `TopK`, `Kernels.TopK.Proof`). [GUIDE.md](GUIDE.md) shows how to prove another, and [docs/moving-from-december.md](docs/moving-from-december.md) how to move a proof built on the version of December 22 to this one.

Once built, `evtchk` checks a test:

```
.lake/build/bin/evtchk ../litmus/memory/mp-release-gpu-flag-fence-acq-rel-cta-stale-plain.litmus
```

`evtchk` prints one line per file:

```
PASS	../litmus/memory/mp-release-gpu-flag-fence-acq-rel-cta-stale-plain.litmus	allowed	bad [race], outcome admitted, search stopped at the witness	execs 2	programs 1	13 ms	checked	outcome checked 10 ms, race checked 10 ms	race thread 0 instruction 0 (st) / thread 1 instruction 3 (ld)	model 2aef70a1
```

It gives whether the verdict meets the expectation (`PASS`), the file, its expectation, the model's verdict (here the program races and the outcome is admitted), the search's size and time, whether the runs found passed the proved check (`checked`), the racing pair of instructions, and a hash of the model it was built from.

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
  - `Lachesis/Kernels/`: the kernels, each text beside its proof, and `Example/`, the guide's.
  - `Lachesis/Proofs/`: the library they share, `Kit/`, and `Exist/`, by which a safe program has a complete run; and `FourBitCache/`, the theorem below the kernels' table.
  - `Lachesis/Tests/`: decided litmus programs.
- [`litmus/`](litmus/): the litmus tests, one folder per topic; [`litmus/standing.md`](litmus/standing.md) lists each whose expectation the checker contradicts, by cause.
- [`tools/leanloop.py`](tools/leanloop.py): checks a Lean file again and again while it is being written.
- `hardware/`: the hardware tests' sources and records. `hardware/INDEX.md` summarizes what they showed. One raw batch, `hardware/b300-2026-11-03/`, keeps only its READMEs and small outputs; its `TRIMMED.tsv` lists the compiler output and large logs left out. Some records list their files' hashes; `hardware/REWRITTEN.tsv` names each file whose copy here differs from the hash its record lists, and why: mostly private paths and names removed for the release. The records name kernels that we studied and do not ship.

## Trust and limits

A theorem here rests on Lean and the trusted part of Lachesis alone. You trust Lean's kernel, the model and the front end (the modules `Lachesis/trusted.txt` lists), and nothing more for the kernels' proofs. Some programs of `Tests/` are decided by `native_decide`, which runs compiled code and so trusts Lean's compiler too. You also read the definitions a theorem's statement uses, such as a kernel's `Contract`: they are what it claims. Nothing else is trusted: the proofs use no `sorry`, and `#print axioms`, which each theorem file runs as it builds, lists only `propext`, `Classical.choice` and `Quot.sound` for a kernel. The model itself may differ from PTX, and `Lachesis/SURFACE.md` lists where, with each one's status:

- every place the model departs from the manual;
- every premise it adds;
- every construct it refuses;
- every known gap left open.

Each of these is also marked in the Lean. Likewise, the model cites the manual by line (`S:` citations); `reference/README.md` explains how to rebuild the text those lines number.

The main limits:

- **ptxas is assumed correct.** The proofs are about PTX, so compiled code that breaks an order PTX's text gives counts as a compiler bug.
- **Each theorem covers one grid**, but those of eight GPUs, of the top-k mask and of DeepSeek-V3's router: its inputs are in place at launch, and no other grid writes its memory while it runs.
- **"Never hangs" assumes fair progress:** a thread waiting on memory eventually reads the latest write, and all CTAs of a launch run at once. The latter matters only where a CTA waits on another, since the GPU starts the rest as earlier ones finish.
- **Some orders come from our tests alone.** The manual does not grant them, but our GPUs never broke them; an order seen on one machine only is marked provisional.
- **Tensor-core arithmetic follows [MMA-Sim](https://arxiv.org/abs/2511.10909)**, a model fitted to hardware measurements; for `tcgen05`, to B300 measurements only. Integer `mma.sync` computes PTX's exact sum, clamped or wrapped, as the B300 did in every cell; `tcgen05`'s `.kind::i8`, which PTX gives only on `sm_100a` and `sm_110a`, not the B300, is read the same way unmeasured. FP8 `mma.sync` computes what ptxas 13.3 and 12.9 compile it to for the B300, two f16 MMAs and an add, which the hardware matched in every cell; another ptxas could compile it differently.
- **Some constructs are refused**, for example Hopper's `wgmma`; `Lachesis/SURFACE.md` lists them. A kernel that uses one cannot be checked until the model defines it.

## License

Apache-2.0 (`LICENSE`), the hardware records included. The exceptions are the production kernels in `Lachesis/Kernels/` and some hardware-test sources, which come from other projects under their own licenses; `NOTICE` lists them.
