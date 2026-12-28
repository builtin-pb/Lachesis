# A shifted boundary in DeepSeek-V4.1-Flash

[Claim.lean](Claim.lean) proves two statements about every admitted stream of the [edited entry](kernel.ptx): it is safe and has a complete run, and ([Results.lean](Results.lean)) it writes only where it may, leaves the stated bytes in all five outputs and returns each active counter to zero. Both use the model's TF32 product of 64 rows whose A lies in Tensor Memory, Layout F (D229, T1620). Read [the roles](flow.md), [the order argument](order.md), [one row](arithmetic.md) and [the finite scaling bound](scaling.md) alongside them.

## What a caller gets

A caller launches the edited text any number of times on one device and stream of a B300, each time with 1 to 2²⁰ local tokens of width 5,120 on all 148 SMs, as [the contract](Contract.lean) says. The host has zeroed the counters once. Each call finds its inputs already written and has buffers of its own, so the claim leaves out a call that reads what an earlier one left. An earlier call may still be in flight when the next one starts. Then, in every execution that the model of PTX allows:

* **The stream ends well.** No access races, no line faults and no launch hangs. A complete execution exists, so this is not said of nothing.
* **It writes only its own places**: the five outputs and the scratch buffer of each call, and four bytes per active counter line. This holds of an unfinished execution too.
* **Every token's outputs come from one calculation** (`Computes` in [Row.lean](Row.lean)) on that token's inputs as they were at the call: the four new residuals, y, and the new pre, post and combination weights. Rounding is the text's own. The text fixes the order of every sum. Open are the last bits of `rsqrt`, `rcp` and `ex2`, the payload of a NaN, and any product step that a NaN or an infinity enters, whose result may be any word, even a finite one (D37).
* **The four weights into one stream sum to at most 1.0000005** if one of the token's sixteen is not a NaN, at an ordinary epsilon (below). Within the ranges of [scaling.md](scaling.md) each weight is within 0.000502 of what the same number of passes over the reals makes of the kernel's own rounded logits.
* **The counters are zero again**, as the next call needs them.

It says nothing of the text as shipped, of a stream that also runs another text on these counters, of raw Fn weights before their TFLOAT32 map converts them, of how far the outputs are from the exact layer, or of speed.

## Which user call

Take vllm-project/vllm at 082951b789, vllm-project/DeepGEMM (vLLM's fork of deepseek-ai's) at 462baad06a, CUTLASS at 4faf1a1568 and DeepJIT at 6e4bba88ee9e73a0986714f7f6bb45590ebeb04d. All line numbers are before edits. The B300 single-node TP2 recipe in `recipes/models/deepseek-ai/DeepSeek-V4.1-Flash.yaml` lines 260–271, 376–387 and 2259 gives a prefill budget of 8,192 tokens and width 5,120. Take a full local prefill after the FFN, plain dense tensors, no auxiliary capture. This is a batch size, distinct from the graph capture limit of 8,190.

In `vllm/models/deepseek_v41/nvidia/`, follow `model.py` lines 439–444, 530–574, 622–629 and 757–776 through `ops/mhc.py` lines 755–773 and 823–849. The small boundary in `ops/mhc_boundary.py` lines 40–46 and 1172–1174 declines over 14 × 24 local tokens. With DeepGEMM available on the SM100 family, four streams and width divisible by 1,024, `ops/mega_mhc.py` lines 15–45 and 65–100 takes this path. It supplies BF16 y, no FP8 or scale-factor buffers, RMS scale 1 and the layer's own scalar arguments. It passes the old pre with a trailing singleton dimension. An upstream reduction, when necessary, has already provided x. Excluded paths include overlapped alternatives, the small custom boundary and FP8.

## Which binary

In DeepGEMM let A denote `csrc/apis/mega_mhc_inference.hpp`, I denote `csrc/jit_kernels/impls/sm100_mega_mhc_inference.hpp` and L denote `deep_gemm/include/deep_gemm/layout/mega_mhc.cuh`. A:197–205 uses the runtime SM count (`csrc/runtime/runtime.hpp` lines 84–95), normally all 148 on this B300. Reducing it changes both the grid and the template. I:48–79 uses T local tokens, M = ⌈T/64⌉ row tiles, 80 hidden blocks and 20 hidden packs.

* With S SMs, take waves = max(1, ⌊80M/(4S)⌋), budget = clamp(⌈waves × S/M⌉, 16, 64) and splits = ⌈80/⌈80/budget⌉⌉. Deterministic mode fixes 16 instead (`csrc/jit_kernels/heuristics/runtime.hpp` lines 15–25).
* The table of overrides applies only to FP8. Here take partitions = max(⌈4 splits/32⌉, ⌈20/max(1, ⌊20⌈T/2⌉/(4S)⌋)⌉). The comment about at most two packs is misleading on this branch. The three partitions take six, seven and seven packs.
* T = 8192 gives M = 128, waves = 17, budget = 20, splits = 20, partitions = 3. I:191–227 emits [tu.cu](tu.cu) and launches 148 cooperative blocks of 768 threads, singleton clusters. There are 2,560 tile/split tasks. A:110–119 returns without launching at zero.

With these defaults 20 splits and 3 partitions serve 415–448, 897–960, 1409–1472, …, 8001–8448 and 8513–2²⁰, so full 8192-token steps keep this one text across layers because all boundaries in a step have the same local size. Of the 7856 sizes in 337–8192, 3954 select 16 splits and 2 partitions, 3682 select 20 and 3, and 337–414 and 449–590 use other settings. The contract admits every T from 1 through 2²⁰ for the 20-split text alone. **A single earlier call using another text on these counters, such as a 4096-token batch, puts the whole stream outside the claim, including its 8192-token calls.**

DeepJIT invokes NVCC on the user's machine. Its CUDA backend `backend.hpp` lines 64–74 and 182–218 requires at least 12.9, looks for CUDA_HOME, CUDA_PATH, nvcc on PATH, then /usr/local/cuda, and allows JIT_NVCC_COMPILER under the DG or DJ prefix. See also vLLM `vllm/utils/deep_gemm.py` lines 130–190 and `docker/versions.json` lines 4–5 with `docker/Dockerfile` lines 782–807. The image specifies CUDA 13.2.1. This capture used /usr/local/cuda-13.2/bin/nvcc V13.2.78. That compiler emitted PTX 9.2. On this build machine the unqualified /usr/local/cuda instead points to 13.3.73. A second capture with that compiler and the same flags emitted PTX 9.3, 6471 lines versus 6493. Only the 13.2 capture and its edited build are in this folder.

Reproduce [shipped.ptx](shipped.ptx) with tu.cu as kernel.cu, DeepGEMM and CUTLASS include trees as D and C. The two roots supply the installed package's one include directory. DeepJIT `device.hpp` lines 68–79, `options.hpp` lines 41–133 and DeepGEMM `csrc/runtime/jit.hpp` lines 14–40 give these flags. There is no fast math. DeepJIT `backend.hpp` lines 90–114 and 139–145 uses the same command with --cubin for execution and --ptx for the optional dump. Internal names of unused objects can depend on the source path.

```sh
nvcc kernel.cu --ptx --output-file shipped.ptx --gpu-architecture=sm_103f -O3 --compiler-options=-O3 --ptxas-options=--register-usage-level=10 -std=c++20 --compiler-options=-fPIC --compiler-options=-fconcepts --expt-relaxed-constexpr --expt-extended-lambda --diag-suppress=39,161,174,177,186,940 --compiler-options=-Wno-deprecated-declarations,-Wno-abi -I"$D" -I"$C"
```

## Contract against the host

The field names refer to [Contract.lean](Contract.lean). Use the actual host tensor regions, in parameter order within the listed input and output groups. The order is a numbering of allocations in the model. Addresses may vary. `Launches.Admits` already requires a nonempty sequence, valid shapes of launches and parameters, separated address ranges, maps represented at those addresses, shared initial bytes for shared memories and legal earlier launches.

| Field | Source of the guarantee |
| --- | --- |
| device, stream | B300 above, A:137–165 and 197–201, I:81–95. One device, one current stream. Take every earlier call as finished or in flight. The latter includes its own possibly outstanding ancestors. vLLM `vllm/utils/deep_gemm.py` lines 294–326, 1111–1117 and `vllm/platforms/cuda.py` lines 805–806 enable programmatic dependent launch via `csrc/apis/config.hpp` lines 31–35 and DeepJIT CUDA `kernel.hpp` lines 139–172. The text is decoded with `dependent := true`. |
| ordinary, work, Contract | I:81–95 and 208–227, A:202–216. Plain allocations. A byte tensor of size 2 × 16384 × 128 is zeroed once per device and stream, warmed outside capture. Argument 11 points there, 10 to fresh scratch. Only memory 0 persists. The fifteen others name each call's input snapshots and output and work regions, even on address reuse, as in TopkMask. Nothing writes these from outside during a call. |
| grid, block | I:133–136 and 207–214, L:15–40 and 142 onward. The dynamic allocation is sizeof(SharedStorage) = 227328 including final padding to 1024. The compiler checked the size, ticket offset 226588 and both argument sizes. |
| tokens, layout | A:103–165 and 202–216, L:37–52 and 91–141. Dense tensors. BF16 x and y each T × 5120, old and new residuals T × 4 × 5120, RMS weights 5120. FP32 Fn 24 × 20480, scales 3, biases 24. Old and new pre and post T × 4, both combination arrays T × 4 × 4. Scratch contains 20M × 64 × 26 FP32 words. |
| aligned, written | I:116–162, A:137–165 and `ops/mega_mhc.py` lines 65–94. Ordinary allocated tensors, the contiguous pre view and typed arguments supplied by the layer. Map bases and vector RMS loads require 16-byte alignment, scratch pairs eight, scalar words four. Inputs are initialized. These properties concern the caller, beyond the dense checks alone. No prefill of output or scratch is required. |
| tensors | I:116–162, `csrc/jit_kernels/impls/runtime_utils.hpp` lines 88–91, 103–204. Parameters 0–7 in order are residual, x, Fn, post, combination, pre, new residual, y. Axes list fastest first. The hidden boxes span 128 bytes, combination 64, pre and post 16 without swizzle. Fn loads a 64-wide block as two 32-wide boxes. The model takes **Fn after conversion by its TFLOAT32 map**. The map is this immutable tensor's only reader. The [B300 comparison](../../../hardware/b300-2026-12-27/tf32-64-rows/) measured nearest-even conversion on the sampled products. See below for the scope of the claim. |
| mix | I:163–174, L:55–68, A:119. Parameter 8 is 64 bytes. Five pointers at 0, 8, 16, 24 and 32 precede the four FP32 fields at 40 through 52 and a positive host int at 56. |
| norm | I:175–189, L:76–92 and `ops/mega_mhc.py` lines 72–95. Parameter 9 is 88 bytes. Count at 0, weight pointer at 8, FP32 epsilon and scale at 16 and 20. X1 and y at 24 and 32 point to **the same buffer**. All six FP8 fields at 40 through 87 are zero. |

[Real.lean](Real.lean) gives two full zero-input calls with one counter allocation. [launch.json](launch.json) gives the single-grid walker the same arguments and selects block zero. For concrete scalar bits use the test settings in vLLM `tests/kernels/mhc/test_mhc_kernels.py` lines 728–752, epsilon 10⁻⁶, post multiplier 2 and 20 passes. These are examples. The contract leaves the FP32 scalars arbitrary and includes every positive signed int pass count. The [scaling estimates](scaling.md) alone have range conditions. A later layer's input snapshots may be chosen according to previous results. The claim starts with those inputs written and distinct memories for scratch. Even though the device waits, this exercise of cross-launch order covers only the counters. It leaves out the producer of x, reuse of the preceding scratch allocation and passage of the results through intervening layers.

For `Gain`, **ordinary epsilon** means a finite FP32 Sinkhorn epsilon of at least 1,677,724 × 2⁻¹⁴⁹ (about 2.351 × 10⁻³⁹). The vLLM test value 10⁻⁶ clears this threshold. If any one of a token’s sixteen new combination weights is non-NaN, all sixteen are finite and nonnegative and the four entering each output stream sum to at most 1.0000005. The separate accuracy estimate uses the internal logits. Their spread bound of 65 cannot be checked from these outputs and is unverified for the checkpoint.

## Starting from the raw weights

The B300 ran the actual TFLOAT32 tensor map. On 33 sampled rows, including deliberately halfway Fn weights, nearest-even conversion reproduced **14,784 of 14,784** split products bit for bit. Truncation missed 14,168 and nearest with ties away missed 14,082. This measures the conversion the dot sees (S:4399–4400). The dot ignores the bottom 13 bits of each input word (`Model/Numerics.lean`, lines 61–62). The experiment leaves those bits, exceptional values, underflow and overflow open.

A **numerical corollary** for ordinary finite weights would be cheap. Given the measured conversion rule, populate the modeled Fn snapshot once with `Float.tf32.round .rn false false (Float.f32.ex false raw)` for each weight, taking a representative with zero low bits. Apply the same row statement. The map is the only reader, and all repeated reads use the same immutable image. No change to the split, wait or reduction argument is needed. This would explicitly assume the conversion at the boundary.

A **claim about raw bytes in device memory** needs more. `Model/Tmap.lean` represents addresses and swizzling but has no rounding field. The bulk load in `Model/Step.lean` issues a byte copy. Giving it raw weights today would effectively truncate at the MMA. An end-to-end statement needs typed conversion on the load, its allowed results for exceptional inputs, and the corresponding copy and value lemmas. This claim still starts at the delivered image.

## Changes from the emitted program

Apply [edits.patch](edits.patch) with `patch -p1` at the DeepGEMM root. Compile the same kernel.cu with the same options plus `--fmad=false`, saving the dump as edited.ptx, then use the following filter. The only semantic declarations it drops are twelve one-byte header objects, none referenced by the entry. Module globals have a shared lifetime (S:1746–1747) which `Launches.Admits` excludes. The remaining deletions are comments and whitespace.

```sh
sed -E '/^\.global /d; /\/\//d; /^[[:space:]]*$/d; s/[[:space:]]+$//' edited.ptx > kernel.ptx
```

Below, K is `impls/sm100_mega_mhc_inference.cuh`, E is `epilogue/sm100_mega_mhc_forward.cuh` and B is `scheduler/mega_mhc_inference.cuh`, under the same include root as L.

| Site | Reason |
| --- | --- |
| E:66,82 and flag | D-UNF, S:11662–11667. Make 101 unmarked operations explicit. Preserve both scalar fused sites (shipped lines 6021 and 6054) with explicit RN FMA. Packed operations already specify their rounding. |
| E:122,330 | D82. Initialize the nonleader ticket before shuffle, and copy the scalar into both halves of the scale pair explicitly. The original packed construction reads undefined unused halves at shipped lines 6275–6280. |
| K:185–212 | D-CR, S:45127–45139. Pass the phase to the loader. After the MMA releases a Fn slot, also acquire the preceding TMA completion. PTX does not say whether a commit speaks also for the copy that its products read (S:7240–7244, 45127–45135); our model says not (D-CR). |
| K:492,580 | S:41652–41675. Specify the 32-lane base of the issuing warp within its group for both the A stores and D loads. See also Kernels/SparseScores. |
| K:534–537 | D-SAME, S:7116–7119. One lane per reduced statistic. Concurrent replicas may choose different NaN payloads even with matching operands. |
| K:547 | S:46453–46457, D-SMR. The two Post groups each synchronize before returning registers and again before allocating for Norm. Use literal barrier numbers 1 and 2 inside the two compiled worker branches (lines 3205–3207 and 4230–4232) to avoid reserving all sixteen. |
| K:608 | D-BW, D-ORD. Join all lanes after their Tensor Memory load waits and fences before the elected lane gives D back. Election alone gives no memory order. |
| K:625–634 | D58, S:28897–28899. Arrive at Mix before returning statistics. Warp 12 waits in between. Its elected lane holds the slot until the gate has a successful wait. See [the interleaving](order.md#the-mix-gate). |

Two further sites look as if they needed an edit, and do not.

* **`setmaxnreg` apart by role** (lines 585, 2187, 3206, 3210, 4231, 4237, 4417, 4632; S:46453–46457). Each site is reached by whole warpgroups at one instruction. The branches before them test the warp number at a multiple of four (warps 0–3 at 585, 4–7 at 2187 and 3206, 8–11 at 3210 and 4231, 12–15 at 4237, 16–19 at 4417), or values that all threads of the block share. At 4632 the groups 4–7, 8–11 and 20–23 all come or all stay away, by `4·ctaid ≥ 3⌈T/2⌉`. Only the two Post groups run more than one, and `barrier.sync 1` or `2` of all 128 threads stands on both sides of the middle one.
* **Twelve registers read before a write** (`%r2134`–`%r2145` at lines 4881–4892). No path does this. The copy runs only if pack q + 1 is in the partition. For the first pack that is the test at line 4695 that guards their loads (4699–4705). For each later pack it is the previous round's test at 4894, which copied into them what the same round loaded under the equal test at 4783.

Both dumps assemble with `ptxas --gpu-name sm_103f --register-usage-level=10 -v`, 80 registers at entry and no spills. The edit reserves three named barriers including zero, versus one shipped. Retaining the elected lane across the wait avoids a spill. The same patch also assembles at 16 splits and 2 partitions with 80 registers, three barriers and no spills. The [B300 record](../../../hardware/b300-2026-12-27/tf32-64-rows/) for this edit matches every output and scratch byte in the sparse cases at 415 and 8192 and the dense stream 8192 → 4096 → 8192 across both texts. 

**Time.** This kernel's own time, not a served model's, on a B300 with nothing else running, against the library's build: the mean of 3 processes, with the least and the greatest.

| Load | As shipped, µs | With the edits |
|---|---:|---:|
| 415 tokens | 16.5 | 0.0 % (−0.1 to 0.0) |
| 8,192 tokens | 154.4 | +0.1 % (−0.2 to +0.3) |

Neither statement transfers automatically to shipped.ptx.

## What the model orders and PTX's letter does not

The proof takes these from the model, each by its name in [SURFACE.md](../../SURFACE.md).

* **A commit's signal hands on the products that it reports** (D-CR). So Fn and A are refilled, and D is loaded, after the products that used them.
* **One lane's release behind `bar.warp.sync` speaks for its whole warp** (D-BW), as each elected lane's arrival or count does.
* **A barrier keeps one history** that all its arrivals and waits share (D-C1), and a wait goes by the phase's parity alone (D-FP). The proof shows that no wait is ever two phases behind.
* **An `mbarrier.init` comes before the signals of copies and commits issued after it** (D-INIT).
* **The last commits may signal after the block has ended** (D-EXIT). Nobody waits for the last return of an A or Fn slot.
* **A `setmaxnreg` is not judged by its count** (D-SMR). That the counts fit the pool is argued in [order.md](order.md#completion-argument) and not proved.
* **All 148 blocks of a call run at once** (D-FAIR). The grid is cooperative, so the host's launch asks for this. The same premise has a waiting read see the last write in the end.

Of numbers, a TF32 product computes what was measured on Blackwell (D15), and PTX's error in ulps for `ex2` and `rcp` is read as two steps and one between adjacent numbers (D-ULP).

## Decoder and launch checks

The two texts have 14 unguarded uniform branches, which the front end reads exactly. The dependent decode of the 4925-line kernel has 4186 instructions, zero unmarked arithmetic, zero guarded uniform branches, two counter spins, 34 barrier retry sites and one grid wait. `sample.checkAdmits` is true. The shipped decode has 4167 instructions and 101 unmarked arithmetic sites. Its twelve globals prevent that same admission check. The default single-kernel walker drops the grid wait, so only the dependent decode checks its presence.

For a short comparison use the [launch](launch.json) with T = 1 throughout, recomputing allocation sizes using `Buf.bytes`, the token dimensions in the maps and the low 32 bits of parameter 9. Set run to [19]. This block owns one split and no consumer group, so all its waits can be answered locally. With `evtrun shipped.ptx task.json --seconds 65` the walker reports WRONG at line 3155, the A store at a warp base outside the issuing warp's lane range. With `evtrun kernel.ptx task.json --seconds 135` it reports DONE, 768/768 threads, 943533 lines executed. This comparison is of single schedules. Neither checks the host program's safety or output theorem.

For coverage of both consumers and ring reuse, a separate diagnostic used T = 897 and block zero alone (tasks 0, 148, 296). Supply the other blocks' contributions explicitly. Give scratch and y zero bytes for the zero input, and each counter the negative, modulo 2³², of this block's own net change including prepare. **This initial state is outside Contract.** With `evtrun kernel.ptx slice.json --seconds 340` all 768 threads ended, 3185585 lines executed, 3896 of 4045 statements exercised. The only completely unreached sites were line 50 and the four-way unrolled prepare bodies. The diagnostic checks the model can step through this code, including both stages of y. It cannot test whether the other blocks publish correctly or whether an acquire can return too soon.
