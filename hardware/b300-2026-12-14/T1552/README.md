# T1552 (B300) — FA4's one-CTA kernel against its proved output bound: no element of 201,486,336 O and 1,574,112 LSE over its bound; the worst at 0.34 (O) and 0.28 (LSE) of it, typical ratios near 0.002–0.005; against the later, sharper `errorO` (CPU recheck) none over and O's worst at 0.47

**Question.** Lachesis proves (`Lachesis/Proofs/FA4/Theorem.lean` of the first release, `host_attention` and `attention`; `Output/Statement.lean`, `OBound` and `LBound`) that the code `kernels/in-scope/fa4-1cta.ptx` decodes to, launched as `Contract` admits with inputs meeting `Values`, stores each O element within `errorO = (3/2¹¹ + (B + κ)/2¹⁷)·A + 5B/2²⁰·M + 2⁻²⁵` of exact attention (`attnO`) and each LSE element within `epsL(κ) + |attnL|/2²²` of the exact natural log-sum-exp (`attnL`), for every row whose row budget κ is at most 2¹⁰, where B = ⌈n/128⌉ for n keys, A is the attention-weighted mean of |V| in the element's column (`meanAbsV`), M the column's largest |V| over the keys and `epsL = 1/2¹³ + B/2¹⁹ + κ/2¹⁸`. Since A ≤ M, `errorO` implies the column-only bound `epsO(κ)·M + 2⁻²⁵` with `epsO = 3/2¹¹ + (2B + κ)/2¹⁷` (`column_bound`). That corollary was the proved bound when this test ran, so the run's O ratios below are against it; [the CPU recheck](#cpu-recheck-against-erroro-december-14) gives them against `errorO` (the LSE bound is unchanged).

**Result.** **No element exceeded its bound.** 141 configurations: eight synthetic families at 128 to 131,072 keys and 256 to 4,096 queries, plus Mistral-7B activations at up to 32,768 tokens. Over them, 201,486,336 O elements and 1,574,112 LSE rows were checked and every one was decided within its bound: 0 violations, 0 undecided. Every O element and LSE row was written and nothing outside them was. Q, K and V were left unchanged, and the grid of 148 CTAs and a small grid gave bit-identical outputs.

The largest err/bound was 0.337 for O and 0.284 for LSE:
- **O:** `qlarge`, sq 4096, sk 384, batch 0, head 1, row 2685, column 90. The word is one `.f16` step past the correctly rounded value: 2.087890625 against attnO = 2.0862438, err 1.65·10⁻³, M = 2.488, κ = 59.7.
- **LSE:** Mistral layer 0, query head 0, 4,096 tokens, row 2015. Err 9.0·10⁻⁵ at attnL = 12.922, κ = 34.6.

Typical ratios are two orders smaller. The median over configurations of each configuration's median ratio is 0.0019 for O and 0.0049 for LSE. The median configuration has 79% of its O words exactly attnO rounded to `.f16` (52% to 100% across configurations).

The cubin from ptxas 12.9.86 is a different binary, yet gave bit-identical O and LSE on a 20-configuration subset.

κ ranged from 0 (`zeroq`) to 397 (`large`); on the real activations it ran from 0.93 to 99.9, so no row fell outside the claim's κ ≤ 2¹⁰.

Status: HW+ (the bound held at every element measured; a measurement, not a proof) · B · ptxas 13.3.73, and 12.9.86 bit-identical on the subset.

## Run

December 14, 2026, 20:02–20:23 EST, job ours, on GPU 5 of the B300 node (NVIDIA B300 SXM6 AC, 148 SMs, driver 620.70.10, driver API 13050), as agent-bus v2 backfill (`bus run --gpus 5 --kind benchmark-timing`); another user's processes, unregistered on the board, shared the GPU (about 12 GB; the GPU drew 1,071 W at the sweep's start). The outputs do not depend on timing: every grid and both ptxas builds gave the same bits. Kernel: `kernels/in-scope/fa4-1cta.ptx` at `origin/reset` `faf16e03d9` (the edited PTX the proof decodes; edits in the first release's `kernels/index.json`), SHA-256 `e0a80603c895142b0e4de4de88e523ec75d196cf0ab100c5ab72d8ee64ab1bdd`, assembled by ptxas 13.3.73 (`ptxas -O3 -arch=sm_103a`) to a cubin of SHA-256 `2c515694733188bda7ec2a879830f74ddcfe000ddb0a279211c21d0ba392b34a`: 128 registers, 0 spill bytes, 16 barriers, no static shared memory. Harness `hardware/tests/fa4-error/` (sources' hashes in [sha256.txt](sha256.txt)):

```sh
T=hardware/tests/fa4-error F=$SCRATCH/fa4err                    # $SCRATCH: the node-local scratch directory
OUT=$F/sweep $T/go.sh build
python capture.py <Mistral-7B-Instruct-v0.3> $F/real/text.txt $F/real          # real activations (GPU)
bus run --gpus 5 --hours 0.75 --kind benchmark-timing --note ... -- \
  "REAL=$F/real OUT=$F/sweep $T/go.sh run $F/sweep/configs.txt; FA4E_LSE_PAD=37 OUT=$F/probe $T/go.sh run $F/probe/configs.txt"
REAL=$F/real OUT=$F/sweep $T/go.sh check $F/sweep/configs.txt                   # CPU only
python3 -I $T/summarize.py $F/sweep
```

`configs.txt` is `sweep.txt` followed by `real.txt`.

## The launch: `Contract.launch g sq sk nh nb`

`run.cpp` launches the cubin as `Contract.launch` (`Lachesis/Proofs/FA4/Contract.lean` of the first release) describes, one process per configuration:
- 512 threads, 232448 bytes of dynamic shared memory (`CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES`), grid (g, 1, 1), no cluster attribute (each CTA its own cluster), g = 148 (one CTA per SM) and then a small g (3, or 7 for one configuration) on the same inputs.
- Parameters, each in its declared size, every other byte 0: 0 `sq`; 1 `sk`; 4 LSE's pointer (bytes 0–7), head stride `sq` (24–31) and batch stride `sq·nh` (32–39), in elements; 5–8 the tensor maps of Q, K, V, O; 9 the scale, `float(1/√128 · 1.4426950408889634)` = `0x3e0293ee` (0.127517432), as FA4's host computes `softmax_scale_log2` (`flash_attn/cute/utils.py`, `compute_softmax_scale_log2`); 12 and 14 `Contract.divider` of the ⌈sq/256⌉ query blocks and of the heads (divisor, multiplier, two shifts), each checked against `Contract.Divider` at every index below 2³¹; 16 the tile count `qb·nh·nb`.
- Tensor maps: this driver's `cuTensorMapEncodeTiled` of `Contract.tensor`'s geometry, `.f16`, rank 4, dims (128, rows, nh, nb), byte strides (256, 256·rows, 256·rows·nh), box (64, 128, 1, 1), element strides 1, `CU_TENSOR_MAP_SWIZZLE_128B` (`Values.swizzle`: 128-byte span, 16-byte atoms), no interleave, OOB fill none (zeros), L2 promotion 128 B; Q, K, V and O in separate allocations, O and LSE inside allocations with 64 KiB guards on each side.

Every configuration meets `Contract` (the schedule, rows, LSE and apartness fields hold by construction) and `Values` (positive finite scale, finite inputs, |V| ≤ 2¹⁵, 1 ≤ sk ≤ 2²⁰, the swizzle); O's 128 columns make every O box hold 64 in-bounds elements per row (`NoSingleton`), and sq < 2³¹. `check.cpp` re-checks `Values` from the dumps.

**Coverage.** Before each launch O, LSE and their guards are filled with sentinels (`.f16` `0x7dea`, `.f32` `0x7fad0bad`, NaNs a kernel cannot produce from finite inputs). After it the guards must be intact, Q, K and V on the device must equal the host's copies, and the second grid's O and LSE must equal the first's bit for bit; `check.cpp` counts every O element (row < sq, column < 128, every head and batch) and every LSE row < sq still holding its sentinel. Because `Contract.launch` packs LSE's heads (head stride sq), a stray write to a row ≥ sq would land on the next head's row and could be overwritten; the probe (`FA4E_LSE_PAD=37`, a launch `Contract.lse` admits but not `launch`'s exact layout: head stride sq + 37) keeps 37 sentinel rows after each head and counts any written.

## Inputs

`common.hpp` generates each element from a counter-based hash of (seed, tensor, batch, head, row, column), rounded to `.f16` to nearest even (checked against numpy on 4M values, subnormals and ties included). Families:
- `gauss`: Q, K, V ~ N(0, 1).
- `large`: Q, K ~ U(−8, 8) (κ about 260–370), V ~ N(0, 1): peaked rows, raw scores of order ±1000.
- `qlarge`: Q ~ U(−8, 8), K, V ~ N(0, 1).
- `dominant`: Q's rows u + N(0, 1/16) with u a ±1 vector per (batch, head), one key per (batch, head) equal to u, other keys N(0, 1): that key carries from about 98% of the weight (1,024 keys) to about a quarter (131,072).
- `equal`: every K row of a (batch, head) the same, so every score of a row is equal (O is V's column mean).
- `outlier`: V's column 5 is N(0, 1)·8000 clipped to ±2¹⁵; column 77 holds 30,000 at one key.
- `zeroq`: Q = 0 (every score 0, κ = 0).
- `subnorm`: half of Q's and K's elements random subnormal `.f16`s (the `charge` floor 2⁻¹⁴).

The six main families run at sq ∈ {256, 1000, 4096} × sk ∈ {128, 384, 1000, 1024, 8192, 32768, 131072} with two heads and two batches (126 configurations); four `gauss` configurations exercise dividers with nontrivial multipliers (3 and 5 heads, 3 batches, 6 query blocks); `zeroq` and `subnorm` run at sq = 1000.

**Real activations.** A checkpoint already on the node, Mistral-7B-Instruct-v0.3 (Hugging Face safetensors, bfloat16; head dimension 128, 32 query and 8 KV heads, RoPE θ = 10⁶, another node user's copy, read in place), run by `capture.py`'s own forward pass (no transformers, tokenizers or safetensors code; float32, TF32 off) on 32,768 tokens of PTX-manual prose (`reference/ptx-isa-9.4.txt` lines 3000–20000; BOS, then longest-match vocabulary pieces, so valid tokens of the text though not necessarily its BPE segmentation). The forward pass checks out: its mean next-token loss on the text is 1.409 nats, against ln 32768 = 10.397 for chance. Captured: post-RoPE Q of query heads 0, 9, 18 and 27 with post-RoPE K and V of their KV heads (0, 2, 4, 6), at layers 0, 1, 15 and 31, rounded to `.f16`; heads are the four query heads and batches the four layers. Runs: the first 1,024, 4,096 and 32,768 positions (sq = sk, the model being causal, prefixes are exact), and the last 1,000 queries against all 32,768 keys. The kernel is non-causal, so these are the activations' numerics, not the model's attention.

## The reference

`check.cpp` evaluates `Statement.lean`'s definitions on the dumped inputs, element by element, on the CPU:
- Scores and sizes exactly: every finite `.f16` is an integer count of 2⁻²⁴, so `score` and `size` (with `charge(x) = max(|x|, 2⁻¹⁴)` for x ≠ 0) are integers of 2⁻⁴⁸, summed in int64 when 128·max|q|·max|k| < 2⁶³ and in `__int128` otherwise (the real activations' heads; on a synthetic dump the forced `__int128` path, `FA4E_WIDE=1`, gave the int64 path's results exactly). κ is the row's exact maximum of c·size over the first sk keys, M the column's exact maximum |V|, and the scope κ ≤ 2¹⁰ is decided in integers.
- Weights, sums and logs in float64: t = c·score; O_ref = Σ 2^(t−T)·V / Σ 2^(t−T) and L_ref = T·ln 2 + ln Σ 2^(t−T), T the row's largest t.
- The reference's own error, bounded per element (u = 2⁻⁵³, n = sk, τ the row's largest |t|, τX = τ(1+4u)): each exponent t_j − T is off by at most 6.02·u·τX, so each weight by a factor within εw = (4.3·τX + 4.01)·u (exp2 within 2 ulp); naive sums of positive terms give |Ŝ − S| ≤ b·S, b = εw + γₙ(1+εw), and |N̂ − N| ≤ a·S·M, a = εw + γₙ₊₁(1+εw), γₖ = ku/(1−ku); so refErr_O = (a + b + u(1+a+b))/(1−b)·(1+10⁻⁶)·M + 4n·2⁻¹⁰⁷⁴·M (underflowed weights), and refErr_L = 2.9·u·τX + b/(1−b) + 2u|ln Ŝ| + u|L_ref|. Common factors cancel in O's ratio and are carried exactly in L's T·ln 2, so the argmax's own error is counted once in εw.
- Verdicts: with err = |kernel − reference| and B the bound, an element violates only if err(1−2u) − refErr > B + mB, and lies within only if err(1+2u) + refErr ≤ B − mB, where mB = 8uB plus κ's rounding in the bound (and refErr_L/2²² for LSE's |attnL| term); anything else is `undecided`. The largest refErr seen was 9.5·10⁻⁷ (O, at `outlier`'s M = 32,768, i.e. 2.9·10⁻¹¹·M) and 1.5·10⁻¹¹ (LSE), against bounds of at least 1.5·10⁻³·M and 1.2·10⁻⁴.
- The comparator's calibration (`FA4E_CAL=f`): every written word replaced by the reference ± f·B (rounded to `.f16` or `.f32`) before comparison. On `gauss-q1000-k1000`: f = 1.5 flagged all 512,000 O and 4,000 LSE elements, f = 0.5 none, f = 1.02 511,999 and 4,000, f = 0.98 2 and 0 (the `.f16` rounding moving a few across).

A fresh helper checked `run.cpp` against `Contract.launch` and `check.cpp` against `Statement.lean` on the first small run before the sweep (no must-fix; it re-derived the error allowance and recomputed the worst O and LSE ratios with exact rationals, `0.07943889514` and `0.06513577286` against the harness's `0.0794388951356` and `0.0651357728644`); its should-fix items were applied before the sweep (input re-read, the LSE probe, the integer scope test, the `__int128` cross-check, size checks, hashes).

## Results

Full per-configuration table: [outputs/summary.md](outputs/summary.md). Each configuration's `result.txt` (sizes, κ range, counts, max error, percentiles of err/bound, the worst element, the run's guards and grid comparison) and its three worst O and LSE elements: [outputs/results.txt](outputs/results.txt). Run and check logs: [outputs/run.log](outputs/run.log), [outputs/check.log](outputs/check.log). Build: [outputs/build.txt](outputs/build.txt). Calibration: [outputs/calibration.txt](outputs/calibration.txt). Probe: [outputs/lse-pad-probe.txt](outputs/lse-pad-probe.txt). ptxas 12.9 comparison: [outputs/ptxas-12.9.txt](outputs/ptxas-12.9.txt). Capture metadata and the forward-pass check: [outputs/capture.txt](outputs/capture.txt).

Per family (all configurations of the family; p50 is each configuration's median err/bound):

| family | configs | κ, all rows | O err/bound, max | O p50, range | LSE err/bound, max | LSE p50, range |
|---|---|---|---|---|---|---|
| gauss | 25 | 9.72–18.6 | 0.0896 | 1.2·10⁻⁵–0.0053 | 0.163 | 0.00064–0.0102 |
| large | 21 | 245–397 | 0.184 | 0.00081–0.0045 | 0.0986 | 0.0049–0.0091 |
| qlarge | 21 | 51.2–86.3 | **0.337** | 0.00054–0.0124 | 0.257 | 0.0059–0.0086 |
| dominant | 21 | 15.0–19.2 | 0.276 | 0.00035–0.0192 | 0.0165 | 0.00066–0.0023 |
| equal | 21 | 6.61–14.8 | 0.0241 | 3.4·10⁻⁶–0.0019 | 0.0735 | 0.00045–0.0598 |
| outlier | 21 | 9.72–18.6 | 0.0896 | 1.2·10⁻⁵–0.0052 | 0.163 | 0.00064–0.0102 |
| zeroq | 3 | 0 | 0.0251 | 2.5·10⁻⁵–0.0020 | 0.00073 | 0.00011–0.00073 |
| subnorm | 4 | 2.53–8.29 | 0.0454 | 8.0·10⁻⁶–0.0043 | 0.0569 | 0.00071–0.0108 |

The real activations (Mistral-7B-Instruct-v0.3; 16 (layer, head) pairs a configuration):

| run | sq | sk | κ | O max err | O err/bound p50 / p99 / max | LSE max err | LSE err/bound p50 / p99 / max | O words correctly rounded |
|---|---|---|---|---|---|---|---|---|
| first 1,024 tokens | 1024 | 1024 | 0.93–60.6 | 1.46·10⁻³ | 0.0032 / 0.051 / 0.238 | 8.3·10⁻⁵ | 0.0036 / 0.072 / 0.282 | 78.4% |
| first 4,096 tokens | 4096 | 4096 | 0.93–76.3 | 1.57·10⁻³ | 0.0025 / 0.037 / 0.249 | 9.2·10⁻⁵ | 0.0030 / 0.045 / **0.284** | 82.9% |
| last 1,000 queries | 1000 | 32768 | 4.26–90.9 | 1.72·10⁻³ | 0.0010 / 0.015 / 0.083 | 1.04·10⁻⁴ | 0.0040 / 0.033 / 0.130 | 78.2% |
| all 32,768 tokens | 32768 | 32768 | 0.93–99.9 | 2.29·10⁻³ | 0.0009 / 0.013 / 0.106 | 1.08·10⁻⁴ | 0.0032 / 0.023 / 0.138 | 81.7% |

The two 32,768-key runs each had one (layer, head) pair whose inputs needed the `__int128` path (|k| up to 21.4).

By key count, over the six main families at two heads and two batches (the 2,000-key row is the single `gauss` 1300 × 2000 configuration):

| sk | epsO at κ = 0 | O err/bound, max | O p99, max | O p50, median | LSE err/bound, max | LSE p50, median | O max err / M |
|---|---|---|---|---|---|---|---|
| 128 | 0.00148 | 0.276 | 0.168 | 0.0052 | 0.257 | 0.0070 | 5.3·10⁻⁴ |
| 384 | 0.00151 | 0.337 | 0.156 | 0.0036 | 0.245 | 0.0068 | 7.0·10⁻⁴ |
| 1000 | 0.00159 | 0.294 | 0.119 | 0.0030 | 0.243 | 0.0049 | 6.6·10⁻⁴ |
| 1024 | 0.00159 | 0.303 | 0.125 | 0.0030 | 0.242 | 0.0048 | 6.6·10⁻⁴ |
| 2000 | 0.00171 | 0.0178 | 0.0049 | 0.0010 | 0.0188 | 0.0037 | 3.2·10⁻⁵ |
| 8192 | 0.00244 | 0.175 | 0.052 | 0.0019 | 0.182 | 0.0025 | 5.9·10⁻⁴ |
| 32768 | 0.00537 | 0.085 | 0.022 | 0.00097 | 0.109 | 0.0013 | 5.5·10⁻⁴ |
| 131072 | 0.0171 | 0.026 | 0.0082 | 0.00018 | 0.050 | 0.00068 | 5.1·10⁻⁴ |

## How loose the bound is

- **Where the worst elements sit.** O's bound has the floor 3·2⁻¹¹·M, of which 2·2⁻¹¹ are P's and O's 16-bit roundings (`Statement.lean`'s header). O's own final rounding is at most half an `.f16` step, at most 2⁻¹¹·|attnO| ≤ 2⁻¹¹·M, so on its own it can use at most a third of the floor.
  - The worst elements sit just there: 0.32–0.34, in `qlarge`, `large` and `dominant` rows, whose peaked weights make |attnO| approach M (2.09 against 2.49 in the worst).
  - Each of the worst configuration's 16 worst words is the `.f16` neighbour of the correctly rounded one. So the kernel's error before rounding (P's `.f16` weights, `ex2`'s emulation, the MMA's truncation) passed a rounding midpoint, but stayed well inside the remaining two thirds.
  - Where |attnO| ≈ M the bound is about three half-steps of the output format. No `.f16` result could be held to better than one, so the floor term is within a factor of about 3 of what is attainable there.
- **Typical elements are far looser.** M is the column's largest |v| over all keys, while attnO is a weighted mean that is usually much smaller (for `gauss` at 1,000 keys, |attnO| has median 0.035 and 99th percentile 0.14, against M of 2.75–4.77). The median ratio is therefore about 0.002 for O.
- **The bound grows with length, the error does not.** The ⌈n/128⌉ terms (the MMA's accumulation, D15, among them) take epsO at κ = 0 from 1.48·10⁻³ at 128 keys to 1.71·10⁻² at 131,072 (×11.6). Over the same range the largest measured err/M stays between 5·10⁻⁴ and 7·10⁻⁴, so the largest ratio falls from about 0.3 to 0.026.
  - The kernel's accumulation error does not grow like ⌈n/128⌉ on these inputs. The proof's per-block accumulation term (90·⌈n/128⌉·2⁻²⁴) is worst-case.
- **κ costs little here.** The κ terms (κ/2¹⁷ for O, κ/2¹⁸ for LSE) add at most 397/2¹⁷ = 3.0·10⁻³ (`large`), and on the real activations 7.6·10⁻⁴.
- **LSE.** epsL's floor 2⁻¹³ dominates at short lengths, and the measured LSE errors (≤ 1.1·10⁻⁴) reach 0.28 of the bound on short real rows, falling with length as O's do.

## CPU recheck against `errorO`

After the proof sharpened O's bound to `errorO` (job ours, the same evening), the 141 configurations' saved words were rechecked on the CPU against it. No GPU ran: the words are this run's dumps. The checker is `hardware/tests/fa4-error/check.cpp` at SHA-256 `b0e284072c982e6ed1693d7b1e1d03b132bc4d01124d7342e7582e66e7e0dfde`, which adds A (the same shifted float64 weights as O, with the reference's error allowance carried into the comparison margin) and, with `FA4E_RATIOS=1`, reports each word's ratio against both bounds. Every configuration reproduced its saved column-bound and LSE results.

**Every one of the 201,486,336 O words and 1,574,112 LSE words is within its bound**: no violation, and none undecided, unwritten, nonfinite or out of scope. The largest O ratio rose from 0.337 to 0.471, at `outlier`, sq 4096, sk 128, batch 1, head 0, row 3018, column 77: attnO = 1093.876, the word 1093 (one `.f16` step from the correctly rounded 1094), A = 1094.63, M = 30,000, κ = 12.77. There M is an outlier key's |V| far above the weighted A, and that element's bound fell from 47.33 to 1.861 (×25.4). The largest LSE ratio stays 0.284. The median of the configurations' median O ratios rose from 0.0019 to 0.0066.

Ratios by family (all 141 configurations; "typical" is the median of the configurations' medians, "peak p99" the largest configuration p99), old bound against `errorO`:

| Family | Runs | Old max | New max | Old peak p99 | New peak p99 | Old typical | New typical |
|---|---:|---:|---:|---:|---:|---:|---:|
| gauss | 25 | 0.089585 | 0.22715 | 0.027555 | 0.089266 | 0.0015861 | 0.0064514 |
| large | 21 | 0.18387 | 0.25538 | 0.058388 | 0.12932 | 0.0043433 | 0.024927 |
| qlarge | 21 | 0.33664 | 0.43533 | 0.096192 | 0.23335 | 0.0092005 | 0.042852 |
| dominant | 21 | 0.2758 | 0.30373 | 0.16801 | 0.26478 | 0.015267 | 0.079187 |
| equal | 21 | 0.024134 | 0.079148 | 0.013673 | 0.047423 | 0.00048641 | 0.0019725 |
| outlier | 21 | 0.089585 | 0.47083 | 0.027533 | 0.094744 | 0.0015766 | 0.0064397 |
| zeroq | 3 | 0.025114 | 0.082342 | 0.014302 | 0.049646 | 0.000517 | 0.0021067 |
| subnorm | 4 | 0.045364 | 0.15042 | 0.020455 | 0.068824 | 0.00070101 | 0.0027772 |
| mistral | 4 | 0.24864 | 0.40151 | 0.050826 | 0.17209 | 0.0017452 | 0.0081311 |
| All | 141 | 0.33664 | 0.47083 | 0.16801 | 0.26478 | 0.0018846 | 0.0065584 |

By key count, over the six main families at two heads and two batches as in the table above:

| Keys | Runs | Old max | New max | Old peak p99 | New peak p99 | Old typical | New typical |
|---|---:|---:|---:|---:|---:|---:|---:|
| 128 | 18 | 0.2758 | 0.47083 | 0.16801 | 0.26478 | 0.005243 | 0.02162 |
| 384 | 18 | 0.33664 | 0.43533 | 0.15602 | 0.25181 | 0.0036288 | 0.019018 |
| 1000 | 18 | 0.29414 | 0.40987 | 0.11858 | 0.23448 | 0.0029906 | 0.016735 |
| 1024 | 18 | 0.30284 | 0.40247 | 0.12469 | 0.23113 | 0.0029699 | 0.016692 |
| 2000 | 1 | 0.017754 | 0.058856 | 0.004901 | 0.019417 | 0.0010281 | 0.0041479 |
| 8192 | 18 | 0.17456 | 0.27784 | 0.051528 | 0.12373 | 0.0019029 | 0.0092759 |
| 32768 | 18 | 0.085306 | 0.13831 | 0.021866 | 0.048261 | 0.00096763 | 0.0029874 |
| 131072 | 18 | 0.025987 | 0.042216 | 0.008167 | 0.016989 | 0.00018225 | 0.00048447 |

The gain is smallest on long rows: at 131,072 keys and κ = 0 the term 5B·2⁻²⁰·M alone limits it to ×3.5. Signed cancellation can also leave |attnO| far below A.

Each configuration's sizes, seed, both ratios' max, p99 and p50, and its worst word under `errorO` are in [recheck/recorded-configs.tsv](recheck/recorded-configs.tsv). The commands, from a directory holding the checker built as `check` and the 141 dumps listed in `recorded.txt` (`extra` names six further dumps outside this record, not reported here):

```sh
g++ -O3 -march=native -ffp-contract=off -std=c++17 -pthread -Wall -Wextra hardware/tests/fa4-error/check.cpp -o check
timeout 4500 python3 -I recheck.py 24 recorded extra   # ./check <dump> 24 with FA4E_RATIOS=1 on each dump; asserts the saved results reproduce
timeout 240 python3 -I stats.py recorded extra         # writes recorded-configs.tsv
timeout 180 python3 -I compare.py                      # writes the two tables above (family.md, length.md); prints compare.log
```

[recheck.py](recheck/recheck.py), [stats.py](recheck/stats.py), [compare.py](recheck/compare.py) and its output [compare.log](recheck/compare.log) are copied as run.

## Relative error against attnO

Over the same 141 configurations' saved words, on the CPU (no GPU ran):

| \|attnO\| | words | share | max | p99.99 | p99 | p50 |
|---|---:|---:|---:|---:|---:|---:|
| ≥ 2⁻¹⁴ (`.f16` normal) | 200,661,827 | 99.59% | 36.93 | 0.1345 | 3.88·10⁻³ | 1.99·10⁻⁴ |
| [2⁻²⁵, 2⁻¹⁴) (`.f16` subnormal) | 824,154 | 0.41% | 756.8 | 54.1 | 1.00 | 1.45·10⁻³ |
| < 2⁻²⁵ | 355 | 1.8·10⁻⁶ | 4,993 | 4,993 | 958.8 | 1.37 |
| ≥ 0.01·M (all `.f16` normal) | 141,781,298 | 70.4% | **0.01464** | 3.53·10⁻³ | 8.08·10⁻⁴ | 1.80·10⁻⁴ |
| ≥ 2⁻¹⁴ with A ≤ 2\|attnO\| (little cancellation) | 58,150,396 | 28.9% | **3.43·10⁻³** | 8.56·10⁻⁴ | 5.53·10⁻⁴ | 1.64·10⁻⁴ |
| all | 201,486,336 | 100% | 4,993 | 0.435 | 4.43·10⁻³ | 1.99·10⁻⁴ |

**Large relative errors come from cancellation.** `errorO` is absolute and scales with A, the weighted mean of |v|. Where signed values cancel, |attnO| ≪ A and the relative error is unbounded, though the error stays well inside `errorO`:
- **Worst at normal size, 36.9:** `outlier`, sq 4096, sk 128, batch 1, head 1, row 1703, column 5. attnO = −0.010274, O = +0.36914 (the sign is wrong too). A = 6,176.8, M = 21,952, κ = 12.83, so A/|attnO| = 6.0·10⁵. The error 0.379 is 0.039 of `errorO` = 9.80. This is the family's column of V ~ 8000·N(0, 1).
- **Other families:** the worst normal-size word is 3.43 (`qlarge`), 3.25 (`large`), 1.76 (Mistral: attnO = 1.16·10⁻⁴, A = 0.871) and 1.29 (`gauss`). Each sits near 10⁻⁴ with A near 1.
- **Worst at |attnO| ≥ 0.01·M, 1.46%:** `large`, sq 4096, sk 384, batch 0, head 0, row 1290, column 30. attnO = 0.031838, O = 0.031372 (15 `.f16` steps off), A = 1.488, M = 2.975, κ = 330.0. A/|attnO| = 46.7 is moderate cancellation, and err/A = 3.1·10⁻⁴ = 0.64·2⁻¹¹. The error is 0.078 of `errorO`.
- **Worst with little cancellation, 0.343%:** Mistral, 32,768 tokens, layer 31, head 9 (batch 3, head 1), row 22861, column 75. attnO = 0.0090643, O = 0.0090332 (4.1 `.f16` steps off), A = 0.01278, A/|attnO| = 1.41. The class's p99, 5.5·10⁻⁴, is about one half-step of `.f16` (2⁻¹² to 2⁻¹¹ relative).
- **Subnormal and smaller outputs:** a few steps of 2⁻²⁴ against a tiny attnO. The worst subnormal is attnO = −7.5·10⁻⁸ against O = 5.7·10⁻⁵ (`large`, A = 0.63). The worst below 2⁻²⁵ is attnO = 3.6·10⁻¹⁰ against O = −1.79·10⁻⁶, which is −30·2⁻²⁴ (Mistral, A = 0.036).

**Correctly rounded:** 159,461,998 of the 201,486,336 words (79.14%) equal attnO rounded to `.f16`, by value. 18,486 more (0.009%) are undecided because the reference's error bound straddles a rounding midpoint; 18,056 of those are in `equal` and `zeroq`, where every weight is 1 and attnO is a column's mean of V, exactly on a midpoint. With exact fractions, `equal` at 128 and 384 keys (256 queries) and `zeroq` have 2, 1 and 2 such columns per configuration, matching their 512, 256 and 2,000 undecided words; the other four configurations' counts are the same columns times their rows. By class: 79.26% of normal-size outputs, 50.1% of subnormal ones and 44.8% of those below 2⁻²⁵.

**T1554's nine adversarial runs** (409,600 words; [relpool-t1554.log](recheck/relpool-t1554.log)):
- **Normal size, 1.000:** `okappa` writes O = 0 against attnO = 7.50·10⁻⁴. There A = M = 0.5, so A/|attnO| = 667, and κ = 522.
- **Little cancellation, 5.84%:** `len` at 2²⁰ keys, attnO = 1.38563, O = 1.30469, A = attnO. This is 0.55 of `errorO`, which allows 10.6% relative there. At 131,072, 32,768 and 8,192 keys the figure is 0.88%, 0.26% and 0.089%, and `floor` gives 0.097%.
- **Subnormal outputs:** `abs` gives 1.000, attnO = 2⁻²⁵ rounding to 0.
- **Zero columns:** the 131,072 words of all-zero V columns are exact.
- **Correctly rounded:** 36.4%, with 16,384 undecided, `abs`'s exact ties.

**Method.** [relcheck.patch](recheck/relcheck.patch) adds to `check.cpp` (SHA-256 `b0e28407…dfde`; patched, `92c78839…25b4`) each word's relative error and a rigorous interval for it. The interval bounds the float64 reference's error by refT = relO·A + 4n·2⁻¹⁰⁷⁴(M + 1). This is the README's naive-sum bound applied to Σ w|v| = S·A before it is replaced by S·M.
- **Classes:** taken from the float64 |attnO|. No word lies within refT of a class edge (2⁻¹⁴, 2⁻²⁵, M/100, A = 2|attnO|), and none has |attnO| ≤ refT. So every class maximum above is decided: the largest lower and upper bounds agree to the digits shown.
- **Reproduction:** the patched checker reproduced every configuration's `result.txt` and `worst.txt` ([relrun.log](recheck/relrun.log)). The only difference is the row named for ratios tied across identical rows (`zeroq`), which the unpatched checker also varies with threads.
- **Independent recheck:** [relexact.py](recheck/relexact.py) recomputes single words from the dumps at 60 digits with Python's `decimal`, sharing no code with the checker. On the five worst words above (T1552's three, T1554's `okappa` and `len`), it agrees with the checker to 10 digits ([relexact.log](recheck/relexact.log)).
- **Review:** a fresh critic checked the bound and the pooling. Its must-fix, T1554's all-zero V columns reported as 0/0, was fixed (a class of its own, exact) before these numbers.

The commands, with the dumps linked one directory per configuration (q, k, v, o, lse and meta, so the checker's outputs land beside the links, not in the dumps):

```sh
patch -o relcheck.cpp hardware/tests/fa4-error/check.cpp relcheck.patch
g++ -O3 -march=native -ffp-contract=off -std=c++17 -pthread -Wall -Wextra -I hardware/tests/fa4-error relcheck.cpp -o relcheck
timeout 1200 python3 -I relrun.py 96 t1552.txt <the recheck's saved results>   # 4 minutes on 96 threads; asserts result.txt and worst.txt reproduce
timeout 600 python3 -I relpool.py t1552.txt > relpool.log                      # the table, worst words per class and family, rounded fraction
timeout 400 python3 -I relexact.py <dump directory> <b> <h> <i> <e>              # one word at 60 digits
```

[relpool.log](recheck/relpool.log) also gives each family's worst word per class.

## Not covered

- One machine (B300, driver 620.70.10), `.f16` inputs only, and the non-causal one-CTA kernel at head dimension 128 (the proof's subject). There is no H200 or A100 run: neither has `tcgen05`.
- `Contract.launch`'s packed layout and tensor maps only, apart from the LSE probe. The other strides, interleaved layouts and swizzles that `Contract` admits are not run, nor heads and batches beyond 5 and 3.
- One seed per family and size, and one model and text for the real activations, with greedy tokenization. Rows with κ > 2¹⁰, where the claim says nothing, never occurred, so the out-of-scope path was not exercised.
- ptxas 13.3.73 everywhere and 12.9.86 on a subset (bit-identical). The driver JIT was not run.
- The raw dumps (inputs and outputs of every configuration, 9.9 GB) stay on the run node's local scratch, `$SCRATCH/fa4err/`, which is not backed up. Every input is regenerated from `common.hpp` and `sweep.txt`, and the real activations from `capture.py` and the checkpoint. `capture.py`'s `--loss` option was added after the capture: the forward pass and writing code that produced the files are unchanged.
