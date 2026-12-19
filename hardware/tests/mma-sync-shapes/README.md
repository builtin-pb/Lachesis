# mma-sync-shapes — the `mma.sync` forms Blackwell kernels use beyond the recorded paths (B300)

The model gives `mma.sync` a result only on paths records measured (D15): `m16n8k16` f16/bf16 and `m16n8k8` tf32 with F32 D, and `m16n8k16` f16 with F16 D (T017, T020, T058, T212, T263, T298, T945). A corpus of Blackwell kernels also uses the forms below. This test asks, on the B300 (`sm_103a`), for each form: (1) whether its fragments sit where PTX's figures put them, and (2) whether every D cell equals the predicted function, with alternatives that must each fail somewhere.

| Mode | Forms (`mma.sync.aligned.` + this, the corpus's exact spelling) | Corpus kernels |
|---|---|---|
| `f8` | `m16n8k32.row.col.{f32,f16}.{e4m3,e5m2}.{e4m3,e5m2}.{f32,f16}`: 8 forms | 619 (`f32.e4m3.e4m3.f32`) + ~40 |
| `f16k8` | `m16n8k8.row.col.f32.f16.f16.f32`, `m16n8k8.row.col.f16.f16.f16.f16`, `m16n8k8.row.col.f32.bf16.bf16.f32` | ~60 |
| `i8k32` | `m16n8k32.row.col.s32.{s8,u8}.{s8,u8}.s32.satfinite` and the same without `.satfinite`: 8 forms | 75 |
| `i4k64` | `m16n8k64.row.col.s32.{s4,u4}.{s4,u4}.s32.satfinite` and without: 8 forms | 8 |
| `i8m8` | `m8n8k16.row.col.satfinite.s32.s8.s8.s32` and without | 19 |
| `i4m8` | `m8n8k32.row.col.satfinite.s32.s4.s4.s32` and without | 1 |
| `f64` | `m8n8k4.row.col.f64.f64.f64.f64` | 29 |

The corpus writes `.satfinite` last for `m16n8k32` and `m16n8k64`, where PTX's syntax puts it after `.col` (S:34167, S:34173); both ptxas versions accept that spelling. The forms without `.satfinite` are not in the corpus; they cost nothing and test the wrap rule.

## What ptxas makes of them

Both ptxas 13.3.73 and 12.9.86 compile every form to the same instructions on `sm_103a` (`run.sh` audits each probe kernel; the table is in its `expected`):

- `f8`: no FP8 tensor instruction. Each E4M3/E5M2 byte is converted to f16 (`F2FP.F16.E4M3.UNPACK_B`, `F2FP.F16.E5M2.UNPACK_B`, exact), then two `HMMA.16816.F32` (or `.F16`) run with a zero accumulator: the first on bytes 0–1 of every A and B register (k mod 4 in {0, 1}), the second on bytes 2–3, accumulating on the first. C is added last by `FADD` (F32 D) or `HADD2` (F16 D), nearest-even.
- `i4k64` and `i4m8`: each 4-bit element is sign- or zero-extended to 8 bits, two `IMMA` (`.16832` or `.16816`) run without `.SAT` and with a zero accumulator, and C is added after them; with `.satfinite`, that last add detects signed overflow from the operands' sign bits and selects the bound.
- `i8k32`: one `IMMA.16832.{S8,U8}.{S8,U8}` (`.SAT` with `.satfinite`). `i8m8`: one `IMMA.16816.S8.S8` (`.SAT` with `.satfinite`). `f16k8`: one `HMMA.1688.F32`, `.F16` or `.F32.BF16`. `f64`: one `DMMA.8x8x4` (no `DFMA` sequence).

So for `f8` this test measures ptxas's emulation, and the prediction below (MMA-Sim's single pass over K 32) differs from the compiled code's function in most random cells. Both are compared: the compiled function is the alternative `as-compiled-two-f16-HMMA-then-add-C`. If the first HMMA overflows f16 (F16 D), its infinity carries through the second HMMA and `HADD2`; T1622's run predates that rule, and its `rand-full-range` counts off this alternative equal the cells where the two rules differ ([T1622](../../b300-2026-12-18/T1622/README.md)). MMA-Sim lists no FP8 `mma.sync` for Blackwell (`nv_ptx/isa_mma.py:72-74`: only the sm_80 and sm_75 forms); the prediction applies its Blackwell parameters to these types, as the task states it.

## One launch

`probe<Op>` runs one MMA per warp, one trial per warp, 128 threads per block. Lane `l` of warp `w` loads its A, B and C registers from global memory (`A[(32w + l)·NA + i]`, etc.), so nothing folds; the MMA is an `asm volatile` with the form's exact spelling; D's registers go back to global memory, which is pre-filled with `0xA5A5A5A5` so an unwritten cell cannot pass. The host packs each trial's matrices into lanes by the figures' rule and unpacks D the same way. A 300-second `alarm` prints `TIMEOUT` and exits; nothing in the kernel waits.

## (1) Fragment layout

One rule reads every figure here (g = `%laneid >> 2`, q = `%laneid % 4`, EPR elements per 32-bit register, 8 for 4-bit types, one `.f64` per register): A register r element i is row g + 8(r & 1), column q·EPR + i + (r >> 1)·4·EPR; B register r element i is row q·EPR + i + r·4·EPR, column g; C/D element e is row g + 8(e >> 1), column 2q + (e & 1); element i of a register sits at bits [i·b, (i+1)·b). Sources: `m16n8k8` S:33073–33076, S:33164–33166, S:33256–33259; `m16n8k32` S:33664–33668, S:33739–33742, S:33782–33785; `m16n8k64` S:33827–33831, S:33868–33871, Figure 99 (S:33897); `m8n8k4` `.f64` S:32522–32524, S:32547–32549, S:32575–32577; `m8n8k16` S:32611–32613, S:32639–32641, S:32666–32668; `m8n8k32` S:32702–32704, S:32730–32732, S:32757–32758. The program first checks that the rule places each element of A, B and C exactly once.

Labelled trials per form: M·K trials with A one-hot (1 at one position, zero elsewhere) and B random nonzero labels, so D's row m must be B's row k and every other cell zero; K·8 trials with B one-hot and A labelled, so D's column n is A's column k; four trials with A = B = 0 and C labelled, so D = C. Each single product is exact in D's type. A trial whose D differs is explained by searching the one-hot position that reproduces it: `PLACE <form> A(m,k) figure=(m,k) lane= reg= elem= hardware=(m',k')` (or `unexplained`), and for C/D the C cell whose label came back. A joint permutation of rows in A, C and D (or of columns in B, C and D, or of k in A and B) changes no product and no experiment can see it; every other misplacement changes some D.

## (2) Arithmetic

Every cell of every trial is compared with the prediction and with each alternative; `OFF` lines show the first six cells off the prediction per campaign, `ARITH <form> <campaign> cells= off=` counts them, and `ALT <form> <campaign> <alternative> differ=` counts the cells where an alternative differs from the hardware. `SEPARATION <form> <alternative> differ=<n> SEPARATED|NOT_SEPARATED` sums them: an alternative with `differ=0` equalled the hardware in every cell.

**Float forms** (`f8`, `f16k8`). Prediction: MMA-Sim's `MMA` for "Blackwell" (`nv_ptx/sim.py:44-75`): `MMA_T_FDPA` with F 25 (`:6-14`), L_max = 32 bytes / element size (`:15-23`, so one pass over K here), e_zero −133 with RZ to f32 for F32 D and −21 with RNE to f16 for F16 D (`:24-41`), ported from `arithmetic/fdpa.py`: `frexp_and_normalize` (`:27-44`; a subnormal operand takes its type's subnormal exponent, `helper.py:3-13`), `truncated_fused_sum` (`:75-82`), `t_fdpa` (`:85-102`, zero terms at e_zero, zero results +0), `ldexp_and_normalize` (`:47-72`). The F32-D port equals `mma-f8-pair`'s hardware-checked port (T324, T1576) on 80,000 random E4M3/E5M2 cells. Alternatives: `F24`, `F26`; `exact-one-rounding` (the exact sum, one rounding as D's); `two-K-halves` (two passes of K/2, the running value rounded as D's type: Ampere's form); `subnormal-leading-bit-exponent` (a subnormal operand's exponent from its leading bit, the reading T1576 refuted for `tcgen05`); `subnormal-inputs-zero`; `ieee-zero-sign`; for fp8, `as-compiled-two-f16-HMMA-then-add-C` (above); for F16 D, `f32-sum-then-rn-f16` (the F32-D function, then nearest-even to f16) and `f16-overflow-max-finite`.

Campaigns: `rand` (256 trials; A and B over all finite codes, or, for F16 D, codes small enough that sums stay finite; C random, one in eight zero), `rand-full-range` (fp8 with F16 D, 128 trials, overflow included), `cancel` (128 trials; C is minus the products' exact sum rounded to D's type, so D is the residual), and `edges`, one designed cell (0, 0) each, printed as `EDGE <form> <name> hw= pred= MATCH|OFF alternatives_off: ...`:

| Edge | Cell (0,0) | Separates |
|---|---|---|
| `subnormal-A`, `subnormal-B`, `subnormal-x-subnormal`, `subnormal-beside-one` | smallest subnormals (and 3×) against 1 or each other, C 0 | subnormal inputs kept |
| `subnormal-raw-exponent` | the smallest subnormals' product, C between the window bottoms under the raw and leading-bit exponents (F32 D) | the subnormal exponent (T1576's vector) |
| `subnormal-raw-exponent-big-x-sub` (F32 D), `subnormal-raw-exponent-f16-tie` (F16 D) | the largest power of two in A's type times B's smallest subnormal; C 1.5·2^(e_raw−26), or an f16 rounding tie broken by a product kept only under the leading-bit exponent | the subnormal exponent where the product sets the window |
| `window-K-products-at-2^-25` | C 256 and K products 1.5·2^-17 | F24, F25, F26, exact |
| `f16-tie-plus-2^-26`, `f16-tie-plus-2^-25` | C 256, a product at half an f16 ulp and one just below or inside the window | F16 D's window and tie rule |
| `f16-max-plus-8`, `f16-max-plus-16-tie`, `f16-overflow-2^16` | C 65504 plus 8 or 16, or a product 2^16 | F16 D overflow to infinity |
| `cancelling-products-beside-small` | +256 and −256 beside 1.5·2^-17 | no overflow or loss from cancelling products |
| `zero-all-negative-zero`, `zero-exact-cancel`, `zero-tiny-negative` | every term −0; 1 − 1 with C −0; a negative product that F16 D rounds to zero | zero results' sign |
| `f16-ezero-tie` (F16 D, f16 inputs) | products 2^-25 and 2^-47, C 0 | e_zero −21 |

An edge whose values the form's types cannot hold prints `SKIP`.

**Integer forms** (`i8k32`, `i4k64`, `i8m8`, `i4m8`). Prediction from PTX: "The integer mma operation is performed with .s32 accumulators. The .satfinite qualifier indicates that on overflow, the accumulated value is limited to the range MIN_INT32.. MAX_INT32 … If .satfinite is not specified, the accumulated value is wrapped instead" (S:34294–34299): D = C + Σ a_k·b_k exactly, clamped with `.satfinite`, wrapped without. Alternatives: `other-overflow-rule` (wrap with `.satfinite`, clamp without), `clamp-each-partial-sum-K-order` and `-reverse-K` (C, then each product, clamping each partial sum), `A-signedness-misread`, `B-signedness-misread` (for 4-bit types this is the sign extension). Clamping the product sum before adding C is no alternative: |Σ| ≤ K·max|a|·max|b| ≤ 2^19. Campaigns: `rand` (256 trials, all codes, C over all of int32), `near-limit` (256 trials, C within that bound of INT32_MAX or INT32_MIN, products of both signs), `partial-sum-order` (64 trials: one K half's products at the positive extreme, the other's at the negative, in either order, C near either bound, so a clamped partial sum differs from the exact sum).

**f64**. Prediction: MMA-Sim's `MMA_FMA` (`arithmetic/fma.py:66-71`: `c = fma(a_k, b_k, c)` for k = 0..3, IEEE nearest-even), PTX's "Precision of the element-wise multiplication and addition operation is identical to that of .f64 precision fused multiply-add", `.rn` the default (S:34280–34284). Alternatives: `fma-chain-reverse-K`, `pairwise-rounded` (rounded products, two pair sums, then C), `exact-one-rounding` (a 1024-bit fixed-point sum), `rounded-products-sequential`. Campaigns: `rand` (exponents −20..20), `cancel` (C minus the products' exact sum), `mixed-magnitude` (each K column of A scaled by 2^−60..2^60, C up to 2^±80) and five edges (`product-rounding`, `pairwise`, `K-order`, `big-cancel`, `zero-sign`).

**What cannot separate, by construction.** `subnormal-leading-bit-exponent` with F16 D and an E4M3 B: every E4M3 product is at least 2^-18, so no term falls between the two readings' window bottoms where an f16 result could show it. `clamp-each-partial-sum-*` for `u8.u8` and `u4.u4` with `.satfinite`: every product is non-negative, so the partial sums are monotone and a clamp of one equals a clamp of the sum. These print `NOT_SEPARATED` in every run.

## Verdict

`FORM_RESULT <form> PASS` when no layout trial is off and the prediction equals the hardware in every cell of every campaign and edge; `VERDICT <mode> PASS` when every form of the mode passes, `FAIL` otherwise, `INCONCLUSIVE` on a CUDA error or a figure rule that does not place each element once. A `FAIL` with an alternative at `differ=0` names the function the hardware computed. For `f8`, the SASS above predicts that outcome with `as-compiled-two-f16-HMMA-then-add-C`.

## Running

```
# the caller holds one GPU through the agent-bus board; run.sh never chooses one
CUDA_VISIBLE_DEVICES=<gpu> hardware/tests/mma-sync-shapes/run.sh /abs/new/dir
ASSEMBLE_ONLY=1 hardware/tests/mma-sync-shapes/run.sh /abs/new/dir # build and audit the SASS only
DRY=mmasim hardware/tests/mma-sync-shapes/run.sh /abs/new/dir      # no GPU: shows what each campaign separates
./test --list; ./test <mode>; ./test <mode> --dry <alternative>
```

`run.sh` builds with `/usr/local/cuda-13.3` and `/usr/local/cuda-12.9` (`nvcc -O2 -std=c++17 -gencode arch=compute_103a,code=sm_103a`, under `ulimit -v 134217728`), writes `test.sass` and `sass-ops.txt` (each probe kernel's tensor, conversion and add instructions, and the audit line), and runs each mode in its own process under a 600-second `timeout`, into `$OUT/ptxas-<version>/<mode>.txt`. Each mode takes seconds of GPU time; the host's predictor and the layout search dominate.

## What it leaves out

NaN and infinite operands; F32-D overflow (C near the f32 maximum); mixed C/D types (`m16n8k8.f32.f16.f16.f16` and the like); `m16n8k32` with `.kind::f8f6f4` and the block-scaled forms; and the Volta quad-pair form `m8n8k4.col.row.f32.f16.f16.f32` (2 kernels), which this test does not include.
