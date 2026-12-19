# T1620 (B300) — `tcgen05.mma.kind::tf32` computes MMA-Sim's `TCGen05MMA` tf32 function bit for bit. This holds for one CTA at M 64 and 128 and paired at M 128 and 256, with A in shared memory or in Tensor Memory. The paired MMA and the MMA with A in Tensor Memory equal the one-CTA MMA with A in shared memory. A in Tensor Memory is read as row r at D's lane for row r and element k at column a + k. `.kind::i8` does not exist on the B300. ptxas 13.3.73 and 12.9.86

**Question.** No record runs `tcgen05.mma.kind::tf32`, so the model gives it no result (D15). A corpus of Blackwell kernels issues it:

- one CTA with A in shared memory (CUTLASS);
- one CTA with A in Tensor Memory: `tcgen05.mma.cta_group::1.kind::tf32 [d], [a], bdesc, idesc, {mask…}, p` (DeepGEMM, vLLM, CUTLASS);
- paired, `.cta_group::2`.

The model reads an A in Tensor Memory only for `kind::f16` at M 128 (D135). It places row r at lane r, with the row's 256 bits in 8 consecutive 32-bit columns (`Env.mmaReads`, `Env.span`). This record asks four things:

- whether the arithmetic is MMA-Sim's `TCGen05MMA` for `kind::tf32` (microsoft/MMA-Sim 44b3ac0, `nv_ptx/sim.py:157-168`). That function drops each operand's low 13 bits (`truncate_fp32_to_tf32`, `helper.py:41-45`), takes one window of F 25 over all 8 products and C (`L_max` 32 / 4), puts zero terms at −133 and rounds toward zero to f32;
- whether the paired MMA equals the one-CTA MMA;
- whether D lies where T324 and T1544 place it;
- where an A in Tensor Memory is read.

A corpus also blocks on `.kind::i8`, one CTA and paired; the last section of the Result is about it.

**Result.** All 13 modes give `VERDICT … PASS` under each build, each process exiting 0. The two builds' outputs are identical line for line, except the runtime version in the `device` line. The outputs are in [outputs/ptxas-13.3.73/](outputs/ptxas-13.3.73/) and [outputs/ptxas-12.9.86/](outputs/ptxas-12.9.86/).

*Arithmetic.* Each count below is the number of cells that differ from the hardware. The counts are the same under both builds.

- `port` is MMA-Sim's function (signed-zero-only differences: 0 everywhere).
- `ref` is the one-CTA M 128 MMA with A in shared memory, run in the same trial on the same A, B and C.
- `outside` counts writes outside D's map.
- The six alternatives are: F 24; F 26; the exact sum rounded once toward zero; the low 13 bits kept (`notrunc`); round-to-nearest-even to tf32 instead of truncation (`rn`); two chunks of 4 products, the first chunk's result the second's C (`chunk4`).
- `C kept` is MMA-Sim's function computed with C, in modes with the input D disabled.

| mode | form, idesc | cells | port | ref | outside | F24 | F26 | exact | notrunc | rn | chunk4 | C kept |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `tf32-ref-m128` | one CTA M 128 N 128, `0x08200910` | 1,081,344 | 0 | — | 0 | 264,832 | 233,624 | 524,475 | 443,497 | 433,471 | 271,937 | |
| `tf32-ref-m128-noacc` | same, input D disabled | 1,081,344 | 0 | — | 0 | 214,059 | 166,076 | 411,312 | 529,048 | 518,219 | 221,519 | 438,528 |
| `tf32-m64n64` | one CTA M 64 N 64, `0x04100910` | 270,336 | 0 | 0 | 0 | 65,637 | 57,717 | 130,780 | 111,019 | 108,323 | 66,965 | |
| `tf32-tmem-m128` | one CTA M 128 N 128, A in Tensor Memory | 1,081,344 | 0 | 0 | 0 | 264,832 | 233,624 | 524,475 | 443,497 | 433,471 | 271,937 | |
| `tf32-tmem-m128-noacc` | same, input D disabled | 1,081,344 | 0 | 0 | 0 | 214,059 | 166,076 | 411,312 | 529,048 | 518,219 | 221,519 | 438,528 |
| `tf32-tmem-m64n32` | one CTA M 64 N 32, `0x04080910`, A in Tensor Memory | 135,168 | 0 | 0 | 0 | 32,832 | 29,029 | 65,465 | 55,434 | 54,126 | 33,378 | |
| `tf32-m256` | paired M 256 N 128, `0x10200910`, rank 0 issues | 2,162,688 | 0 | 0 | 0 | 532,202 | 469,087 | 1,051,976 | 888,820 | 869,219 | 545,387 | |
| `tf32-m256-noacc` | same, input D disabled | 2,162,688 | 0 | 0 | 0 | 430,716 | 333,942 | 825,759 | 1,061,446 | 1,039,858 | 446,404 | 879,549 |
| `tf32-m256-odd` | same, rank 1 issues, D at column 128 | 2,162,688 | 0 | 0 | 0 | 532,202 | 469,087 | 1,051,976 | 888,820 | 869,219 | 545,387 | |
| `tf32-m128` | paired M 128 N 128, `0x08200910` | 1,081,344 | 0 | 0 | 0 | 264,832 | 233,624 | 524,475 | 443,497 | 433,471 | 271,937 | |
| `tf32-m128-noacc` | same, input D disabled | 1,081,344 | 0 | 0 | 0 | 214,059 | 166,076 | 411,312 | 529,048 | 518,219 | 221,519 | 438,528 |
| `tf32-m128n64` | paired M 128 N 64, `0x08100910` | 540,672 | 0 | 0 | 0 | 133,010 | 117,401 | 262,667 | 221,871 | 217,259 | 136,352 | |

That is 13,922,304 cells per build, none off MMA-Sim's function, none off the one-CTA reference, and no write outside D.

The fixed vectors each separate their alternatives in every cell they cover, for example in `tf32-m256`, 196,608 cells each:

- kind 0 (`256·256 − 256·256 + 2^-18`, C 1): exact.
- kind 1 (`… + 2^-9`): F24.
- kind 2 (`… + 2^-10`): F26 and exact.
- kind 3 (`… + 2^-11` in slot 4): chunk4 and exact.
- kind 4 (A `0x3F801001`): notrunc and rn.

The random kinds cover operands over every finite f32, subnormal operands (those below 2^-136 become zero as tf32), C up to 2^60, cancelling C and signed-zero operands. They gave 0 cells off as well.

In the `tmem` modes the raw f32 words of A, low bits included, sit in Tensor Memory. The low 13 bits are dropped there too: `notrunc` misses 443,497 cells and `port` none.

The three idescs `0x04100910`, `0x04080910` and `0x08100910` are those of the corpus kernels `6603f16392157fa2` (CUTLASS, one CTA), `51949ed06cce3a6a` (DeepGEMM `sm100_tf32_hc_prenorm_gemm_impl`, A in Tensor Memory) and `e257f79683c8a418` (CUTLASS, paired). Each is a constant at every MMA of its kernel.

*Placement.* Every labelled phase passes. The labels make `D[i][j] = i + 256·j` exactly.

- **One CTA, M 128:** lane `L`, column `n` holds `D[L][n]`, as T324 found.
- **Paired, M 256, either rank issuing:** CTA `c` lane `L` holds `D[128c + L][n]`, all 32,768 cells.
- **Paired, M 128 (N 128 and N 64):** CTA `c` lane `m + 64h` column `n` holds `D[64c + m][n + h·N/2]`, all 16,384 and 8,192 cells.
- **Supply, paired:** each CTA's A rows come only from its own shared memory, for example 16,384 cells from its own half and 0 from the other at M 256. The B columns are half from each CTA. This is [T1544](../../b300-2026-10-17/T1544/README.md)'s placement and supply.
- **One CTA, M 64:** lane `32q + r` (`r < 16`) holds `D[16q + r][n]`, all 4,096 (N 64) and 2,048 (N 32) cells. The M 128 map matches only 1,024 of 4,096. This is the model's `dRow` (T1146).

*A in Tensor Memory.* Every lane `L` of columns 128–255 held the label `(128 + L)·2^(col − 192)`. B's column `j` was 1 at element `j % 8` and 0 elsewhere, with accumulation off, so each `D[i][j]` names the Tensor Memory cell read as A's row `i`, element `j % 8`. A's address was lane 0, column 192.

- **M 128:** all 16,384 cells were read from lane `i`, column `192 + j%8` (`AOFFSET lane+0 col+0 cells=16384`), in both `tmem-m128` modes and both builds. The 128 `AMAP` lines (rows `16t` and `16t + 15`, k 0–7) all read lane `i`, column `192 + k`, for example `AMAP i=15 k=1 lane=15 col=193`.
- **M 64 (N 32):** all 2,048 cells were read from lane `32·(i/16) + i%16`. The `AMAP` lines read `i=16 → lane=32`, `i=31 → 47`, `i=32 → 64`, `i=47 → 79`, `i=48 → 96` and `i=63 → 111`, all at column `192 + k`. This is Layout F's lane for D's row `i` (one lane alignment for A and D, S:42949–42952).

So tf32 element `k` of A's row `r` lies at D's lane for row `r`, column `a + k`: the model's `kind::f16` reading (8 32-bit columns a row), with 32-bit elements.

*`.kind::i8` cannot be measured on the B300.* Both ptxas versions refuse it for `sm_103a` and for `sm_103f`, and assemble it for `sm_100a` (to `UTCIMMA`). The full output is [outputs/i8-ptxas.txt](outputs/i8-ptxas.txt):

```
ptxas /tmp/…_i8.ptx, line 35; error   : Feature '.kind::i8' not supported on .target 'sm_103a'
ptxas fatal   : Ptx assembly aborted due to errors
```

PTX agrees. `tcgen05.mma` is given on the family-specific targets "except .kind::i8", and "Qualifier .kind::i8 is supported on following architectures: sm_100a, sm_101a (Renamed to sm_110a …), sm_110a" (S:44292–44306). The arch-specific `sm_100a` cubin does not load on an sm_103 device. Both i8 corpus kernels target `sm_100a`:

- `429e255c68b2219d`, idesc `0x082084a0`: S32 D, S8·S8, A MN-major, M 128 N 128, no saturation;
- `bc919c696a572dcf`, idesc `0x084004a0`: paired, M 128 N 256.

Measuring them needs an sm_100 machine (a B200).

**Method** ([hardware/tests/mma-f8-pair](../../tests/mma-f8-pair/README.md), its `kind::tf32` section). The source is `test.cu` and `run.sh` at the sha256 in [sha256.txt](sha256.txt). It is the working copy, last modified 18:53, before the 19:03 build. `probe<G, KD>` is T324's and T1571's harness. Each mode:

1. copies a host-built shared image (K-major, no swizzle, 16-byte granules of four tf32 elements, LBO 128, SBO 256);
2. fills 256 Tensor Memory columns from a host image: C in D's cells, A for `tmem` modes, the sentinel `0xDEADBEEF` elsewhere;
3. issues one MMA in the production form (an all-zero disable-output-lane mask), commits, waits at most 100 ms, and reads back every lane and column.

Unsupplied shared words are the decoy `0x3F3F3F3F`. Each mode's random phase runs 66 trials over 11 kinds of operands and C, each trial on 16,384 or 32,768 cells (M × N). Every trial runs the one-CTA M 128 reference and the mode's question MMA on the same data. The `-noacc` modes leave C in Tensor Memory and predict with C = +0. The f8 control `ref-m128` repeats T324's E4M3 measurement in this harness: 1,048,576 cells, 0 off `t_fdpa`, F24 255,361, F26 207,036, exact 528,289.

**Controls.**

- Every labelled phase's calibration fired: LBO and SBO swapped, 0 cells placed, in every mode.
- Each alternative map missed: the other M's map, B whole and A whole in each CTA, and the M 128 map at M 64.
- The A-label calibration fired: with A's address at column 224, 0 of 16,384 (and 0 of 2,048) cells matched, and all were read at `col+32`.
- Every alternative arithmetic, and with the input D disabled the port with C, mismatched in at least 29,029 cells per mode.
- Before the run, a host harness that took the port as the hardware found each fixed kind separating its alternatives in every cell. An exact `Fraction` port of `t_fdpa` agreed with the C++ port, the exact-sum alternative and the chunk alternative on 2,959 cells.

**SASS** ([sass-excerpts.txt](sass-excerpts.txt)). `run.sh`'s audit gives `sass_check=PASS` under both builds. Each instantiation holds exactly one MMA and one commit, and no other form:

- `probe<1,0>`: `UTCQMMA`;
- `probe<2,0>`: `UTCQMMA.2CTA` and `UTCBAR.2CTA.MULTICAST`;
- `probe<1,1>`: `UTCHMMA gdesc, gdesc`;
- `probe<2,1>`: `UTCHMMA.2CTA`;
- `probe<1,2>`: `UTCHMMA tmem[A], gdesc` (A from Tensor Memory).

Under 13.3.73 the f8 probes are T1571's instruction for instruction; only the kernel parameters' constant-bank offsets move.

**Run.** 2026-12-18, 19:04:04–19:06:15 EST, on our B300 node (NVIDIA B300 SXM6 AC, cc 10.3, driver 13050). The run went through the agent board as backfill on one GPU. The pair ran on SMs 142 and 143. The builds were ptxas 13.3.73 and 12.9.86 (`nvcc -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a`), built by `ASSEMBLE_ONLY=1 run.sh`, then run one mode per process under `timeout 180`. [sha256.txt](sha256.txt) hashes the outputs, the binaries, the full SASS and the source; the binaries and SASS stay on the node.

**Caveats.**

- One machine.
- K-major, unswizzled shared layouts only.
- A in Tensor Memory only at lane 0, column 192, on one CTA. The model's paired form with A in Tensor Memory (M 256) and M 64's lane alignment 16 are untried.
- No NaN or infinite operands (D37).
- Modes of one shape see the same pseudo-random data, so their alternative counts repeat; they are not independent samples.
- The A-label phase decodes reads from columns 128–255 only. A read elsewhere would have shown as junk or as the sentinel; there was none.

Status: HW+ · B only · ptxas 13.3.73 and 12.9.86 · `kind::tf32` arithmetic (one CTA and paired), its D placement, and A's Tensor Memory layout; extends T324 and [T1571](../../b300-2026-12-17/T1571/README.md) to `kind::tf32`. `.kind::i8` is not on the B300 (sm_100a and sm_110a only).
