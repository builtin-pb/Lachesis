# T1622 (B300) — `mma.sync` beyond the recorded paths: integer forms compute PTX's exact `.s32` sum, clamped or wrapped; `m16n8k8` f16/bf16 compute MMA-Sim's Blackwell function; `m8n8k4.f64` is an FMA chain in K order; the fp8 `m16n8k32` forms are two f16 `HMMA.16816` plus an add of C, which they compute exactly into F32 and F16 D, an f16 overflow of the first HMMA staying infinite (not MMA-Sim's single pass); ptxas 13.3.73 and 12.9.86

**Question.** The model gives `mma.sync` a result only on paths records measured (D15): `m16n8k16` f16/bf16 and `m16n8k8` tf32 with F32 D, and `m16n8k16` f16 with F16 D (T017, T020, T058, T212, T263, T298, T945). A corpus of Blackwell kernels also uses 32 other forms (counts of kernels in the [test README](../../tests/mma-sync-shapes/README.md)). For each of them, this record asks whether the fragments sit where PTX's figures put them, and what function each D cell computes.

**Result.** Both builds' outputs are byte-identical, mode for mode, in the first run and in the fp8 rerun ([outputs/](outputs/), [outputs/rerun-f8/](outputs/rerun-f8/)). Every form's fragment layout matches PTX's figures: every `LAYOUT` line reads `off=0` in its A, B and C trials (one-hot × labelled operands; the rule and lines are in the test README).

- **Integer forms** compute PTX's function: "The integer mma operation is performed with .s32 accumulators. The .satfinite qualifier indicates that on overflow, the accumulated value is limited to the range MIN_INT32.. MAX_INT32 … If .satfinite is not specified, the accumulated value is wrapped instead" (S:34294–34299). That is, D = C + Σ a_k·b_k exactly, clamped with `.satfinite`, wrapped without.
  - Forms: `m16n8k32.row.col.s32.{s8,u8}.{s8,u8}.s32[.satfinite]`, `m16n8k64.row.col.s32.{s4,u4}.{s4,u4}.s32[.satfinite]` (73,728 cells each), and `m8n8k16.row.col[.satfinite].s32.s8.s8.s32`, `m8n8k32.row.col[.satfinite].s32.s4.s4.s32` (36,864 each).
  - 0 of 1,327,104 cells were off (`VERDICT i8k32|i4k64|i8m8|i4m8 PASS`).
  - Rejected:
    - the other overflow rule: 552–8,333 cells per form;
    - clamping each partial sum in K order or reversed: 2,611–5,484 per form (8,146 and 8,333 for `u4.u4` and `u8.u8` without `.satfinite`);
    - reading A or B with the other signedness (for 4-bit types, the other sign extension): 32,019–73,728.
  - Not separable by construction: per-partial-sum clamping for `u8.u8` and `u4.u4` with `.satfinite` (0 cells; every product is non-negative). Clamping the product sum before adding C is identical by bound (|Σ| ≤ 2^19) and was not run.
- **`m16n8k8`** (`f32.f16.f16.f32`, `f16.f16.f16.f16`, `f32.bf16.bf16.f32`) computes MMA-Sim's `MMA` for Blackwell bit for bit: `MMA_T_FDPA`, F 25, one pass, e_zero −133 with RZ to f32 or −21 with RNE to f16.
  - 0 of 51,200, 51,328 and 51,200 cells off (`VERDICT f16k8 PASS`).
  - Rejected, per form (F32-D f16; F16-D f16; bf16):
    - F24: 19,237; 3,591; 9,987
    - F26: 15,675; 2,133; 8,562
    - exact sum with one rounding: 23,208; 3,258; 23,576
    - two K halves: 22,771; 21,299; 13,055
    - subnormal inputs as zero: 4,952; 8,911; 3
  - Thinly rejected: a subnormal's leading-bit exponent (7, 1, 1 cells); IEEE zero sign (1, 57, 1); for F16 D, an F32 sum then RN (4) and overflow to max-finite (2).
- **`m8n8k4.row.col.f64.f64.f64.f64`** is one `DMMA.8x8x4` and computes MMA-Sim's `MMA_FMA` (`arithmetic/fma.py:66-71`): d = fma(a₃, b₃, fma(a₂, b₂, fma(a₁, b₁, fma(a₀, b₀, c)))), IEEE nearest-even, C first and k ascending. That is PTX's "identical to that of .f64 precision fused multiply-add" (S:34280–34284).
  - 0 of 49,472 cells off (`VERDICT f64 PASS`).
  - The reversed chain (C first, then k = 3, 2, 1, 0) is off in 26,291: 6,004 random, 16,384 cancelling, 3,902 mixed-magnitude, and the `K-order` edge (hardware `0x3ff0000000000000`, the reversed chain 1 + 2^−52).
  - Rounded products with pairwise sums are off in 26,877, the exact sum with one rounding in 23,949, and rounded products added in sequence in 22,877.
- **The fp8 forms** `m16n8k32.row.col.{f32,f16}.{e4m3,e5m2}.{e4m3,e5m2}.{f32,f16}` have no FP8 instruction on `sm_103a`. In both builds:
  - each byte is converted to f16 (`F2FP.F16.E4M3/E5M2.UNPACK_B`);
  - `HMMA.16816` #1 runs with accumulator RZ on bytes 0–1 of every A and B register, i.e. k with k mod 4 ∈ {0, 1};
  - `HMMA.16816` #2 runs on bytes 2–3 (k mod 4 ∈ {2, 3}), accumulating on #1;
  - `FADD` (F32 D) or `HADD2` (F16 D) adds C ([sass-excerpts.txt](sass-excerpts.txt)).

  Against MMA-Sim's single pass over K 32 (`VERDICT f8 FAIL`), the F32-D forms are off in 26,332, 26,536, 26,817 and 25,362 of 51,200 cells, and the F16-D forms in 30,028, 28,512, 28,507 and 28,384 of 67,328 to 67,456.
  - **Into F32 D** the hardware computes exactly the compiled function, cell for cell: `as-compiled-two-f16-HMMA-then-add-C` is off in 0 cells of every campaign and edge for all four type pairs, both builds. The function, with K₁ = {k : k mod 4 ∈ {0,1}} and K₂ the rest:
    - H₁ = t_fdpa(products over K₁, C = +0);
    - H₂ = t_fdpa(products over K₂, C = H₁);
    - each t_fdpa is MMA-Sim's Blackwell f16 pass: a 25-bit window from the largest term's exponent, each term truncated, zero terms at −133, RZ to f32 with subnormals, operands read as their exact f16 conversions;
    - D = RN_f32(C + H₂), IEEE nearest-even.

    Each part is separated on the run's inputs. These counts are cells where a variant differs from the compiled function, hence from the hardware ([replay/variants.txt](replay/variants.txt)):
    - contiguous halves (k < 16 first): 14,676–16,675
    - even/odd halves: 14,554–16,586
    - F24 inside the HMMAs: 10,821–13,789; F26: 5,393–7,816
    - a nearest-even f32 intermediate: 19,578–22,340
    - C as the first HMMA's accumulator: 22,264–25,538
    - C added with RZ: 13,456–13,698

    The test's own alternatives are off in 25,361–44,477 cells per form: F24, F26, the exact sum, Ampere-style K halves, the subnormal readings, IEEE zero sign.
  - **Into F16 D** the hardware computes the compiled function too, cell for cell (the rerun). The same K₁ and K₂ and two passes, each t_fdpa rounding nearest-even to f16 with zero terms at −21, then D = RN_f16(C + H₂) (`HADD2`). When H₁ overflows f16, its infinity is carried: H₂ and D are that infinity, with H₁'s sign, whatever the second half and C (all finite here). In the rerun, `as-compiled-two-f16-HMMA-then-add-C`, which carries it, is off in 0 cells of every campaign and edge of all four forms, both builds (67,328 cells each with E4M3 A, 67,456 with E5M2 A; with the F32-D forms, 36 `differ=0` lines per build). Every other line of the rerun's `f8.txt` equals the first run's, and its `OFF`, `ARITH`, `ALT`, `EDGE`, `SEPARATION`, `LAYOUT` and `FORM_RESULT` lines equal the CPU replay's ([replay/f8-dry-as-compiled.txt](replay/f8-dry-as-compiled.txt)).
    - The carried infinity shows in `rand-full-range`, in the 756, 5,845, 5,754 and 7,064 cells (`e4m3.e4m3`, `e4m3.e5m2`, `e5m2.e4m3`, `e5m2.e5m2`) where reading an infinite H₁ as the finite 2^16 would differ ([replay/oldnew.txt](replay/oldnew.txt)). E.g. `hw=0xfc00` where MMA-Sim's single pass gives the finite `0x780d`: the K₁ half overflows negative, and the cell stays −infinity.
    - The first run's predictor read H₁ that way. It matched the hardware in every cell of `rand`, `cancel` and `edges`, and was off in exactly those `rand-full-range` cells ([outputs/ptxas-*/f8.txt](outputs/)).
    - The variants are rejected here too, counted against the compiled function ([replay/variants.txt](replay/variants.txt), `rand-full-range` given separately): contiguous halves 12,258–14,834 plus 3,602–4,561; even/odd 12,387–14,814 plus 3,561–4,448; C as first accumulator 24,342–24,615 plus 57–2,204. F24 and F26 inside the HMMAs differ in only 0–4 cells.

**Method** ([hardware/tests/mma-sync-shapes](../../tests/mma-sync-shapes/README.md), `run.sh`; source as run: sha256 `b0058b7c…` in [sha256.txt](sha256.txt)). Each form is a `probe<Op>` kernel with one `asm volatile` in the corpus's exact spelling. Lanes load A, B and C registers from global memory, one MMA per warp per trial, and D goes to memory pre-filled with `0xA5A5A5A5`. The host packs and unpacks fragments by PTX's figures, and compares every cell with the prediction and each alternative. Campaigns:
- float: `rand` (256 trials), `rand-full-range` (fp8 F16 D, 128), `cancel` (C minus the exact sum, 128) and designed edges;
- integer: `rand`, `near-limit` (C within K·max|a·b| of a bound), `partial-sum-order` (64 trials, one K half at each extreme);
- f64: `rand`, `cancel`, `mixed-magnitude` and five edges.

The random seed is fixed, so `./test <mode> --dry <alternative>` replays the run's inputs on the CPU. [replay/variants.cu](replay/variants.cu) and [replay/oldnew.cu](replay/oldnew.cu) (each includes `test.cu`) count the variants above on those inputs.

**Controls.**
- Each figure rule places every element exactly once (checked before each form's layout trials).
- D's memory is pre-filled, so an unwritten cell cannot pass.
- The F32-D `t_fdpa` port equals `mma-f8-pair`'s hardware-checked port (T324, T1576) in 80,000 of 80,000 random cells.
- For every float form, MMA-Sim's prediction and the alternatives were separated on the CPU before the run. The ones separable only in principle are listed under Caveats.

**SASS** ([sass-excerpts.txt](sass-excerpts.txt)). Both builds give the same per-kernel table, and `run.sh`'s audit passed (`sass_check=PASS (32 probe kernels, …; fp8 first HMMA on RZ)`):
- fp8: two `HMMA.16816.F32` or `.F16`, 12 `F2FP.F16.{E4M3,E5M2}.UNPACK_B` (8 for A's type, 4 for B's), then `FADD` ×4 or `HADD2` ×2;
- `m16n8k32` 8-bit: one `IMMA.16832.{S8,U8}.{S8,U8}`, `.SAT` with `.satfinite`;
- `m16n8k64` 4-bit: two `IMMA.16832` on widened operands, no `.SAT`, then a sign-checked add of C (`PLOP3` on the three sign bits, `SEL` of the bound) with `.satfinite`, or `IADD3` without;
- `m8n8k16`: one `IMMA.16816.S8.S8` (`.SAT` with `.satfinite`);
- `m8n8k32`: two `IMMA.16816.S8.S8` and the same add;
- `m16n8k8`: `HMMA.1688.F32`, `.F16`, `.F32.BF16`;
- f64: one `DMMA.8x8x4` (no `DFMA`).

The 4-bit `.satfinite` forms add the two halves first and C last, so their clamp is of the exact sum.

**Run.** First run: 2026-12-18, 19:08:02–19:09:05 EST, all seven modes. Rerun of `f8` with the corrected `test.cu` (sha256 `22c93dfa…`; binaries `rerun-f8/ptxas-*/test` in [sha256.txt](sha256.txt)): 19:18:20–19:18:38 EST, both builds. Both on our B300 node (B300 SXM6 AC, cc 10.3), through the agent board as backfill on one GPU. ptxas 13.3.73 and 12.9.86 (`nvcc -O2`, `sm_103a`). Outputs, the replay files, binaries and full SASS are hashed in [sha256.txt](sha256.txt); the binaries and SASS stay on the node. The corrected `test.cu` changes only host code, and its full SASS is byte-identical to the first run's under both ptxas.

**Caveats.**
- One machine, one warp per trial, one fixed seed.
- No NaN or infinite operands; no F32-D overflow; no mixed C/D types.
- The first run's `as-compiled` alternative for F16 D did not carry an infinite H₁ (its 756–7,064 `rand-full-range` cells off); the rerun's does.
- Not separated on these inputs:
  - whether HMMA reads a converted E4M3 subnormal at its f16 (leading-bit) exponent or E4M3's −6: the variant differs in 0 cells; the SASS converts first, so the f16 reading is the compiled one;
  - F24 and F26 inside the F16-D HMMAs (0–4 cells);
  - a subnormal's leading-bit exponent for fp8 F16 D with an E4M3 B (0 cells; impossible by construction, test README).
- The `m16n8k8` subnormal and zero-sign alternatives are rejected in only 1–57 cells.
- The fp8 result is ptxas's emulation as compiled by both available ptxas, not an FP8 tensor path; another ptxas could compile these forms differently.

Status: HW+ · B only · ptxas 13.3.73 and 12.9.86 · integer `mma.sync` (20 forms), `m16n8k8` f16/bf16 (3), `m8n8k4.f64`, and fp8 `m16n8k32` into F32 D (4) and F16 D (4) decided as above.
