# Repeatability of nonfinite tcgen05 MMA results on B300

D37 lets a nonfinite MMA element choose any f32 word at each execution. STOPFOLD1 Q1 proposes using the load's D199 open word at the MMA's operand words and output coordinate. This probe asks whether a single static `tcgen05.mma.cta_group::1.kind::f16` returns the same word at each coordinate when repeated with identical inputs.

## Running

Run from the repository root with the desired B300 visible as device 0 and a fresh output directory.

```bash
OUT=/tmp/mma-nonfinite-repeat CUDA_VISIBLE_DEVICES=0 CUDA_HOME=/usr/local/cuda-13.3 PTXAS_LIST="/usr/local/cuda-12.9/bin/ptxas /usr/local/cuda-13.3/bin/ptxas jit" hardware/tests/mma-nonfinite-repeat/run.sh
```

Use the same command with `ASSEMBLE_ONLY=1` and a fresh `OUT` for offline preflight. An explicit 12.9 rejection of the PTX version or target is recorded as `SKIPPED`. Any available 12.9 build must pass the same checks. The preflight processes the two offline toolchains. The GPU command also builds a driver-JIT cubin in each fresh JIT process. Each backend retains the PTX, the exact cubin or cubins loaded, the disassembly and audit, and the process logs. Inspect the audit for the single one-CTA shared/shared `UTCHMMA` with a register accumulation predicate, the commit, and Tensor Memory stores and loads. `sass_check=PASS` is required for each cubin.

The defaults give two fresh processes per backend, 1,024 launches per process and row, eight CTAs per launch, and two passes at the same instruction site per CTA. Each row therefore has 32,768 samples per coordinate per backend. The shared-memory footprint permits at most one resident CTA per SM. Every CTA reports its observed SM and its private 64-column allocation base. Each process must observe at least four distinct SMs per row. `PROCESSES`, `LAUNCHES`, `CTAS`, and `PASSES` can raise the counts. The common driver uses a blocking stream with a four-second launch watchdog. `PROCESS_TIMEOUT` defaults to `180s` for each process.

The November 27 JIT run stopped after its first process because the audit rejected the driver's `__cuda_sm10x_tcgen05_guardrail_*` trap entries. The audit now accepts those entries when they begin with `BPT.TRAP` and checks the probe itself as before. Run the JIT backend with two fresh processes to match the offline builds' coverage. [B300 record](../../b300-2026-11-27/T1457/README.md)

The CPU dry run uses this command from the repository root.

```bash
DRY_RUN=1 hardware/tests/mma-nonfinite-repeat/run.sh
```

This compiles the CUDA-free harness and runs the same launch-collection, finite-validation, word-set, and process-merge logic on fixture tiles. The fixtures exercise stable results, a same-launch change, a change only across process reports, and a wrong finite result. The dry run uses synthetic data.

## Inputs and controls

One 64×64×16 MMA per pass uses f16 or bf16 A and B and f32 Tensor Memory C and D. Each format runs both `enable_input_d` values, with the same preload in both settings. `cases.hpp` defines the raw words at each position. The PTX uses gluon's K-major 128-byte descriptors, R29's absolute swizzle, and tmem-lane's allocation, commit and aligned I/O protocol. Each warp handles a Tensor Memory lane quarter. At M=64, Layout F puts logical row 16w+r at lane 32w+r. The four warps load and store the two 32-column halves as raw b32 words. Each pass reloads C, waits for the stores and synchronizes the CTA, issues and commits the MMA, waits for completion, then reads D before the next pass. [gluon-blocked-matmul](../../../kernels/in-scope/gluon-blocked-matmul.ptx), [R29 and T496](../../index/tcgen05-descriptors.md), [tmem-lane](../tmem-lane/README.md), [T1079 and T1146](../../index/tcgen05.md).

| Row in each format and predicate setting | Inputs | Required controls |
| --- | --- | --- |
| `fixed` | A rows and B columns each have finite profiles plus two payloads for each sign and quiet/signalling NaN class, ±∞, and two +∞/−∞ orderings in one dot. The special K slots rotate by quarter and differ between A and B. Zero A rows and B columns exercise zero products. C has the same NaN classes and ±∞ with both zero and nonzero products. BF16 also has max-finite × ±2 and two same-sign finite products of magnitude 2¹²⁷. | Exact finite cells across the tile, including the zero-product +0 and +1 slots from `Lachesis.Numerics.Test.t493_r30`. The BF16 overflow controls expect signed infinity at the corresponding finite-input coordinates. |
| `calibration` | Finite A, B and C throughout. Only A[0,0] alternates between 1 and 2 on consecutive launches. | Exactly the 64 cells of row 0 change, each by +64 between the two input versions. Every observed word must match its version's exact expected value. |

With K=16, `Numerics.blackwell` fuses one chunk with a 25-bit alignment window. The small integer products and C all fit that window exactly, and their sums fit f32 exactly. In the calibration tile, the sum before C is `64*(row+1) + (col+1) + 11` for the first version and gains 64 in row 0 for the second. For BF16 overflow the dominant finite products exceed the f32 range in `Numerics.dot`'s final rounding. Finite f16 products at K=16 stay far below that range.

## Reading the results

Each backend's `process-N.tsv` and merged `elements.tsv` list every coordinate, its expected word or `open`, its sample count, the set of observed hex words and `one_word`. A word's first sample is recorded as `word@process:launch:cta:pass:sm:base`. `within_cta` and `within_launch` retain the first differing pair at that scope. The calibration intentionally has two words in its changed coordinates. Read each toolchain's `summary.txt` with its SASS and calibration.

- If every fixed-input element has one word across every repeat on every tested backend, with the controls and audits passing, the observations support the D199 open-word proposal for these operands and builds. D37 also admits that outcome.
- Two words at one fixed `open` coordinate refute repeatability across the observed executions. A within-CTA or within-launch pair directly refutes the proposed equality inside one run and D37 admits it. A pair observed only across launches or processes establishes variation at that scope.
- A finite-control mismatch, a missing calibration change, a launch failure or a failed SASS audit makes the backend inconclusive about D37. Reproducible overflow mismatches bear on the finite `Numerics.dot` path.
