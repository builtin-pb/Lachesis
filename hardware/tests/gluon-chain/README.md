# Gluon eight-MMA chain on the B300

From the repository root, select your allocated B300 and use a new output directory. The test attempts both the corpus cubin and the archived Part C under CUDA 13.3 and 13.4.

```sh
CUDA_VISIBLE_DEVICES=<allocated-B300> OUT=/path/to/new-output hardware/tests/gluon-chain/run.sh
OUT=/path/to/new-cpu-output hardware/tests/gluon-chain/run.sh --cpu-dry-run
```

`CUDA_ROOT_13_3` and `CUDA_ROOT_13_4` default to `/usr/local/cuda-13.3` and `/usr/local/cuda-13.4`. `CUDA_HOME` defaults to the 13.4 root for the driver headers and link stub. `ASSEMBLE_ONLY=1` builds both CUDA images and audits their SASS without a GPU. The CPU dry run needs Python 3 with binary16 `struct` support, a C++17 compiler and GNU `timeout`. It verifies the expectation hashes, compiles the host reader, compares the Lean outputs against the exact bounds, and checks the comparator with injected signed-zero, subnormal-flush, cancellation and overflow differences. `BUILD_TIMEOUT` and `RUN_TIMEOUT` default to 180 and 300 seconds.

## Recorded run

On November 29, 2026, about 16:10 EST, we ran from `<hw-outputs>/hw-gluon-chain-1129`, an export of `HWGLUON1` at `a31256474`, on GPU 2 of a node with eight NVIDIA B300 SXM6 AC (idle: 628 MiB, 0%). The export contained `hardware/tests/{gluon-chain,common,minitwins}`, the corpus PTX and the five other pinned files outside the probe. [Reference hashes](reference.json).

```sh
CUDA_HOME=/usr/local/cuda-13.3 CUDA_VISIBLE_DEVICES=2 OUT=$HOME/hw-gluon-chain-1129/out-run timeout 3600 bash hardware/tests/gluon-chain/run.sh
```

CUDA 13.3.73 completed the corpus and Part C. The reference and SASS checks passed. All 1,114,112 binary16 words over 272 launches matched, including one expected `0x7c00` in each of the two out-of-guard overflow-control launches. The 270 guarded launches had zero violations. Part C's self-check reported zero mismatches and its verdict was `PER_INSTRUCTION_TRUNCATION (MMA-Sim)`. CUDA 13.4 was absent, so that half did not run. [T1458](../../b300-2026-11-29/T1458/README.md).

## Corpus launch and inputs

`kernel.ptx` is the byte-for-byte copy of [the decoded corpus PTX](../../../kernels/in-scope/gluon-blocked-matmul.ptx). Both toolchains assemble it with `ptxas -O3 -arch=sm_103a`. The host builds the tensor maps from [the mini-twin witness](../minitwins/twin-specs.json) and passes their 128-byte contents by value. The launch has one CTA of 128 threads, a 1×1×1 cluster, `K=128` and 16,408 dynamic shared bytes. A and B are row-major binary16 in global memory, with B MN-major in shared. The three maps use 128B swizzle and 64×64 boxes. All output words start at `7e00` and are collected after device synchronization.

The 80 directed launches put their terms at the intersection of an active A row and an active B column. Each row below runs at `C[0,0]` and `C[17,35]`, covering two Tensor Memory lane quarters, both halves of the column range, and both packed conversion slots. Every other intersection is zero. A row notation `k:(a,b)` specifies binary16 bit patterns `A[i,k]` and `B[k,j]`.

| Case | Terms and placements | Lean output and what the row distinguishes |
| --- | --- | --- |
| `layout-k*` | `k:(3c00,4000)` at k=0, 16, 64, 127 | `4000` checks the map and store, each refill, and endpoints of the K range. |
| `minsub-*` | At the same four k, one operand `0001` or `8001` and the other `3c00`. Both operand orders and signs. | `0001` or `8001` checks retention through every remaining MMA and the final conversion. Flushing to either zero violates the guard's bound. |
| `subnormal-products` | `(03ff,03ff)` at every k | `0008` checks accumulation of products of two subnormal halves. Zero violates the bound. |
| `window25-k*` | `0:(7800,7800)`, `k:(f800,7800)`, `k+1:(5000,3c00)`, with k=16, 64, 112 | `5000` (32). A raw-exponent window of 24 bits gives zero. The three placements vary the number of MMAs carrying D and cross the refill at k=64 and 112. |
| `window26-k*` | Same pair with `k+1:(4c00,3c00)` | `0000`. A 26-bit window or exact accumulation retains 16 (`4c00`). |
| `cancel-only-*`, `survivor-*` | Run the large terms alone and each survivor alone at the corresponding k | `0000`, `5000`, or `4c00` checks exact cancellation and each survivor's input encoding, independently of their interaction. |
| `many-small-terms` | `0:(7800,7800)`, k=1…126 `(57ff,3c00)`, `127:(f800,7800)` | `71e4` (12,064). Serial FP32 toward-zero gives zero and violates the bound. Once-rounded exact accumulation gives `73df`. |
| `overflow-midpoint` | `0:(7800,7800)`, `112:(f800,7800)`, `113:(7bff,3c00)`, `114:(4c00,3c00)` | `7bff` (65,504). The exact sum is 65,520. An output of `7c00` violates the finite-output condition on this guarded launch. |
| `max-finite-control`, `overflow-control` | `113:(7bff,3c00)` alone, then with `114:(4c00,3c00)` | `7bff` and `7c00` calibrate conversion at the limit and at the tie. The latter has `input_ok=0`. |

There are 64 launches in each dense stratum. The normal stratum uses signed random fractions and per-k exponent ceilings in [−14, 15] whose sum is at most 6. The first A row and B column realize the ceilings, including both endpoints on each side. The subnormal stratum draws each operand word from signed nonzero subnormals with probability 3/4 and from normals with exponents −14 through 3 otherwise. The mirrored stratum places large signed normal products in k=0…15 and repeats them with A signs flipped at k=64…79 or 112…127, with bounded random terms in the other tiles. The base seed is `0xd150103a`, incremented once per stratum. [Generator](cases.py)

## Expected values and the bound

The Lean oracle reuses D15CHK1's `runMma`, `measured` and `hardware_test_predictions`. It evaluates eight actual `Lachesis.Numerics.dot` steps and the model's FP32-to-FP16 conversion at every cell. `elemNoOverflow_iff` equates that computation's finite result with the rung's per-cell guard. The archived `model.bin.xz` lets the GPU run use those words without Lean installed. `reference.json` pins the input stream, row index, expected words, and their kernel and Lean sources. To regenerate from the repository root on a machine with the Lachesis build wrapper:

```sh
(
  set -e
  work=$(mktemp -d)
  python3 -B hardware/tests/gluon-chain/cases.py "$work/inputs.bin"
  split -b 2097152 "$work/inputs.bin" "$work/ab."
  for ab in "$work"/ab.*; do
    (
      cd Lachesis
      env -u D5REMOTE_DIR <build>/d5build.sh --timeout=900 lean \
        --run ../hardware/tests/gluon-chain/Expect.lean "$ab" "-o=$work/c.${ab##*.}"
    )
  done
  cat "$work"/c.* > "$work/model.bin"
  python3 -B hardware/tests/gluon-chain/report.py seal "$work/model.bin"
)
```

Each compare uses exact integer sums of binary16 products, in units of 2⁻⁴⁸. `bound_units` gives the rung's bound as `bound_numerator × 2⁻⁸² + 40 × 2049 × 2⁻¹⁶⁰`. `beyond_bound_units` proves that the final positive term is smaller than the spacing between compared integer errors. The report counts `input_ok` over the whole launch, using the finiteness of every input and model output. `outside_bound` counts finite observations beyond the bound. `guarded_violations` counts those cells and nonfinite observed outputs on `input_ok=1` launches. [Lean oracle](Expect.lean)

## SASS and Part C

In each `*.audit`, verify the eight shared/shared one-CTA `UTCHMMA` sites, explicit `!UPT` at k=0 and `UPT` for the other seven, and instruction descriptor `0x04110010`. Four sites precede the refill loop and four are in it. The loop executes once at K=128. Follow the common Tensor Memory destination to the later `LDTM` and 16 `F2FP.F16.F32.PACK_AB` sites. `audit.py` matches the constant-descriptor lowering and records the PCs. If a toolchain changes the lowering, read the saved SASS and trace the descriptor, predicates, back edge and conversion before grading the arithmetic.

`group2-f8-chain.cu` is the archive's `session/tcgen05-group2-f8-chain/test.cu` (original SHA-256 `95e7c52589ab043d8793e356df16483116b73107b5991a34dc22e3332a871643`), with `--part-c` to skip Parts A and B. The archive's Part C initializes FP32 D and runs two back-to-back F16 MMAs at M=128, N=16, K=16+16. Its self-check must report zero mismatches. Its output gives actual FP32 values and counts for per-instruction truncation, per-instruction nearest rounding, and one fused window. Judge its `VERDICT_C` against all three counts. This experiment measures a second shape and a preloaded D.

## Read the output

| File | Contents |
| --- | --- |
| `rows.tsv`, `directed.tsv`, `launch.hpp`, `kernel.ptx` | Record order, directed cell bits grouped in 16-product MMA tiles, and the exact launch ABI and corpus PTX used. |
| `inputs.bin`, `model.bin`, `ptxas-*.actual.bin` | Raw little-endian row-major half words. Each input record is 32,768 bytes (A then B). Each C record is 8,192 bytes. Records are in `rows.tsv` order. |
| `metrics.tsv.gz` | Exact dot and bound numerator for every cell. |
| `ptxas-*.summary.tsv`, `ptxas-*.differences.tsv.gz`, `compare.results` | Per-launch counts and active bits, every bit discrepancy, finite out-of-bound cell and nonfinite word with its A row and B column bits grouped by MMA, and totals per toolchain. |
| `ptxas-*.cubin`, `*.sass`, `*.audit`, `*.versions`, `*.build`, `*.dump.log`, `*.launch.log` | Binaries, disassembly and audit, toolchain versions and diagnostics, GPU identity, and completed launch count. |
| `ptxas-*.part-c`, `ptxas-*.part-c.out.txt` | Archived probe executable and its self-check, FP32 rows and verdict. |
| `cpu.results`, `cpu-*.actual.bin`, `cpu-*.summary.tsv`, `cpu-*.differences.tsv.gz` | CPU-only file checks, comparison against the reference and the injected errors. |

Judge each toolchain after its SASS audit, all 272 completed launches, all exact controls, and zero unwritten cells. A reproducible bit difference in a directed diagnostic or dense cell under those controls refutes the D15 chain prediction for that input. The saved C words observe the full arithmetic path through conversion. Localizing the first differing MMA would require observing intermediate D values. A guarded violation refutes the published numeric guarantee for that input. For example, zero instead of `0001` on a least-subnormal launch violates the guarantee, while the `window26` discriminator can disagree with D15 within the bound. An expected infinity in the overflow calibration is part of its control. Full agreement supports the eight-MMA model on these measured inputs.
