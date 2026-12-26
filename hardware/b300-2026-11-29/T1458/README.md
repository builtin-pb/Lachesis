# T1458 (gluon-chain, B300) — eight chained MMAs agree with D15

Does D15's measured `tcgen05.mma` function compose across the eight MMAs in `gluon-blocked-matmul` and predict its final binary16 words? The probe launches the decoded corpus PTX on directed and dense inputs. Part C of the archived `tcgen05-group2-f8-chain` probe observes FP32 output from two chained MMAs with a preloaded accumulator to distinguish per-instruction truncation, per-instruction nearest rounding and a fused window. [D15](../../../Lachesis/Model/Numerics.lean#L19) · [Corpus MMAs](../../../kernels/in-scope/gluon-blocked-matmul.ptx#L138) · [Probe](../../tests/gluon-chain/README.md).

## Run

November 29, 2026, about 16:10 EST, by us, on GPU 2 of a node with eight NVIDIA B300 SXM6 AC (idle: 628 MiB, 0%). The run used CUDA 13.3 (ptxas and nvcc 13.3.73, driver API 13040). CUDA 13.4 was absent, so its corpus and Part C builds did not run. [Versions](out-run/ptxas-13.3.versions) · [Launch log](out-run/ptxas-13.3.launch.log) · [13.4 corpus diagnostic](out-run/ptxas-13.4.build) · [13.4 Part C diagnostic](out-run/ptxas-13.4.part-c.build).

The working directory was `<hw-outputs>/hw-gluon-chain-1129`, an export of `HWGLUON1` at `a31256474` containing `hardware/tests/{gluon-chain,common,minitwins}`, `kernels/in-scope/gluon-blocked-matmul.ptx` and the five other pinned files outside the probe (`Lachesis/lake-manifest.json`, `Lachesis/lean-toolchain`, `Lachesis/Model/Numerics.lean`, `Lachesis/Proofs/Spec.lean` and `Lachesis/Proofs/Kernels/GluonBlockedMatmul/Spec.lean`). [Reference hashes](../../tests/gluon-chain/reference.json).

```sh
cd <hw-outputs>/hw-gluon-chain-1129
CUDA_HOME=/usr/local/cuda-13.3 CUDA_VISIBLE_DEVICES=2 OUT=$HOME/hw-gluon-chain-1129/out-run timeout 3600 bash hardware/tests/gluon-chain/run.sh
```

The corpus launch used one CTA of 128 threads, a 1×1×1 cluster, M = N = 64, K = 128, 16,408 dynamic shared bytes, 128-byte swizzle and an MN-major B tile in shared memory. The cubin assembled with `ptxas -O3 -arch=sm_103a` uses eight shared/shared one-CTA `UTCHMMA` sites with instruction descriptor `0x04110010`. The first disables input D and the next seven accumulate into the same Tensor Memory destination. At this K the four refill sites execute once after the four opening sites. The audit finds the refill back edge, the later Tensor Memory load and 16 packed FP32-to-FP16 conversion sites. [SASS](out-run/ptxas-13.3.sass) · [Audit](out-run/ptxas-13.3.audit).

## Rows and results

The reference evaluates eight Lean `Numerics.dot` steps and the final FP32-to-FP16 conversion per cell. The comparator checks the binary16 words and, on guarded launches, checks observed outputs against the exact dot and the rung's error bound. [Lean reference](../../tests/gluon-chain/Expect.lean) · [Row index](out-run/rows.tsv) · [Directed operands by MMA](out-run/directed.tsv) · [Per-launch summary](out-run/ptxas-13.3.summary.tsv).

| Inputs | Launches | In guard | Bit differences |
| --- | ---: | ---: | ---: |
| Directed cases, at each of `C[0,0]` and `C[17,35]` | 80 | 78 | 0 |
| Dense signed normals | 64 | 64 | 0 |
| Dense subnormal-heavy | 64 | 64 | 0 |
| Dense mirrored cancellation | 64 | 64 | 0 |
| **Total** | **272** | **270** | **0** |

```text
reference_check=PASS launches=272 cells=1114112
ptxas-13.3 result=MATCH input_ok=270/272 bit_differences=0 outside_bound=0 guarded_violations=0 observed_nonfinite=2 unwritten=0 failed_controls=0
sass_check=PASS
```

The two out-of-guard launches were records 39 and 79, `overflow-control-i0-j0` and `overflow-control-i17-j35`. Each used finite inputs with a single active dot of 65,520 (65,504 + 16), exactly at the binary16 overflow midpoint. At the active coordinate both Lean and the GPU returned positive infinity (`0x7c00`), with zero at all other coordinates in each launch. These were the only nonfinite outputs. The separate guarded `overflow-midpoint` rows use large cancelling terms to reach the same exact dot and returned `0x7bff` at each active coordinate in both Lean and the GPU. [Flagged cells and operand bits](out-run/ptxas-13.3.differences.tsv.gz) · [Comparison totals](out-run/compare.results).

Part C ran two back-to-back `tcgen05.mma.cta_group::1.kind::f16` instructions at M = 128, N = 16, K = 16 + 16. It reported `selfcheck chain variant=0 mismatches=0` and `VERDICT_C PER_INSTRUCTION_TRUNCATION (MMA-Sim)`. Of 128 FP32 rows, 0 differed from per-instruction truncation, 72 from per-instruction nearest rounding and 28 from one fused window. [Part C output](out-run/ptxas-13.3.part-c.out.txt).

## Scope

Part C distinguishes per-instruction truncation for its tested two-MMA shape and preloaded accumulator. The corpus run shows exact final-word agreement for the eight-MMA chain at Gluon's layout on all 272 tested inputs, with no violations of the error bound on the 270 guarded launches. The directed rows check the 25-bit window against 24 and 26 bits at several stages, including across the refill. The corpus only reads D after the chain and then converts it to binary16. Intermediate accumulator words, other shapes and devices, and CUDA 13.4 remain unmeasured by this corpus run.

## Saved-data recheck

Run from the repository root with Bash and the original binary output in the archived run directory. The probe regenerates the inputs and reference, then compares the captured GPU words. The SASS audit only needs the saved listing in this record.

```bash
set -euo pipefail
record=hardware/b300-2026-11-29/T1458
probe=hardware/tests/gluon-chain
raw="$HOME/.lachesis/hwresults/1129/gluon-chain/out-run"
work=$(mktemp -d)
timeout 180 python3 -B "$probe/report.py" prepare "$work"
cp "$raw/ptxas-13.3.actual.bin" "$work/"
timeout 180 python3 -B "$probe/report.py" compare "$work" ptxas-13.3 | cmp - "$record/out-run/compare.results"
cmp "$work/ptxas-13.3.summary.tsv" "$record/out-run/ptxas-13.3.summary.tsv"
cmp <(gzip -dc "$work/ptxas-13.3.differences.tsv.gz") <(gzip -dc "$record/out-run/ptxas-13.3.differences.tsv.gz")
timeout 180 python3 -B "$probe/audit.py" "$record/out-run/ptxas-13.3.sass" | cmp - "$record/out-run/ptxas-13.3.audit"
```

## Files

- [Run log](run.log), with the run directory written using `$HOME`, and the small result files linked above.
- [SHA-256 hashes](sha256.txt) of the omitted raw inputs, reference words, observed words, metrics and binaries, relative to the original `out-run/` directory.
