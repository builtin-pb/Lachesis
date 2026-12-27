# DeepSeek-V3 routing on B300

The [driver](router_check.cpp) compares each edited build to the same unmodified nvcc 13.3.73 build on a shared B300. Each case launches the real grid sizes with programmatic stream serialization. One case is a pair of launches. For 7 token counts × 5 tile widths × 2 formats × 3 patterns the driver checks both builds separately. It checks expected answers, allowing different legal ticket orders. The mutations check that the oracle detects bad data. No overlap of the two grids is required or measured.

## Explicit write-back stores

[Record](run-me-results.txt), exit 0, December 26. All 420 pairs passed and all mutation controls were rejected. With eight rows and BF16 input a typical cluster took 3.02 µs plain, 3.10 µs edited. With 32 rows the pair was 3.35 and 3.47 µs. With 256 it was 3.27 and 3.35 µs. The FP32 line at 32 has an 8.681 µs outlier. The direction repeats across the other timings. The producer images match byte for byte. Only the cluster changed. The explicit write-back cache operator makes ptxas use STG.E.STRONG.SM and changes unrolling. These measurements isolate neither effect separately.

## Two ways to drop the cache modifier

The second comparison used the same executable and fresh runs on shared GPUs. Each exited 0 after all 420 launch pairs passed and the mutations failed. Compare each variant to its own paired plain times. GPU and background work differ between records.

- [base](run-me-results2-base.txt), GPU 4. Four annotations on global bases preserve ordinary C++ stores. The compiler emits STG.E, with 45 registers as in plain. With eight BF16 rows a typical pair took 3.01 and 3.04 µs. At 32 it was 3.355 and 3.369 µs, at 256 about 3.274 and 3.283 µs. The FP32 row at 256 includes a 3.799 µs plain outlier. This is the build in the claim.
- [ordinary](run-me-results2-ordinary.txt), GPU 3. Explicit global stores, no cache modifier. The cluster cubin compares byte-identical to taking the write-back PTX, replacing every `st.global.wb.` by `st.global.` and assembling again. That changes STG.E.STRONG.SM to STG.E, retaining 40 registers and 1664 static instruction lines. Nearly the same penalty remains, about 2–3.4%. Removing the modifier alone did not recover the cost. The choice of how to express the stores to nvcc mattered here.

The table gives the median of the four paired increases, 100 × (edited / plain − 1), in percent. T = 8 throughout. The format names identify the packed inputs to a single common cluster image per variant.

| Input | Rows | Write-back | Ordinary | Base |
|---|---:|---:|---:|---:|
| FP32 | 8 | 2.74 | 2.77 | 1.22 |
| FP32 | 32 | 3.51 | 3.28 | 0.61 |
| FP32 | 256 | 1.86 | 2.10 | 0.34 |
| BF16 | 8 | 2.89 | 2.65 | 1.01 |
| BF16 | 32 | 3.43 | 3.41 | 0.42 |
| BF16 | 256 | 2.43 | 1.90 | 0.24 |

## Reproduction

Use the [build instructions](../../../Lachesis/Kernels/DeepSeekRouter/host.md) from a fresh tree for each row, substituting the patch below and skipping the final PTX comparison for the two alternate edits. Check the six cubins with `sha256sum -c FILE` in their directory.

| Variant | Source patch | FILE |
|---|---|---|
| write-back | [stores.patch](stores.patch) | [cubins.sha256](cubins.sha256) |
| base | [edits.patch](../../../Lachesis/Kernels/DeepSeekRouter/edits.patch) | [base.sha256](base.sha256) |
| ordinary | [ordinary.patch](ordinary.patch) | [ordinary.sha256](ordinary.sha256) |

To compile and run there, with the driver beside them and a single booked B300 visible, use

```sh
g++ -std=c++17 -O2 -Wall -Wextra -I/usr/local/cuda-13.3/include router_check.cpp -L/usr/local/cuda-13.3/lib64/stubs -lcuda -o router_check
timeout 180 nice -n 19 ./router_check
```

- Pattern 0 ties at zero. Pattern 1 is the rounded group boundary of choice.md. Both should take experts 0–7. Pattern 2 has eight equal high logits distributed over four groups per row. On this machine equal arguments are expected to get equal sigmoid bits. The expected weights in all three cases are 0.125 for BF16 input or 0.3125 for FP32 input. The CPU reconstructs every occupied expert's rows and checks both totals, tile metadata, uniqueness, inverse, padding, weights, scratch and untouched slack. It allows different ticket orders.
- Negative controls must **fail the output check**. The driver independently mutates a packed weight, a packed ID, a separate weight, a limit, a batch, a token, slack, totals, scratch, a place and available padding. It also duplicates a place. A missed mutation gives ERROR and invalidates the harness.
- PASS 420 means all comparisons and controls held on these data. The six timing lines give four alternating pairs of plain and edited cluster times in microseconds at T = 8 on pattern 2 (500 launches per time, ten warmups, same stream, immutable packed input). Compare each pair for a repeatable cost. Queue pressure and host submission can dominate. No result measures a wheel or proves a universal property.
- MISMATCH identifies the first failing case. A shared failure calls for checking the ABI, oracle, approximation and host assumptions first. An edited-only failure is evidence against the edit. A plain-only failure calls for a repeat and isolation. A CUDA ERROR identifies a setup or execution failure. A timeout leaves progress unresolved. None by itself establishes a PTX fault.
