# Sparse prefill on B300

[All 66 comparisons](../../../hardware/b300-2026-12-27/sparse-attention/run-me-results.txt) matched byte for byte across BF16 output, maximum and log-sum-exp (3,258,147,840 bytes including padding). All 66 controls changed all three arrays only for token zero. Against a double-precision CPU reference on 210 token/head pairs, peak absolute errors were 0.00100346299, 9.49074458×10⁻⁷ and 8.33357642×10⁻⁷ respectively.

[The host](compare.cu) used the same buffers and FlashMLA parameter blocks for both texts. CUDA 13.3 nvcc built FlashMLA b18ed7442d for sm_100f. nvPTXCompiler assembled its untouched output and [kernel.ptx](kernel.ptx) for sm_103a.

Random cases used 1, 2, 148, 301 or 3,072 tokens, 32 heads padded to 64 or 64 real heads, counts 0, 1, 63, 64, 65 or 2,048, repeats, negative and oversized indices and skipped groups.

**Time.** This kernel's own time, not a served model's, on a B300 with nothing else running, against the library's build: the mean of 5 processes, with the least and the greatest.

| Load | As shipped, µs | With the edits |
|---|---:|---:|
| 1 row | 41.8 | +0.2 % (+0.1 to +0.3) |
| 148 rows | 43.9 | +0.3 % (+0.3 to +0.4) |
| 3072 rows | 885.6 | +0.6 % (+0.6 to +0.7) |

This run on one shared GPU used constructed inputs without a vLLM process. It cannot establish general equivalence or end-to-end performance.
