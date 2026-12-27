# Sparse prefill on B300

[All 66 comparisons](../../../hardware/b300-2026-12-27/sparse-attention/run-me-results.txt) matched byte for byte across BF16 output, maximum and log-sum-exp (3,258,147,840 bytes including padding). All 66 controls changed all three arrays only for token zero. Against a double-precision CPU reference on 210 token/head pairs, peak absolute errors were 0.00100346299, 9.49074458×10⁻⁷ and 8.33357642×10⁻⁷ respectively.

[The host](compare.cu) used the same buffers and FlashMLA parameter blocks for both texts. CUDA 13.3 nvcc built FlashMLA b18ed7442d for sm_100f. nvPTXCompiler assembled its untouched output and [kernel.ptx](kernel.ptx) for sm_103a.

Random cases used 1, 2, 148, 301 or 3,072 tokens, 32 heads padded to 64 or 64 real heads, counts 0, 1, 63, 64, 65 or 2,048, repeats, negative and oversized indices and skipped groups.

Kernel medians (µs) cover 21 alternating pairs with 64 heads and 2,048 valid slots.

|Tokens|Shipped|Edited|
|---:|---:|---:|
|1|46.688|46.848|
|148|47.904|48.288|
|3,072|825.664|830.048|

This run on one shared GPU used constructed inputs without a vLLM process. It cannot establish general equivalence or end-to-end performance.
