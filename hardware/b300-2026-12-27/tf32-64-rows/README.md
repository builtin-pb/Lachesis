# TF32 products of 64 rows with A in Tensor Memory, on a B300, 27 December 2026

[Output and SHA-256 hashes](out.txt) from one NVIDIA B300 SXM6 AC, compute capability 10.3, 148 SMs, CUDA runtime 13020. The program exited zero.

## Layout F

[mhc-layout.cu](mhc-layout.cu) follows [T1620](../../b300-2026-12-18/T1620/). Each launch is one CTA of 128 threads, one dense non-`.ws` `tcgen05.mma.cta_group::1.kind::tf32`, M = 64, K = 8, no accumulation, zero masks and unswizzled K-major shared operands. Each line below was tried with lane bases 0 and 16. For each base, test A in shared memory once and in Tensor Memory twice.

| N | Descriptor | D column | A columns in Tensor Memory |
| --- | --- | --- | --- |
| 24 | 0x04060910 | 128 | 0, 32 |
| 24 | 0x04060910 | 152 | 88, 120 |
| 32 | 0x04080910 | 0 | 192, 224 |

B selects element j mod 8 and scales it by 2 to the power 8⌊j/8⌋. Shared A labels logical rows, fixing D's placement independently of A's Tensor Memory layout. Tensor Memory A labels physical lanes and columns. Moving A by 32 columns changes every predicted output. Every launch checks all 128 × 256 cells, including the ones that should keep their old values.

**18/18 passed.** At base b, row r used lane b + 32⌊r/16⌋ + (r mod 16) in both A and D. All 64N active cells matched and no other cell changed. On each Tensor Memory trial the wrong half matched zero, consecutive lanes matched only the first 16N and the original column prediction went from 64N matches to zero after shifting. This measures the operand values used and the result placement at these coordinates. It cannot detect unused internal reads, and leaves other widths, mismatched bases, paired CTAs and nonzero masks untested.

## Reproduction

Use NVCC 13.2.78. From this directory, with CUDA pointing to the toolkit.

```sh
"$CUDA/bin/nvcc" -t 1 -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a -Xptxas -v mhc-layout.cu -o mhc-layout
```
