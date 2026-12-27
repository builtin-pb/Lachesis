# Weight-stationary products on B300

[Recorded output](run-me-results.txt), shared GPU 4, NVIDIA B300 SXM6 AC (sm_103). CUDA 13.3, sm_103a. Both probes run one 128-thread CTA per trial. With a booked GPU visible as device 0, compile and run each from this directory.

```sh
for f in layout ws; do
  /usr/local/cuda-13.3/bin/nvcc --threads 1 -gencode arch=compute_103a,code=sm_103a -O3 -std=c++20 "$f.cu" -o "/tmp/$f-$$" && timeout 180 "/tmp/$f-$$"
done
```

[layout.cu](layout.cu), output lines 1–11, gave zero mismatches three times on the two products of FlashMLA's sparse attention. QK copies A into Tensor Memory, N = 128, K-major B. PV uses shared A, N = 256, N-major B. The probe labels rows and columns by their product at k = 0. Labels can collide, and overwrites outside D, accumulation, other k, absent masks and the crossed forms go unchecked.

[ws.cu](ws.cu), lines 12–82, gave 68/68 PASS. For each A source, N and B order, test input D both off and on. For each, omit the mask or use literal zero (lines 14–45). Sweep the 16 K positions with two adjacent nonzero terms, wrapping at 16. The exact integer product `256*(row+1)+column+1` identifies both coordinates. Old D has a distinct negative value in every cell. Check all 512 columns, including the cells outside D. In Layout E (S:42865–42877, S:43009–43019), lane L at offset j holds logical row L mod 64, column j + (N/2)·⌊L/64⌋. Its A comes from **lane L** in Tensor Memory and **row L mod 64** in shared memory, where the next 64 rows have different labels.

Four further trials per combination separate Blackwell's 25-bit window from 24 and 26, truncation from nearest and the pre-normalization exponent from a normalized product exponent (t = 16–19, 1,572,864 results). This tests particular values of D15. It cannot establish a rounding law for all inputs.

Lines 46–61 run two products without an intervening commit, the second accumulating. Lines 62–65 use the ordinary product and check Layout F (S:42879–42891). Lines 66–81 set mask bits 39 and 32, with opposite alternating zeros in the halves (S:40607–40798). These controls distinguish a working mask from ignoring the operand. They leave general nonzero descriptors open. Every applicable wrong prediction differed at t = 0, including switching E and F, changing the A rule, swapping B halves, changing input D and toggling striping. A nonzero bad, edge or guard count or zero applicable control count fails the row. This run does not measure ordering between different layouts or exercise collector reuse.
