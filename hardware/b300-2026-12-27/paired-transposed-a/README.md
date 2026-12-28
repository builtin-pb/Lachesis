# A paired product with a transposed A

[probe-wide.cu](probe-wide.cu), run three times on one B300 with CUDA 13.3.73 (about 23 s each). The three outputs are identical; [out.txt](out.txt) is one of them.

It multiplies with `tcgen05.mma.cta_group::2.kind::f16`, an MN-major A in shared memory, K = 16, FP32 D, no masks and no scales. Every N from 16 to 256, M = 128 and 256, four swizzles each for A and B, FP16 and BF16, both B orientations, either CTA issuing, D at column 0 or 64, with and without accumulation: 512 groups of 32 cases.

**Result.** All 512 groups passed. Every cell of D lay where `Mma.dAt` and `Env.mmaReads` (`Lachesis/Model/Step.lean`) place it, and no other cell changed. Three wrong readings (A's halves exchanged between the CTAs, B's halves exchanged, the old D added when it should not be or left out when it should) each missed every product.

**What it settles.** `Mma.ok` reads a paired MN-major A for `.kind::f16` at M = 128. M = 256 agreed as well and is not read, since no kernel here needs it. Block-scaled and FP8 products, masks, and an A in Tensor Memory were not run.

## Five-launch backward pass

The [driver](driver.cpp) compares the four shipped sm_103a texts in [host.md](../../../Lachesis/Kernels/FA4Backward/host.md) with an earlier form of the edits, which is not here. [edits.patch](../../../Lachesis/Kernels/FA4Backward/edits.patch) reversed gives the originals. Assemble each with CUDA 13.4.59 `ptxas -arch=sm_103a -v` as `{pre,kernel,postq,postkv}-{shipped,edited}.cubin`. Build the host with GCC 11.5, CUDA headers and driver library, `g++ -O3 -march=x86-64-v3 -std=c++17 -ffp-contract=off -fopenmp driver.cpp -lcuda -o driver`. Run `./driver` beside the cubins with one B300 visible.

[Recorded output](run-me-results-driver.txt) includes hashes and all timings. Both cases used causal BF16 attention with B=2, 64 query and 8 key heads, width 128. The [CPU reference](reference.hpp) draws seeded inputs in [−1,1], computes attention in binary64, rounds O to BF16 and L to FP32 and differentiates the unrounded attention. The driver compares all gradient words and evaluates the bound at eight features of every row and head. For each text and shape the same numerical check must reject a changed dO row, a flipped byte in dV and exchanged dK and dV.

All checks passed. The order of additions is free, though the shipped and edited gradients agreed exactly in both repeats of these two cases. The worst sampled error used 54.379% of its bound. Each timing brackets the main launch alone within a fresh five-launch call. After warm-up, twenty alternating trials per text gave median shipped and edited times of 123.472 and 172.416 µs for 1024 × 1024 and 121.824 and 169.968 µs for 992 × 1019.

## Addition order on the key tail

[Soak record](run-me-soak-results.txt) and [driver](soak.cpp). Build as above with `soak.cpp` and output `soak`. This test pairs the shipped program with a candidate called a2p, using the edited pre and post kernels. The measured main PTX had SHA-256 `5073915803651d746a386cd5a5b1ee961d39ff773ac063f82f67a679567af6a5`, cubin `cac7ecd2b1e6d5305bd8d7a6c61d6363aa55f24b73b41ec72b0241e906134a82`. The candidate is distinct from the edited program in the first comparison.

At 992 × 1019 the driver compares every output with shipped call 1. To recover each affected word’s four contributions, it runs with one 256-key slice of K intact at a time, zeroing the rest and keeping O and L fixed. It enumerates all 24 orders, adding from zero in FP32, scaling and rounding to BF16. Each text gave the same four contributions at each of the three affected coordinates. Reordering reproduced both the raw sum and the output in all eight differences. The recorded orders are witnesses. The hardware’s actual serialization was not observed.

## Selected text on a B300

[The comparison](target.cpp) used the same [binary64 reference](reference.hpp), addresses, shapes, launch stream and host build flags, with a rotating order of five programs. [The run](run-me-target-results.txt) completed on GPU 4 with exit 0. Each time is the median of twenty main launches after warm-up, in µs.

| Query × key | Shipped | a2p | target | target-min | letterpx |
|---|---:|---:|---:|---:|---:|
| 1024 × 1024 | 123.952 | 132.064 | 134.160 | 132.256 | 134.144 |
| 992 × 1019 | 121.856 | 130.048 | 132.096 | 130.048 | 132.096 |

**target-min** is an earlier form of the proved text, SHA-256 `5ebf0f9fc3511facc3c25d50e2fe6e89e33c648a00055ba013279ac59b785da0`. Its CUDA 13.4.59 cubin had SHA-256 `3068c61cd7c98ac57f40ec1073c16fb06e33606d50873e24474a9c96f84959f3`. For a direct comparison with the shipped program use the current patch and files with driver.cpp above. The edited pre and converters are the same as in the first run. The auxiliary candidates in the five-way timing are outside the claim.

The driver checked all gradient words before and after timing for the first four columns. Both shapes gave zero differences, so replay was unnecessary. Its cancellation control separated addition orders, and its byte-flip and impossible-sum controls failed as required. Letterpx contributed timing alone. The [soak](#addition-order-on-the-key-tail) illustrates why a repeat need not match bit for bit. Only the earlier comparison sampled the error bound.
