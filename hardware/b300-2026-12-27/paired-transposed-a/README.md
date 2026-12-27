# A paired product with a transposed A

[probe-wide.cu](probe-wide.cu), run three times on one B300 with CUDA 13.3.73 (about 23 s each). The three outputs are identical; [out.txt](out.txt) is one of them.

It multiplies with `tcgen05.mma.cta_group::2.kind::f16`, an MN-major A in shared memory, K = 16, FP32 D, no masks and no scales. Every N from 16 to 256, M = 128 and 256, four swizzles each for A and B, FP16 and BF16, both B orientations, either CTA issuing, D at column 0 or 64, with and without accumulation: 512 groups of 32 cases.

**Result.** All 512 groups passed. Every cell of D lay where `Mma.dAt` and `Env.mmaReads` (`Lachesis/Model/Step.lean`) place it, and no other cell changed. Three wrong readings (A's halves exchanged between the CTAs, B's halves exchanged, the old D added when it should not be or left out when it should) each missed every product.

**What it settles.** `Mma.ok` reads a paired MN-major A for `.kind::f16` at M = 128. M = 256 agreed as well and is not read, since no kernel here needs it. Block-scaled and FP8 products, masks, and an A in Tensor Memory were not run.
