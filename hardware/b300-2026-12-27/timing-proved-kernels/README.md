# Proved kernels timed beside the shipped ones on a B300

[gpu.hpp](gpu.hpp) is common to the drivers: guarded buffers, both texts at the same addresses, twenty timed calls of each in turn after a warm-up.

## FlashAttention-4's split attention

**On random inputs the three edited kernels answer within the proved bound, as the shipped ones do, and the whole call takes 0.4 to 0.8 % longer.** The final answers are not bit-identical.

[Record](run-me-results-1.txt), exit 0, an idle B300 SXM6 AC. [split.cpp](split.cpp) makes the three launches of [host.md](../../../Lachesis/Kernels/FA4SplitContext/host.md), and [split.hpp](split.hpp) computes exact attention in binary64 and `Close` of [Spec.lean](../../../Lachesis/Kernels/FA4SplitContext/Spec.lean). The shipped text is the one used in the [first comparison](../split-context/README.md), whose queries and keys were all zero. ptxas 13.4.59 assembled both. Here queries, keys and values are random bf16, some rows spreading their weight over many keys and some over few.

| Query rows | Cached keys | Pieces | Call shipped → edited, median µs | Change | Same-round change | Largest error / bound, O and log-sum | Final words that differ, O and log-sum |
|---|---|---|---|---|---|---|---|
| 256 | 16,384 | 4 of 9 | 96.06 → 96.78 | +0.75 % | +0.62 % | 0.654, 0.014 | 121 of 524,288, 508 of 4,096 |
| 256, 192, 77 | 16,384, 8,200, 3,001 | 3, 2, 1 of 3 | 123.97 → 125.95 | +1.60 % | +0.93 % | 0.649, 0.013 | 181 of 1,075,200, 1,097 of 8,400 |
| 256 | 40,000 | 5 of 9 | 165.47 → 166.86 | +0.84 % | +0.05 % | 0.587, 0.016 | 122 of 524,288, 496 of 4,096 |

- **Time.** Prepare and combine change by at most 0.35 %. Forward's single launches fall about 2 µs apart in either text, as wide as the effect (medians −2.2, +1.8, +0.6 %), so the call is the better measure. By the means of its twenty calls the change is +0.40, +0.84 and +0.37 % (in the order of the table: one request of 16,384 keys, the batch, 40,000 keys; standard error 0.2 to 0.3); the medians in the table are themselves near a step of the timer.
- **The difference is the explicit rounding.** All 4.7, 3.2 and 4.7 million partial words, logs and counts agree, so it begins in combine. There `.rn` on each multiply and add (D-UNF) keeps ptxas from fusing them: shipped has ten `FFMA2` where edited has ten `FMUL2` and ten `FADD2`, and one `FFMA` more. Without the thirty marks the edited text assembles to shipped's counts of all these. The largest change is 0.0039 in O and 1.9e-6 in a log-sum. That no other edit contributes was not run.
- Two runs of one text agree in every word. No unused slot was written, no input changed.
- Controls, rejected in both texts and all cases: a key row aimed at one query (nothing moved outside its request and head), the vectors of two pieces exchanged before combine, one flipped byte.

Rebuild: name the six PTX files `split-{prepare,forward,combine}-{shipped,edited}.ptx`, assemble each with `ptxas -arch=sm_103a`, then with CUDA the toolkit's root

```sh
g++ -O3 -march=x86-64-v3 -std=c++17 -ffp-contract=off -fopenmp -I$CUDA/include split.cpp -L$CUDA/lib/stubs -lcuda -o split
./split --cpu   # the reference and the controls, without a device
timeout 120 ./split
```

## FlashInfer's router for DeepSeek-V3

**An earlier form of the edited cluster, without its fifth hint, routes as the shipped one does and takes 3.5 to 3.7 % longer, 0.11 to 0.13 µs; the router's two launches together take 2.0 to 3.0 % longer.**

[Record](run-me-results-2.txt), exit 0, a B300 shared with a quiet neighbour. [router.cpp](router.cpp) makes the two launches of [host.md](../../../Lachesis/Kernels/DeepSeekRouter/host.md) with tiles of 8 rows, both allowed to start early. nvcc and ptxas 13.0.88 built both texts. The producers disassemble to the same code, so the cluster's four hints that its stores are global are the whole difference. Logits are random, corrections random near 5.

| Caller | Rows | Both launches, shipped → edited, µs | Change | Cluster alone, µs | Change |
|---|---|---|---|---|---|
| vLLM, bf16 logits | 32 | 5.938 → 6.055 | +2.0 % | 3.178 → 3.292 | +3.6 % |
| vLLM, bf16 logits | 256 | 6.094 → 6.257 | +2.7 % | 3.497 → 3.628 | +3.7 % |
| SGLang, fp32 logits | 32 | 5.970 → 6.093 | +2.1 % | 3.177 → 3.292 | +3.6 % |
| SGLang, fp32 logits | 256 | 6.114 → 6.297 | +3.0 % | 3.507 → 3.630 | +3.5 % |

- Times are medians of twenty bursts, of 100 pairs or of 200 clusters. A single pair, 11.3 µs with an idle queue before it, shows no difference (at most 0.4 % for any launch).
- The same source edit cost the cluster 0.2 to 1.2 % [under nvcc 13.3](../../b300-2026-12-26/deepseek-router/README.md). Under 13.0.88 it takes 48 registers for 40. Which of the four hints costs was not tested; the suspect is the one on the token map, which covers the padding and every live row.
- Every record, weight, tile, limit and total agrees in every word, between the texts and between two runs of one. Rows of one expert come in the order of its tickets, which is free: 45 to 70 % of the places differ between the texts, and 43 to 73 % between two runs of one text.
- Each run was checked: the choice against the two cuts in binary64 on the rounded corrections, the weights within a tolerance of the driver's own (the claim gives none), the maps exactly. A flipped byte, a flipped limit, two places exchanged, two rows' records exchanged and one row's logits reversed were all rejected.

## FlashInfer's top-k mask

**The fence of FlashInfer's pull request 10860 changes no word and costs 1.1 % at 32 requests, 0.3 % at 128.**

[Record](run-me-results-3.txt), exit 0, the same B300. [topk.cpp](topk.cpp) makes the launch of [host.md](../../../Lachesis/Kernels/TopkMask/host.md). nvcc and ptxas 13.0.88 built both texts; the shipped code is the vLLM wheel's, byte for byte.

| Requests | Logits a request | Burst of 20, µs a call, shipped → edited | Change | One launch, µs |
|---|---|---|---|---|
| 32 | 151,936 | 36.505 → 36.910 | +1.1 % | 45.3 → 47.1 |
| 128 | 129,280 | 107.876 → 108.187 | +0.3 % | 112.7 → 112.7 |

- Single launches fall on steps of about 2 µs, so at 32 requests their medians are one step apart (+3.9 and +4.6 % in two series, +0.4 and +4.5 % within a round). The bursts are the better measure.
- Every word equals the exact mask of [Spec.lean](../../../Lachesis/Kernels/TopkMask/Spec.lean), in both texts and every run: k = 20 on random logits, and a mix of k = 1, 1,000, all but one and no top-k, with ties at the cut, minus infinities, subnormals and NaNs. The state buffer, zeroed once at the start, was zero again after every checked run. The race that the fence removes did not show.
- Controls: a flipped byte, two rows exchanged, the largest logit sunk and k one higher each changed exactly the expected rows.

Rebuild both as above, from `router-{fp32,bf16,kernel}-{shipped,edited}.ptx` and `topk-{shipped,edited}.ptx`, with ptxas 13.0.88.
