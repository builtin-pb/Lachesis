# Why those eight experts

M and C give lines in the unedited production `fi-routing-dsv3-main.ptx` and `fi-routing-dsv3-cluster.ptx`. The first launch chooses, the second reads the pairs. For the 13.0.88 B300 FP32 producer the sigmoid is at lines 167–170, the corrected score at 181, group add and block barrier at 250 and 256, normalization at 802–824 and trigger at 904. The BF16 load widens the value before halving and adds four lines from there on. See [ordering.md](ordering.md) for the cluster line numbers. For the rule independent of the PTX, see FlashInfer f0f9df2bc4, `tests/model_optimizations/test_dsv3_fused_routing.py` lines 156–178 and 203–227, and vLLM 082951b789, `vllm/model_executor/layers/fused_moe/router/grouped_topk_router.py` lines 128–174. Their references agree on the two cuts and on using bias only to choose. The FlashInfer test reorders by weight for comparison. The emitted order is by biased score.

## One block per token

Let t be the token, e = 32g + l the thread, g the warp and l the lane. At M40–52 a full-warp shuffle from lane zero gives g. For this shape every lane is active. M53–93 reads bias e and rounds it to BF16 even on the FP32 path. M94–152 clears the separate 512-word count workspace. Thread j = 256t + e writes j, j + 256N, … below 512, where N is the token count. For N = 1 the loop at M124 runs twice, for N ≥ 2 once if j < 512 and zero times otherwise. Indeed the quotient at M113 is zero for each entrant and the flag at M110 is set only for N = 1. M133 skips the four-way loop. These progressions partition the words. The stride is at most 65,536 and the largest advanced index at most 66,047. The bias and count accesses precede M157, so this argument starts with bias available and no previous user of the workspace. Within the two launches M157 has no predecessor to await.

At M160–192 thread e reads logit x at 256t + e ≤ 65,535 and writes two FP32 words, each with unique writer e. SGLang’s logit takes four bytes, vLLM’s takes two. The byte offsets are at most 262,140 and 131,070 respectively. With round-to-nearest-even and sign-preserving flush of FP32 subnormal inputs and results on the marked arithmetic, form

- a = x × ½, then z by `tanh.approx.f32` on a, without flush.
- v = z × ½ + ½, fused at M176.
- s = v + widen(BF16(b)), with b the bias. The conversions do not flush.

See S:11208–11221, 11675, 11905, 11990–12024, 13508–13542, 19630 and 20045–20056. The CUDA source is `trtllm_fused_moe_routing_deepseek.cu` lines 159–163 and 185–204, with `RoutingKernel.cuh` line 143. The vLLM instantiation first widens the stored BF16 logit to FP32, exact on finite BF16 numbers. Bounds below start at the supplied logits, including any rounding the gate has already made. [The host call](host.md) gives the two instantiations and their scales.

## Why a maximum removes just one winner

For a word w let h(w) flip the sign bit for sign-clear words and complement all bits otherwise. A candidate i has unsigned key h(w) × 2³² + (65535 − i). For finite numbers h preserves numerical order, with +0 above −0. Equal words prefer smaller i. Each pair of `redux.sync.max.u32` takes the greatest high part, then the greatest low part among lanes with that high part. Other lanes contribute zero and every real or padding index has positive complement. Hence the pair gives exactly the maximum key to every lane (S:28559–28573, `RoutingKernelTopK.cuh` lines 53–100).

Suppose all logits are finite and each bias is finite of magnitude ≤ 2⁶⁴. Halving is safe, |z| < 2 by the bound below, |v| < 2, |s| ≤ 2⁶⁵ and all two-score sums have magnitude ≤ 2⁶⁶. A key with high part h(−∞) loses to any such score. Thus replacing a winner by −∞ removes it for the remaining rounds.

1. M194–257 takes the best two distinct s in each warp. One elected lane stores their rounded FP32 sum at g. All 256 threads reach M259. That CTA barrier orders the stores of v, s and the eight sums before all the reads below (S:26702–26722). The arrays occupy disjoint words 0–255, 256–511 and 512–519 from the first base and are never reused.
2. Only warp zero continues selection. Lanes 0–7 read sums and lanes 8–31 start at −∞. Four rounds at M262–347 hence select four distinct groups. M348–402 gives lane l the four candidates with offset l in those groups, covering their 128 distinct experts.
3. M405–450 sorts each lane's four keys. Two pairs (0,2) and (1,3) are sorted, then the larger members and the smaller members are separately sorted. This places both extremes, leaving one comparison in the middle. M451–569 executes two iterations of four rounds, no tail. Each round takes the largest head and before the next round only its owner advances, appending −∞. Induction gives exactly the best eight keys in order since the largest remaining key must head its lane.
4. Every lane writes all eight winning indices to its own 32-byte local array (M490,514,538,562 at offsets 0,4,8,12 then 16,20,24,28). M617,709–754 selects exactly one initialized word for l < 8 and none otherwise. M795–801 reads v at that expert in the first eight lanes and supplies zero elsewhere.

All these waits use full warps at matching instructions. Before the CTA barrier each warp has the initial shuffle, four reductions and one election (S:28678–28692). After it the other seven warps may leave. Warp zero has eight reductions for groups, sixteen for experts and five shuffles. Branches around individual loads or stores rejoin before the next meeting. No loop count or meeting depends on the scores and no exited lane is needed. This same order applies to prefixes, since completing a collective requires its participants' offers.

## What reaches the next launch

M804–819 exchanges the 32 values with lane l xor k for k = 16, 8, 4, 2, 1 in turn (S:17324–17351). Add after each exchange with FP32 RN and flush. Each stage doubles the disjoint sets of leaves in the two partial sums. For each l < 8, the numerator is its original v times the route scale, 1 for vLLM and 2.5 for SGLang. The denominator is its final sum plus the FP32 encoding of 10⁻²⁰. Both operations use RN with flush. Divide with `div.approx.ftz.f32`, then convert to BF16 RN. S:12212–12215, 12247 and D-ULP give the division relation. This formula makes no promise of positive weights or exact normalization. For example a sufficiently negative finite x allows z = −1 and v = 0.

At M822–888 only lanes 0–7 write, with distinct indices 8t + l ≤ 2047. A packed record has the BF16 weight at byte 4(8t + l), the ID two bytes later. M863 writes that same weight to its own array. There are no fused experts or replay stores. Each thread reaches M893 when PDL is enabled. The cluster copies the weight unchanged at C244–263.

## Distance from the real rule

Assume now |b| ≤ 16. Let D bound the largest absolute change in any bias on conversion to BF16. D = 1/32 always suffices here by half the BF16 spacing of 1/16 on [8,16), symmetry and exact endpoints, and D = 0 works for BF16-exact biases. Set d = D + 1/4000. Compare s to q = sigmoid(x) + b over the reals.

Halving a binary float is exact except at the low end. Including both flushes, |a − x/2| ≤ 2⁻¹²⁵. The derivative of tanh has magnitude at most one. At a nonzero finite a, `Float.Holds` in `Model/Approx.lean` allows rounding a value within 2⁻¹¹ |tanh(a)| of tanh(a). Its magnitude is below 2 and rounding costs at most 2⁻²⁴. At zero the table is exact. Because sigmoid(x) = (1 + tanh(x/2))/2, the error in v is at most 2⁻¹² + 2⁻²², allowing the last FP32 rounding and subnormal flushes. The bias add, magnitude below 18, costs at most 2⁻²⁰ plus two flushes. Thus |s − q| ≤ D + 2⁻¹² + 2⁻²² + 2⁻²⁰ + 2⁻¹²⁴.

The sum of the two best numbers is the maximum sum over distinct pairs. Every pair changes by at most twice the preceding bound, so the maximum obeys that bound even when its maximizing pair changes. The final FP32 addition has magnitude below 36 and costs at most 2⁻¹⁹ plus flushes. Even 2⁻¹² + 2⁻²² + 2⁻²⁰ + 2⁻²⁰ + 2⁻¹²⁰ is below 1/4000. Hence each group score differs from its exact value by at most 2d. No discarded group beats a kept one by more than 4d, and **within the kept groups** no discarded expert beats a winner by more than 2d. Gaps larger than those at the fourth and eighth cuts give the exact sets.

That qualification matters. Give every expert logit zero and bias ½ except in group 4. There give expert 128 bias 1 and its peers 2⁻²⁶. All biases are BF16-exact. Group 4 wins in exact arithmetic at 2 + 2⁻²⁶. The FP32 add rounds ½ + 2⁻²⁶ to ½, so all groups tie at 2. Groups 0–3 and experts 0–7 win. Expert 128 beats each winner by ½.

## Safety on other words

No numerical hypothesis is needed for the address argument. If any group sum's word is ≤ 0xff800000 unsigned, its key beats all padding lanes, even after replacement by −∞, since its group ID is smaller. Every selected group is then real, though repeats are possible. The only other case has eight negative NaN words, below −∞ in key order. Lane 8 wins all four rounds, unchanged on reset. M348–402 skips all four loads. Each lane holds four −∞ keys with index 256 + l. Only lane zero wins, unchanged by each shift, so all emitted indices are exactly 256. This is the dichotomy in `Proofs/Router/Padding.lean` of the first release at 17e2c04c7b.

M801 then reads word 256 from the sigmoid base. Under D-LAY this is the first corrected score, aligned and already published at M192 (S:3278–3280, 5611–5627, `Front/Decode.lean`, `Vars.of`). This PTX argument relies on that placement. It gives no C++ guarantee for the source subscript at line 337. The cluster counts no such ID and assigns −1 at C1932. Even finite inputs alone cannot ensure eight distinct experts. With zero logits and every bias the most negative finite FP32 number, conversion to BF16 overflows to −∞, group 0 wins repeatedly and every winning ID is zero.
