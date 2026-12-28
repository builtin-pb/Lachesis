# One EAGLE3 call for one request on B300

## What one call does

Take a sampled Llama-3.1-8B-Instruct request with three steps of drafting, draft top-k four, sixteen nodes including the current context, and 128,256 possible next tokens. Think of each node as owning a row of the target's next-token probabilities **after** that node. The root has already been emitted. The verifier can accept at most three edges. It always draws one more token. The predictions at the filled path indices in order, including the last index, are exactly `emitted` in Spec.lean.

**Walk.** One thread per request writes the root's flattened index first. It reads a single coin belonging to the current parent. It visits children in link order, adding each proposed token's probability in the parent's row. At the default thresholds it takes the first positive entry whose running sum strictly exceeds that coin, also taking a probability of one unconditionally. For each reject it copies the target word to the same position in a previously zero draft tensor. On acceptance it writes the token at the parent's prediction index, appends the child's flattened index, moves to that child's row, clears the sum and uses the child's coin. If no child wins, or the path is full, it publishes the number accepted and three scratch words giving the stopped row's element offset, the number accepted and the last prediction index.

**Chunk.** One block per request and consecutive group of 4,096 tokens reads those first two scratch fields. Each of 1,024 threads takes four entries of the stopped row, or zeros past its end. Subtract the draft marks and take the positive part. On a full path skip draft entirely. Each warp reduces its values, its leader writes shared memory and the block waits before thread zero finishes the reduction. The block repeats this with positive entries alone and then with the greatest positive token index. Barriers separate reuses. Thread zero publishes the two sums and that index (−1 if absent). There are 32 such blocks for the example, the last with 320 live vectors.

**Final.** One block per request stages all three arrays, then waits. Thread zero sums the first plane in order, multiplies by a separate final coin and searches the second plane for the first chunk crossing that threshold. It publishes the choice, threshold, preceding cumulative sum and fallback information. After a barrier the block reloads that chunk, checks the same crossing and computes inclusive prefixes, first within warps and then across them. The smallest index where the Boolean crossing test changes wins a shared atomic minimum. If nothing wins, use the last positive index through the searched chunks, or the last vocabulary id if there was none. After the block meets again only thread zero writes the stopped node's prediction.

**Order.** No chunk waits on a sibling. The two consumers allow programmatic dependent launch (PDL). A producer block can signal before all its writes have finished. The consumer's explicit grid wait before reading is essential. The next verification on this stream may change sizes. The cache still contains the last writers' bits, even older bits in inactive tails. Active scratch is completely overwritten before consumption. Draft marks do **not** persist. The host supplies zeros anew, even at reused addresses.

In the Lean example the root assigns ¼ each to tokens 1 through 4. Coin ⅜ rejects 1 and accepts 2. At node 2 the same numerical value in a different column misses token 9 of mass ¼ and its zero-mass siblings. The remaining ¾ is all at 128255. The prediction words at indices 0 and 2 give **[2, 128255]**, path [0, 2, −1, −1], count 1, returned length 2.

## Which host call

Line references are in sgl-project/sglang at 6d3b39e41e under `python/sglang/`. E is `srt/speculative/eagle_utils.py`, I is `srt/speculative/eagle_info.py`, W is `srt/speculative/eagle_worker_v2.py`, P is `kernels/ops/speculative/multi_cta_verify_sampling.py`, C is `kernels/jit/csrc/speculative/multi_cta_verify_sampling.cuh`, T and U are `kernels/jit/include/sgl_kernel/{speculative/eagle,utils}.cuh`. H is flashinfer-ai/flashinfer 7ac8e6a885 `include/flashinfer/sampling.cuh`. S numbers refer to the PTX ISA 9.4 study text, D names to `Lachesis/SURFACE.md`. Lowercase walk, chunk and final line numbers refer to the three PTX files here.

Use the EAGLE3 shape in `docs/docs/advanced_features/speculative_decoding.mdx` 381–391, TP one, ordinary CUDA sampling (for example temperature 0.8 with no truncation), simulation off. This is the dense target-only branch, outside greedy, compact UNO, sharded prediction, block verification and proposal rejection sampling (E648–681,889–945,1071–1146). `srt/arg_groups/fields/spec.py` 114–125 supplies thresholds one and one and rejection off. `deterministic=True` chooses a particular scan, even for random sampling. E1079–1099 provides rows after temperature softmax, then optional top-p, top-k in that order (E684–704) and min-p. The target in this claim begins with those FP32 rows. E1154 onward needs no broadcast for TP one. E1240–1245 returns drafts plus one, before any subsequent client stopping or EOS handling.

**Who gets this code.** E648–681,889–943,948,994,1022,1071–1106 separate the cases. All-greedy batches go to argmax. A still-sharded vocabulary goes to sharded sampling (a declined policy can gather the rows and return to dense). Compact UNO top-k takes its own path when selected. Proposal rejection and block verification use a different sampler. For dense target-only sampling P74–91 must accept the device, layout, dimensions and capture state below. In particular fewer than 128000 columns, a width not divisible by four, more than 512 chunks, more than 1024 rows or a GPU outside SM 10.x all bypass the triple. H100 takes the stock path on an otherwise eligible dense call.

**The stock path.** E1077,1100–1106 keeps `tree_speculative_sampling_target_only` unless P selects the replacement. In `kernels/jit/include/sgl_kernel/speculative/sampling.cuh` 65–103,104–178,182–191 the stock block repeats the parent-coin walk in each thread, copies rejects, uses the separate last coin and runs the two loops over the stopped row in that block with the same fallback to V−1. Thus it has the same empty-residual failure below. The new grids move the work across blocks and cache the summaries. This source comparison supplies no theorem equating two builds.

**Graphs.** W1684–1698 gates `SGLANG_ENABLE_EAGLE_POST_VERIFY_CUDA_GRAPH` on a draft worker, CUDA, draft top-k one and no attention DP. In `srt/speculative/eagle_post_verify_graphs.py` 132–173 the key also requires a graph-eligible non-idle batch and no draft probabilities, seeds, min-p or logit edits, among other conditions. The top-four example runs this part eagerly. P87–91 requires prior setup outside capture. On replay the staged inputs feed the same sampling body (274–318), including the draft zero fill. The worker replays it on the current stream (393–404,481–499). The side stream waits on the main event and runs the Mamba commit. It does not run a second verifier. The same cache order therefore applies.

**Weights entering verification.** E29–33,684–704 and `srt/layers/sampling_renorm.py` 50–95 reach FlashInfer on CUDA (`kernels/ops/sampling/renorm.py` 10–13). For top-p < 1 see H2278–2289. For top-k < V see `include/flashinfer/topk.cuh` 1846–1862 (1734–1750 handles k ≥ V). A survivor v is multiplied by `ptx_rcp` of the guarded sum. In `include/flashinfer/math.cuh` 209–212 this is `rcp.approx.ftz.f32`, with one ulp allowed (S:12682). For a sole survivor v = 0x3f682a4b ≈ 0.90689534, reciprocal 0x3f8d2411 is about 0.7424 ulp above exact. The FP32 product is 0x3f800001 = 1+2⁻²³. This example uses the ISA allowance. Hardware reciprocal choices remain unmeasured here. `Sampling` requires finite nonnegative weights and bounds the row sum, allowing this input. A positive weight ≥ 1 already reaches one in the walk. Lean evaluation multiplied the two words above to 0x3f800001 and returned [1, 3] on the two-node input below.

| Lean data | Where it comes from |
|---|---|
| B requests, N nodes, V columns, Ck = ⌈V/4096⌉ chunks | P17–24,49–50,74–91,113–124 and C300–335. CUDA SM 10.x, rank three FP32, 1 ≤ BN ≤ 1024, 128000 ≤ V ≤ 2097152, 4 divides V and Ck ≤ 512. P uses gcd(4,V) = 4. This includes V = 131072, 151936 and 152064 (32, 38, 38 chunks). C34's “V ≤ 512K” comment understates the limit for width four. No static specialization on B, N, V, depth or draft top-k. Empty batches bypass this text. Warm the cache outside capture. |
| D accept-index columns | I53–57 and E936–943,1311–1333 give steps + 1. One root and at most min(D−1,N−1) accepted edges. No need for D ≤ N. For N = 16 the dispatch permits 1–64 requests. EAGLE top-k one normally sets N = D (`srt/arg_groups/speculative_hook.py` 1695–1706). |
| Tree, index, candidate | E257–283,309,361–378,1134–1138 and T71–104,159–191. Gather in sorted order of selected column indices, prepend context, initialize links to −1. Building backwards and prepending yields forward sibling order. The identity index is global bN+i, links are local i. All four views are int64 [B,N]. Require well-formed finite child lists, each nonroot node attached at most once, rank increasing, child labels in range. Unreachable nodes are harmless. This is the builder's output interface. It does not certify tree construction on arbitrary malformed parent selections. |
| Probability and coin words | E580–645,1079–1111,1123–1146, C316–322. FP32 [B,N,V] target and fresh zeros, [B,N] walk coins and [B] final coins. No probability or randomness premise for safety or exact output. C330–331,370–371 check thresholds in [0,1], cast to float and floor the cumulative denominator at 1e−9f. The model’s FP32 order identifies both signs of zero in this interval. C77 uses ≥ for the single threshold, despite the strict wording in the flag help. |
| Output and cache bytes | E1311–1333, P26–46,120–123, C300–325. Int32 predictions [BN] start at zero, path [B,D] at −1 and count [B] arbitrary. Packed output views also work. Three allocations persist, in the model numbered first for convenience, 3072 int64 metadata, 1048576 float sums and 524288 int32 maxima. The active prefixes have lengths 3B, 2BCk and BCk. |
| Layout and limits | C300–351, E361–378,1099–1111,1311–1333. Use ordinary contiguous CUDA storage, disjoint live views, natural word alignment and 16-byte vector alignment for both probability bases. The cache reserves even inactive tails. Demand representable path indexing as detailed below. These are caller obligations. The wrapper's shape checks alone do not inspect all of them. |
| Triple and stream | P26–30,58–71,124–141, C342–396 and U181–235,415–461. One device numbered 0, default domain, no clusters beyond individual blocks, no tensor maps or multicast. Call j's allocation numbers beyond the first three have call-local lifetimes. The enclosing `Launches.Admits` fixes argument sizes, target, nonaliasing of allocations, initial byte agreement and the earlier launches. |

## Text and checks

P58–71 calls `load_jit`. In `kernels/jit/utils/`, `compile/toolchain.py` 53–91,111–120,220–260 locates CUDA and nvcc (CUDA_HOME/CUDA_PATH, PATH, conventional root or package). `arch.py` 46–48,85–141,162–208 and `srt/environ.py` 1724–1756 give the architecture-specific default on B300. `compile/spec.py` 90–141 generates cuda.cu with TVM FFI's container/tensor, dtype, error, extra/c_env_api and function headers, C by absolute path, then `TVM_FFI_DLL_EXPORT_TYPED_FUNC(tree, (MultiCtaVerifyTree<4, true>::run));` in namespace sglang. `compile/loader.py` 124–179, `deps.py` 51–75 and `compile/ninja.py` 82–114 supply the compile flags. This uses nvcc offline, no fast math, tracing or line information. In the following command S is the Python sglang package root, F the FlashInfer checkout and TVM the FFI include root. Unused include search paths omitted. The keep arguments preserve the intermediates from the normal object build.

```sh
nvcc -MD -MF raw/cuda.o.d -Xcompiler -fPIC -gencode=arch=compute_103a,code=sm_103a -DSGL_CUDA_ARCH=1030 -std=c++20 -O3 --expt-relaxed-constexpr -I"$TVM" -I"$S/kernels/jit/include" -I"$F/include" -I"$F/csrc" --keep --keep-dir raw -c cuda.cu -o raw/cuda.o
```

Here nvcc 13.3.73, GCC 11.5 and toolkit CCCL 3.3.4 produced PTX 9.3. Using the supplied NVIDIA/cccl 16bd510c9b headers (cub, thrust, libcudacxx/include) also gave identical raw entries. Local apache-tvm-ffi headers are 0.1.16, a difference from the 0.1.11 pin. This check used no linked wrapper, no weights and no service. A separate compile checked `sizeof(TreeTempStorage) == 2080`.

* Apply `edits.patch` with `-p1` to a tree containing the Python path and the toolkit's `cccl/`. Use the patched header first. The JIT flag `-fmad=false` marks 174 ordinary arithmetic instructions. The CUB inline assembly change marks ten more adds in chunk and five in final. D-UNF, S:11662–11667 and `LaunchesClaim` require the explicit rounding. Neither unguarded `bra.uni` needs an edit (D-UNI). Before E-bound-store the raw entries decode but have 1, 82 and 106 missing marks respectively. Removing just those marks from that intermediate version recovers them byte for byte. Full object-build cubins differ, including flag metadata. `cuobjdump -sass` output compares identical (SHA256 6737cca5cbabbfb347c4a489c68214193a9599734753de2f925c01bf41bc8e1e). That equality applies to the rounding edits alone. E-bound-store changes the machine code. 
* E-bound-store also edits the C++ caller. C393–397 appends the uint32 value `bs * draft` (BN) after `n_chunks` in the last launch, and C187–191 adds the matching formal. There is no new user argument. The walk computes identity rows and bounds both data-dependent destinations. Final bounds its prediction destination by the new argument. The table below gives each site. `Batch.Inputs.guards` in Guards.lean checks that the pure indices agree and both filters preserve the full lists. On a B300 every output, the scratch included, was the shipped kernels' and an independent computation's, word for word, at 1 and 32 requests.
* Split the saved PTX at entry boundaries. Keep the header through `.address_size 64`, a blank line, the corresponding extern shared declaration for chunk or final and the visible entry through its closing brace. Omit unrelated symbols including unused random-generator globals and constants, the other extern and linkage comments. No instruction edits. `decode_kernel` takes one entry and `Launches.Admits` excludes declared globals. No operand names an omitted object and each shared layout has just its own dynamic region (D-LAY). `ptxas -arch=sm_103a -v` reports 35, 31 and 32 registers respectively, no spills.
* `evtrun` walked the sample request, chunk 31 and final, each with its own launch and the preceding results supplied as input. All ended, with 32, 1024 and 1024 threads respectively. This exercises one schedule of one cluster at a time. In that check the three individual sample launches passed `KLaunch.checkAdmits` on a fresh decode, with zero unfused or guarded-uniform warnings. Lean evaluation of `emitted` gave [2, 128255] on the example and [2, 9] at D = 2 with final coin ⅛. The new entries are read only by Text.lean in the proof. The multi-launch claim uses `decode_kernel … dependent` for each text and keeps the grid waits.

**Time.** This kernel's own time, not a served model's, on a B300 with nothing else running, against the library's build: the mean of 3 processes, with the least and the greatest.

| Load | As shipped, µs | With the edits |
|---|---:|---:|
| 1 request of 16 nodes | 10.1 | −1.6 % (−1.7 to −1.5) |
| 8 requests of 16 nodes | 14.6 | −4.0 % (−4.3 to −3.5) |
| 32 requests of 16 nodes | 23.3 | −2.1 % (−2.2 to −2.0) |

## Why the accesses and waits should work

Write b for the request, p for a local node, h = bN+p for its flattened index, c for a chunk, t for a thread, w = ⌊t/32⌋ and i = b Ck + c. All offsets below are elements unless marked bytes. The three immutable parameter blocks are the ordered lists `walkArgs`, `chunkArgs`, `finalArgs` (C353–396 plus the last argument added by edits.patch). Loads of those arguments, address conversions and special-register reads need no producer. There is no local stack, peer CTA or other global object used.

### E-bound-store and the ABI

See model.md for the two-lane example on the earlier walk. The PTX numbers here are for the regenerated entries. Walk still accepts the identity index pointer for ABI compatibility, but nvcc emits no load from that array. Final takes one extra uint32 argument, the number of prediction slots BN, computed as `bs * draft` by the wrapper. `Batch.finalArgs` appends exactly `x.rows`. The other lists and all view sizes are unchanged. No further contract condition is needed.

| Store and line | Destination and reason it stays in the view |
|---|---|
| Walk path 69,130 | bD and bD+j, where the local count j is incremented once per acceptance. Even arbitrary read replies can only choose whether to increment and continue. The loop enforces j < D. A low 32-bit sum can only decrease the mathematical offset, already below BD. |
| Walk predictions 124 | Root bN, then bN+p computed directly. A link supplies p, so 120–121 also skip when the actual uint32 index is ≥ BN. |
| Walk draft 142 | 138–139 compare the actual unsigned 64-bit cell with BNV before scaling it by four. Skip when ≥ BNV. The value comes from the same target load. |
| Walk count 159 and metadata 164,169,174 | b and 3b, 3b+1, 3b+2, all from thread and block coordinates with b < B. |
| Chunk sums 322,327 and valid 330 | i, BCk+i and i, from block coordinates, grid width and B. |
| Final prediction 762 | Thread zero only, using the last index from metadata. 754–757 skip when its uint64 bits are ≥ BN. |

`Batch.Inputs.separate` separates every pair of views, even when backed by a common allocation. In particular predictions, path, draft and the three scratch arrays are mutually apart and disjoint from links, candidates, coins and targets. Shared addresses come from thread or warp numbers, fixed slots and bounded loop counters in their own CTA space. The dynamic scan regions are reused only after their barriers. No global store gets its address from an unbounded shared value. Loads need no guards because bounded writes cannot supply the immutable words used to follow links, and the grid waits and block barriers order the scratch and shared replies that determine subsequent reads. The draft mark is consumed only by later grids and never supplies their store addresses. `Call.ordinary` fixes the mapping and allocations within a triple. `Stream`, `Inputs.cache`, `memory` and the prior-call prerequisites protect even the inactive cache tails when shapes change.

For a valid request, the pure walk starts with p = 0 and can only follow a child p < N. Every visited h = bN+p is below BN and equals the corresponding initialized index by `Inputs.indices`. At each reject z < V, hence hV+z < BNV. Replacing the lookup by h leaves the path, metadata and predictions identical, and neither guard can remove any of the specified prediction or draft writes, including final at the stopped node. These calculations apply even at the depth cap and for repeated rejected labels. They use no property of the probability or coin bits.

### Writers and readers

* Walk grid (⌈B/32⌉,1,1), block 32, no shared memory (C58–98). Tail threads return. Only thread b mod 32 of block ⌊b/32⌋ reads this request's links, candidate ids and node coins. It computes the root index, loads the coin, each first child and the sibling following each rejection. At a child it reads the candidate and target at hV+token with **h still the parent**. It computes the accepted child's index and fetches the new coin even on the last acceptance. Reads of the target from different grids are harmless. No one writes these inputs. Walk 69,124,130,142,159,164,169,174 store the path at bD through bD+a, predictions at the a departed parents, rejected words in draft, count a and metadata at 3b through 3b+2. The path has no repeated node, so the stopped prediction belongs to final alone. Repeated rejects of an id in one row copy identical bits from the same thread in program order. The path suffix remains −1 and unused predictions and unmarked draft words remain zero.
* Chunk grid (Ck,B,1), block 1024 (C143–172). Only a vector starting at z = 4096c+4t < V needs metadata, read as low words at byte offsets 0 and 8 within the 24-byte record. It reads four target words at hV+z, and four draft words there unless a = D−1. Others enter all reductions with zero and index −1. ReLU is FP32 subtraction followed by max with +0, suppressing a NaN and selecting +0 over −0. Thus thresholding at positive preserves the sum inputs, even with unusual bits. Claims about the law use only nonnegative finite inputs. Block i thread zero alone writes sums i and BCk+i and valid i (chunk 322,327,330).
* Final grid (B,1,1), block 1024 (C195–269). All threads read the 64-bit offset, low count word and 64-bit last index. Mask the offset to 32 bits. Threads t < Ck load the three slots for c = t once. Thread zero reads the separate coin. When a chunk crosses, its vectors are reloaded exactly as above. Final 762 is the sole global store, thread zero at prediction h. No kernel reads predictions, count or path. The host can read all three when the stream reaches the consumer.
* Chunk and final get `cudaLaunchAttributeProgrammaticStreamSerialization` via `enable_pdl(true)`. Walk 176 and chunk 333 trigger dependents. One trigger per block suffices for scheduling, with completion covering silent blocks. Each walk block has a live request and every chunk thread reaches the trigger, including the ones with no valid vector. There is no release fence before it. In particular chunk's first trigger may precede thread zero's stores. Chunk 40 waits for walk and final 58 waits for its prerequisite grids before any global read (S:28635–28653, D-PDL). Completion orders even the 64-bit stores against the later low-word loads. `Call` lists walk in flight for chunk and both earlier launches for final, closed under ancestors. All launches of prior calls are completed prerequisites (S:7284–7292). Thus even read then overwrite, changing the boundary of the two planes, is ordered. `memory` maps the full cache to the same bytes every time. Other allocations describe new host-initialized lifetimes. No assumption that cache contents vanish between calls. A concurrent forward stream sharing this cache would break the argument.

### Block storage and convergence

Dynamic offsets below are bytes in the 2080-byte aligned region of each block. Static offsets start at the first static scalar, with the dynamic region aligned up to 16 after static storage (D-LAY). Unlisted bytes have no access.

1. Chunk 107–313. Pair adjacent values within each four, then combine the two pairs. Full warp shuffles down by 1,2,4,8,16 give lane zero a balanced sum of 128 entries. Each leader writes +32+4w. Barrier 143 lets thread zero fold the 32 values in warp order (its own first value stays in a register). Barrier 188 protects reuse. Repeat with barriers 218 and 262. Then reduce the signed indices, via full-warp `redux.sync.max`, leader stores and barrier 272 before the last fold. Other blocks use distinct shared storage.
2. Final 60–355. The static arrays at 12, 2060 and 4108 each have 512 four-byte slots. Only the first Ck are written, one thread per slot, and barrier 198 precedes thread zero's reads. The unrolled sum still adds in increasing order. The second cumulative sum stops at the first strict crossing, remembering the previous nonempty chunks' greatest valid id. Thread zero writes static 0,4,8 (scaled coin, preceding sum, chunk or −1) and dynamic 2048,2052 (sampled id initialized to V, previous valid or −1). Barrier 355 publishes all five.
3. For a chosen chunk, final 356–508 and H587–612 repeat the same reduction at +32+4w with barrier 457. Thread zero writes the result at +2060. Barrier 504 protects its publication and reuse of the warp slots. The same rounded addition and strict comparison must pass again. Only this branch scans.
4. Final 509–636, H193 onward. Four local prefixes are sequential. Warp upsweep and downsweep give an exclusive prefix and broadcast the total from lane 31. **Every lane writes the same total to +4w** (H231, final 564). These stores are unordered. This relies precisely on D-SAME, the model's equal-number, equal-footprint exception to S:7116–7119. There is no PTX race-freedom claim outside that exception. Barrier 565 precedes warp zero reading one total per lane and overwriting its own slot with the exclusive prefix of warp totals. Barrier 620 precedes the other warps' reads. Add the lane and warp prefixes, then each local prefix, then the preceding chunk sum, with rounding at every addition.
5. Final 627–671, H620–637. Each positive valid position tests strict crossing. Thread t writes its fourth Boolean at +1024+t, separate from the prefix words. Barrier 643 precedes t > 0 reading t−1's byte. The first Boolean has a false predecessor. Barrier 654 precedes the atomic phase. Every toggle offers its index to the same signed 32-bit shared atomic minimum at +2048. The contenders are mutually atomic. Even a falling edge or padding cannot beat the first true position, regardless of prefix monotonicity. Barrier 671 precedes the result test.
6. Final 672–762. With no winner in a chosen chunk, reduce the greatest valid id including earlier chunks via +32+4w again. Barrier 671 has ended the overlapping prefix reads. Barrier 695 precedes thread zero's fold and store to +2052. Barrier 742 closes the chosen-chunk branch. Even the no-chunk path joins barrier 744 before reading +2048 and possibly +2052. If no chunk crosses, use the whole vocabulary's maximum positive id. A crossing with no fine hit uses the maximum through the chosen chunk alone. The −1 fallback becomes V−1.

Every named warp collective has all 32 participants, including the second scan restricted to the entire first warp. Every block barrier above has all 1024 threads in that phase. Individual vector guards, leader work, sequential loops and the conditional atomics rejoin before any collective requiring those threads. Shared decisions follow barriers and give the same branch for everyone. Walk needs no peer. Its inner loop consumes a finite list and a step increases rank. Other loops have fixed bounds or consume chunks. Grids wait only backwards. With the model's ordinary progress assumptions (D-FAIR), no polling, cross-block rendezvous or scheduling cycle remains.

### Index audit

* BN ≤ 1024, so bN+p and flattened predictions fit even signed 32 bits. The final walk block ends at most at thread number 1023. Ck ≤ 512, V ≤ 2²¹, BNV ≤ 2³¹ (C333 checks < 2³²). Even the final element hV+z is ≤ 2³¹−1. The walk widens the unsigned offset before adding the int64 candidate and scaling by four. Chunk and final widen before byte scaling too. At the maximum size a whole tensor takes 8 GiB. A 32-bit byte displacement would fail here.
* The largest prospective vector component is 4096 Ck−1 ≤ 2²¹−1. The low bits of 4096c and 4t do not overlap. A start below V leaves four entries because V is a multiple of four. All v4 addresses are aligned. A −1 link is tested before use. For D in [1,2³²), a ≤ min(N−1,D−1), so a+1 ≤ 1024 and bD+a < BD. Require (B−1)D + min(D,N) ≤ 2³² so every usable path index fits, even if an unused suffix would extend farther. C339 casts the depth and walk 66,127 use low products and sums. C333's probability check alone would not establish this. For example B = 3 and D = 2³¹ would wrap request 2 onto request 0. No such depth is needed for a 1024-node tree.
* Metadata indices end below 3072, i < BCk ≤ 524288, BCk+i < 1048576. Ck+1024, V+4095, chunk counters and the signed sentinel V fit. In final 75–197 the active threads have 0 ≤ Ck−1−t < 512, so the first loop group has one iteration and its unrolled continuation is dead. The fold consumes groups of sixteen followed by the remaining low bits, never a padded array element. Dynamic addresses top out at byte 2063. Static storage occupies 6156 bytes rounded to 6160. Warp offsets, negative loop counters and sentinel −1 are bounded or used only as bit patterns. Byte addresses remain in the admitted buffers below 2⁶⁴.

## What distribution should be preserved?

Fix the proposed tree and all the target rows before drawing the coins. The comparison experiment in `target` draws one token from the **current** normalized target row. Follow the matching child if there is one and there is room for another token. Stop on an unmatched draw or the Dth draw. Compare whole lists by the supremum over events, including events about length. Conditioning on how many tokens were accepted would in general bias even the first draw.

With unit mass, exact real arithmetic and thresholds (1,1), **the two laws agree** for distinct siblings. If a parent's proposed tokens have probabilities q₁,…,qₘ, a single uniform on [0,1) partitions them into consecutive half-open intervals of those lengths. Zero entries never win. The shortcut for q = 1 changes nothing. The probability of a miss is R = 1−Σqᵢ. All proposals in that row have then been marked. Conditional on this miss with R > 0, an independent uniform times R samples an unproposed token of mass q with probability q/R. Its unconditional mass is q. A match recurses with a fresh column, since the path cannot revisit a node. At the cap the row has no marks and the extra coin draws from the whole row. This is still the stopped **child's** row, including when it has children of its own. An exact miss with R = 0 has probability zero. The argument works conditional on any tree chosen independently of the verifier's random draws.

Three stronger assertions fail even before rounding.

* Offer the same id twice with target mass ¼. It wins with probability ½. The single draft cell is removed just once on a miss. The default draft path uses top-k columns (W1019,1350), but W869,1030 can map them via `hot_token_id` (`srt/models/llama_eagle3.py` 350–352). Distinctness has to hold **after** that map. The wrapper never checks it.
* One child of mass ¼ wins with probability ½ at cumulative threshold ½ and with probability 1 at single threshold ¼. Exact outputs cover these settings, the law assumes both thresholds one.
* With one child of mass ½ and two remaining tokens of mass ¼ each, reusing the walk coin after a miss would always select the latter of the two. E600–645 supplies a separate column.

## Zero-weight output in one call for one request

Let ε = 2⁻²⁴, d = min(D,N). At every node use finite nonnegative FP32 weights of sum S with |S−1| ≤ δ ≤ ½. The target is weight/S. With both thresholds one and distinct sibling labels, `zero_weight` says that only the **last** token can have zero weight in the row that predicted it, and then its id is **V−1**. For independent ideal coins the chance that this happens anywhere in the list is at most

```
W = (d−1) δ + (N−1) ε.
```

The id alone does not diagnose failure. It can have positive weight. At N = 16, D = 4, δ = 10⁻⁵ the bound is 0.0000308941. With exactly normalized input it is 15ε.

**Why.** Acceptance requires strictly positive target weight. On the last draw every valid scan hit and every nonempty maximum is a positive residual entry, hence a positive target entry. Only the fallback without a positive id can give an unsupported token. This identification even holds for arbitrary test and scale functions in `Coins`.

For the probability calculation, split by the state of the stopped row.

* A full path loads the full target. A leaf with a slot left has rejected nothing in its own row. Both have positive mass since S ≥ ½. Earlier marks belong to different rows.
* If any positive residual remains, its FP32 word is unchanged. A positive subnormal survives, even if every such add disappears into some larger prefix. There is no flush to zero. A sum of nonnegative words starting at zero cannot lose all positive mass. The rounded product is nonnegative, possibly zero or the rounded total. A strict coarse crossing needs some positive entry in the chosen chunk. A hit is positive, and if the local scan misses, the maximum through this chunk is positive. With no coarse crossing the maximum over the full row is positive. In particular, if the total is the smallest subnormal and the product rounds up to it, this last fallback still works.
* An empty residual requires an attempted walk with all positive ids among the children and all children rejected. Both sums are zero. There is no crossing and no positive maximum. Final 748–751 returns V−1. If that id itself had positive target weight and was marked, this is still a miss but contributes nothing to the zero-weight event.
* At such a parent with m children the exact proposed sum is S. The last rounded sum is at least S−mε. Indeed every pre-round sum is below 2 by induction from S ≤ 1.5 and m ≤ 1023, so every addition costs at most ε absolutely. Zero terms change nothing. A word ≥ 1 forces acceptance. Otherwise rejecting all requires the parent coin at or above that last sum, of probability at most δ+mε given arrival. The column is fresh. Sum these conditional bounds weighted by actual arrival probabilities. Every realized path tests at most d−1 rows and their child counts sum to at most N−1. This gives W without conditioning on a tiny miss probability.

### Two ways to get there

**A filtered row.** After top-p 0.9, suppose just id 1 survives with v = 0x3f6c6eb5 ≈ 0.92356426. The correctly rounded reciprocal is 0x3f8a97ef. Multiplication rounds to 0x3f7fffff = 1−ε. With only that child, a coin at 1−ε rejects it, removes the whole row and produces **128255** for Llama. The same situation can affect a greedy request in a mixed batch. A near-zero temperature sets top-k one (`srt/sampling/sampling_params.py` 328–331), but a companion with larger k makes the batch non-greedy (`sampling_batch_info.py` 74–77). If dense sampling is selected and the maximum is unique, top-k can leave one such survivor. Ties can leave more. Lean evaluation with two nodes, D = 2, all coins 1−ε and the child row concentrated on id 3 gave [128255]. Leaving a single additional residual word 2⁻¹⁴⁹ at id 2 in the first example gave [2].

**An exactly normalized row.** In sibling order give ids 1–4 masses (½, ε/2, ε/2, ½−ε), others zero. Each small addition to ½ ties and rounds back to ½. The last sum is 1−ε. Every coin in [1−ε,1) rejects all four. The zero-weight event has probability ε, also one point on the hypothetical 24-bit left grid. Lean evaluation with all coins 1−ε gave [128255]. Move the masses to ids 0–3 and set D = 1. The balanced total is one but the sequential four-token prefix ends at 1−ε. The coarse test passes, all fine tests fail and the positive fallback gives [3].

### Survivor simulation

For each m from 1 through 4 we made 250000 synthetic rows (NumPy default_rng, one stream in that order). Draw m independent weights uniform on [⅛,1), normalize in binary64 and scale the vector by one independent uniform on [0.9,1). Cast to FP32. Fold the m survivors in order, multiply each by the reciprocal rounded to FP32, propose all m in reverse order, use distinct ids away from V−1 and set everything else to zero. The reported probability is the length of the miss interval, max(0,1−rounded walk sum). This integrates over coins directly. All such misses emit a zero-weight V−1. Every row satisfied the local bound |S−1|+mε.

| Survivors | Rows ending below 1 | Mean probability | Worst | Mean in ε with reciprocal one float below nearest |
|---:|---:|---:|---:|---:|
| 1 | 23.61% | 1.408·10⁻⁸ | ε | 1.894 |
| 2 | 16.81% | 1.217·10⁻⁸ | 2ε | 1.903 |
| 3 | 20.74% | 1.593·10⁻⁸ | 3ε | 1.902 |
| 4 | 23.27% | 1.828·10⁻⁸ | 3ε | 1.902 |

These are conditional on this choice of survivors and reduction order. The final column changes the reciprocal as a sensitivity test. It does not assert an error direction on hardware or that every perturbed value is within one ulp of the exact reciprocal.

## Total variation for one call of one request

`supplied_eq_ideal` connects the word calculation to the continuous experiment at the supplied FP32 coins in [0,1). `law` uses N+1 independent Lebesgue uniforms in that interval, indexed as the host columns, and rounds the final product to FP32. The event may distinguish **any** complete lists, including their lengths. The comparison starts at the supplied rows, normalized individually.

Let K bound the number of positive entries per row after filtering. Write L = min(K,4096) and T = min(K,1024). With Ck chunks the bound that `law` proves is

```
W + min(Kε, δ + (1−2⁻ᵈ) Kε) + (L + T + 3 Ck + 166) ε.
```

**Support first.** For K = 50, D = 4, N = 16, V = 128256 and δ = 10⁻⁵ this is below 0.00005546. Use observed support or a justified upper bound. A top-k cutoff retaining ties need not guarantee K = k. **Any row** satisfying the weight assumptions can use K = V. That gives 0.007529 rounded up. For a single full draw at this width with δ = 0 it gives 0.004144 (D = N = 1). A half coefficient on K for the entire multi-step call is false, even at unit mass, as shown below.

**Adding over a reply.** Couple calls while the histories still agree. Each conditional budget must hold given that history and the proposed tree, with fresh independent coins and the same target rows. Sum the conditional bounds along a common history using a uniform upper bound on their sum, or the target expectation of that sum. Cap at one. A 1000-token reply with D = 4 needs at least 250 calls if they supply every token. At 250 calls the K = 50 sum is below 0.01387, at 1000 it is below 0.05546. At K = V even 250 gives only the trivial bound. The same union argument adds W over calls. Use a sum over requests for independent batch draws. Any discrepancy from logits, filtering or different unrounded target distributions must be charged separately.

### Numerical scale

We enumerated intervals with CPU FP32 operations in PTX order and binary64 endpoints. For each positive token take the first-hit cumulative maximum, cap at the chunk end, assign the chunk's remainder to its last positive and use the predecessor midpoints below. For the grid, count points at each cut with a tie check using the FP32 product. Multiply by the corresponding accepted-prefix probabilities and sum half the absolute differences of the complete-list masses. This uses no Monte Carlo draws or model weights.

Here V = 128256, N = 16, D = 4. At the root and down the first child's chain for three levels offer the four most probable tokens in descending order. Other children are leaves. Use the same test row throughout, leaving three nodes unused. For reproducibility use NumPy default_rng, first permuting normalized rank⁻¹·¹⁵ rows zeroed past rank K (K = 50, 1000, V in turn), then normalizing exp(σ times independent standard normals) for each σ, casting each final row to FP32. The displayed bound uses conservative δ = 10⁻⁵.

| Synthetic target | TV, ideal | TV, 24-bit left grid | Ideal bound |
|---|---:|---:|---:|
| Zipf, 50 | 0.000000308 | 0.000000544 | 0.00005546 |
| Zipf, 1000 | 0.00000747 | 0.00001220 | 0.00022533 |
| Zipf, dense | 0.00093711 | 0.00158776 | 0.00752855 |
| Gaussian logits, σ = 2 | 0.00086094 | 0.00152218 | 0.00752855 |
| σ = 4 | 0.00051454 | 0.00080713 | 0.00752855 |
| σ = 6 | 0.00008868 | 0.00015442 | 0.00752855 |

### Why half the dense term is insufficient

A stress search varied the start and spacing of a light tail after a heavy first chunk. At V = 128256 use this exactly normalized example. Put ε/2 at id 2. From id 4096 on give every entry ε, with another ε/2 on each multiple of 4096. Set all other weights except ids 0 and 1 to zero. This tail including id 2 totals 0.00740146636962890625. For a full draw put the balance at id 0. It gives TV 0.00370025635.

Now use **one child of id 1 at each of three steps**, D = N = 4. Each of the first three rows has ½ at id 0 and a = 8264432 ε = 0.49259853363037109375 at id 1. Keep the tail above. The last row is the full draw above. The walk accepts with probability exactly a. After a miss, removing id 1 leaves R = 1−a. This residual has conditional TV 0.00729256140. Prefixes of different lengths give disjoint outputs. Summing interval discrepancies gives TV

```
(1−a³) · 0.00729256140 + a³ · 0.00370025635 ≈ 0.00686317078.
```

Here is a direct lower bound independent of that computation. At every stop the first coarse sum rounds the weight of id 0 plus ε/2 back to id 0's weight, an even multiple of ε. The first chunk can never return id 2 because its entire coarse interval already passes at id 0. In each later chunk of length l the local inclusive sums are exactly (j+½)ε for one-based positions 1 ≤ j ≤ l. All local intermediate sums are small half-integer multiples of ε. Adding these to the preceding even multiple in [½,1) rounds the odd positions up and the even ones down. The coarse end advances by lε, also even. Each even position has the same cut as its predecessor. The penultimate position already reaches the coarse end, so the fine fallback cannot restore that even position. Exclude the very last vocabulary id because a product rounded to the grand total can return it. Thus the event “last token is 2 or one of these remaining even positions” has probability zero here and **62079.5 ε (1+a+a²+a³) > 0.00686311** under the target. This rules out 0.0042 for the full call.

At V = 2097152 the same construction, adjusting a to balance, gave 0.06237792969 for the full draw and 0.09786202600 for the four-node chain. The any-row budget at that width with N = 16, D = 4, δ = 10⁻⁵ is below 0.117636. These are stress examples, without a claim of optimality.

### Derivation of the TV budget

**1. Change the walk weights.** In a row with m children, an exact child interval has width qᵢ/S. Before clipping at one, the computed widths are successive differences of rounded cumulative sums. Each differs from qᵢ by at most ε as in the zero-weight argument. Division by one is exact. A weight ≥ 1 makes the shortcut redundant. Normalizing all child weights changes them by at most δ in summed absolute value. With a short sum, TV including the miss bin is at most the sum of absolute child discrepancies. With an overfull sum, clipping only reduces positive excess and the miss has no positive excess. At a leaf or the cap there is no charge.

Change mixture weights first while keeping the continuation laws fixed. Then change the continuations with **exact target** mixture weights. This triangle inequality charges the walk at most W along any path. A residual comparison at a reached node has weight r = R/S, where R is the exact unmarked mass, S at the cap. Under the target the stopping probabilities sum to one. If R = 0 its conditional comparison costs nothing, including when the rounded walk could miss there. Acyclic paths, fresh columns and untouched later rows justify this recursion.

**2. Coarse reductions.** Fix a stop with R > 0. Subtracting zero or removing a word from itself gives the exact residual. All additions here are nonnegative and correctly rounded without flush. A subnormal sum is exact on the lattice of multiples of 2⁻¹⁴⁹. Relative error is at most ε. Write s for exact chunk mass, A and A′ for rounded coarse prefixes before and after that chunk and B′ for the final rounded total. Every reduction path has length ≤ 2+5+31 = 38. Expanding each summand through its path bounds the chunk error by 39εs. With the ordered fold,

```
M = (Ck+39)ε,     |B′−R| ≤ M R,     R/B′ ≤ 1.00004.
```

Indeed (1+ε)^(38+Ck)−1 ≤ M for Ck ≤ 512. These estimates keep every used sum well below overflow. A coarse step differs from A+s by at most ε B′ + 41εs, using A ≤ B′ and the chunk error.

**3. Widths and shared errors.** First use a uniform real threshold y in [0,B′), before product rounding. We can analyze all thresholds or restrict to [0,b) with b = min(B′,1), paying the remaining length B′−b. In a chunk starting below b, list just the positive positions. Start at A. Propose the rounded A plus local inclusive sum at each interior cut. Use A′ for the last endpoint, incorporating the last-positive fallback. The actual endpoints are the running maximum from A capped at min(A′,b). This handles nonmonotone local prefixes. A strictly positive width requires an advancing proposal. The previous endpoint then dominates the previous proposal, and the new endpoint cannot exceed its proposal.

Compare proposed cuts with A plus the exact local prefix. Thus the sum of positive width excesses over the true weights is at most the sum of positive successive jumps of the signed cut errors, starting at zero. Zero widths add no excess. Positive jumps are subadditive. An additive error e present on one consecutive interval of cuts costs at most |e| in total, since it enters once and leaves once. This is the reason to count a shared error only once.

**4. Count those intervals.** View every FP32 addition as an exact addition and a signed error at that operation. Later additions propagate each operand's error with coefficient one, with their own rounding accounted for separately. Up to the local inclusive sum, a path has length ≤ 3+5+5+5+2 = 20. An individual error is bounded by 1.000002ε times the exact mass of the terms entering it, since (1+ε)²⁰ < 1.000002. Count in units of 1.000002εs per chunk.

| Source in final 421 and 509–626 | Charge | Why each occurrence has a consecutive range |
|---|---:|---|
| Local four and the two balanced upsweeps | 3+5+5 | A local addition affects its own and subsequent prefixes. A complete dyadic block's reduction error affects all prefixes after that block. At each upsweep level the blocks are disjoint. The 32-thread totals used by the next tree include the completed lower trees. |
| Downsweeps within warps, then across warps | 31+31 | Each new addition supplies a right subtree's incoming prefix and all its descendants. There are at most 31 such additions per warp times that warp's mass, then 31 times the chunk mass. These exclusive-prefix results never feed the warp totals. |
| Combining the two exclusive prefixes | T | One addition per thread with a positive cut, shared by up to four consecutive positions. |
| Adding each local prefix to that base | L | At most one per positive position. |

For the first line, an exclusive prefix splits the preceding leaves into maximal complete left subtrees. A given dyadic reduction node is included exactly once whenever its interval precedes the cut, either directly or inside a larger such subtree. It is absent otherwise. This also explains why a local error persists across a warp boundary. Restricting to positive interior cuts preserves consecutiveness. Thus H = L+T+75 suffices.

The last addition of A costs at most εb per positive cut, and at most ε/2 when b ≤ 1, by the FP32 spacing just below one. If its unrounded argument exceeds b we may use the argument itself as the proposal with zero last-add error. Rounding it cannot go below the representable cap b. With b = B′ the unrestricted charge is Kε B′. With truncation it is Kε min(B′,½). Separately, the last endpoint of each chunk costs the coarse-step error from step 2. These estimates cover zero-width chunks too. An empty chunk has no positive cuts or width.

**5. Normalize and combine possible stops.** Write κ = min(K,V) and k = κε ≤ ⅛. Use κ in the preceding count. Divide positive excesses by B′ and add (R−B′)₊/B′ for normalizing the reference weights from q/B′ to q/R. Positive excess on a probability space bounds TV. Both versions pay at most

```
ε [Ck + (1.000002 H + 41) R/B′]
```

for the shared and coarse errors. The unrestricted version additionally pays k and at most M/(1−M) for normalization. In the truncated version put f(t) = min(1,1/(2t)) for t > 0. The remaining charge is at most

```
k f(B′) + (B′−1)₊/B′ + (R−B′)₊/B′  ≤  k f(r) + δ + 1.126 M.
```

For B′ ≥ r the first term only decreases. If B′ > 1 and R ≥ B′, the tail fraction is at most δ. If B′ > R and B′ > 1, use B′ ≤ (1+δ)(1+M) to bound it by δ+M with no normalization cost. In all cases normalization costs at most M/(1−M). For B′ < r ≤ 1 there is no tail. Since t f(t) is nondecreasing, f(B′)−f(r) ≤ 1−B′/r ≤ δ+M. Multiply by k ≤ ⅛ and use 1/(1−M)+⅛ < 1.126.

The δ and fixed charges are paid once in expectation. But r f(r) = min(r,½) **before** conditioning on a stop. Let F₀ = 0. With at most h draws remaining, the worst total coefficient on k is at most

```
Fₕ = max over 0 ≤ r ≤ 1 of [min(r,½) + (1−r) Fₕ₋₁] = 1−2⁻ʰ.
```

The maximum is at ½. A forced full draw has r = 1 and costs only ½. Taking h = d, comparing with the unrestricted version and increasing κ to K gives the stated minimum. The distinction between a full draw and a small residual is essential even for rows of exact mass one.

**6. Round the product.** Apply this last comparison to the whole untruncated law. For every positive interior cumulative cut F, RN(y) < F moves the boundary to the midpoint between F and its predecessor, up to a null tie. Zero stays zero. Keep the last endpoint B′ since a product rounded to B′ falls to the last positive id. Along the ordered cuts the half-gaps are nondecreasing and at most εB′+2⁻¹⁵⁰. Their TV cost telescopes to at most ε+2⁻¹⁵⁰/B′. Even if B′ is subnormal, multiplying the absolute part by r gives at most 3·2⁻¹⁵⁰ per reached node, less than ε along all ≤ 1024 visits. Finally H ≤ 5195 and

```
Ck + (1.000002 H + 41)·1.00004 + 1.126(Ck+39) + 2
    ≤ L + T + 3 Ck + 166.
```

All events are measurable. With fixed inputs the finitely many walks and rounded decisions cut the coin cube into finite unions of products of intervals, with ties assigned by the specified tests.

### Where the host coins enter

The ordinary E639–645 path makes two FP32 tensors using rand_like and rand. For independent coins uniform on {0,1/M,…,(M−1)/M} with exactly representable points, moving a threshold to the counted grid changes each cumulative probability by at most 1/M, ties included. Sum one discrepancy per interior endpoint. There are at most N−1 child cuts along a path and at most K residual cuts at its one stop. Thus add at most (N−1+K)/M. For M = 2²⁴ this is at most 0.007646 at the dense example and 0.00000388 at K = 50. This is a hypothetical grid. E does not specify the grid of the installed torch backend. For comparison, CUDA 13.3 `curand_uniform.h` 69–72 scales a uint32 with a half-step offset, giving finer spacing near zero. More generally replace 1/M by the largest one-dimensional cumulative discrepancy for open or closed cuts, with independence still required.

A seeded request gets deterministic coins from `murmur_hash32` of its seed, position and column (E580–617), so neither `law` nor the probability in `zero_weight` describes a fixed seed. These still hold for one: `claim`, `results` (the call writes `emitted` at the seed's coins, so the same tree, rows and coins give the same tokens) and, under `Sampling`, the first half of `zero_weight` (a zero-weight token comes only last and only as V−1). In `kernels/ops/sampling/murmur_hash.py` 66–102 it mixes the low and high 32 bits of the seed, the 32-bit sequence length and the column, then finalizes a 16-byte message. Columns 0 through N−1 drive walk nodes, N drives final. Divide the uint32 result by 2³²−1 in double, cast to FP32 and clamp to 1−ε. Enumerating the top 768 integers gives 129 rounding to one before clamping and 384 mapping to 1−ε after clamping, compared with 257 for 1−2ε. Thus even a uniform hash would put 1.5ε on the top coin, changing the miss chance of the one-survivor example. Even under a hypothetical independent uniform uint32 source one should allow ε+2·2⁻³²+2⁻⁵³ per cut for grid, scaling, rounding and clamp. Different columns or calls to a generator alone do not establish independence. A fixed seed fixes the coins at a given sequence length. The tokens repeat only if the tree and the target rows do too. The claim leaves RNG quality, equality of seeded sequences and correctness of proposal or target computation upstream open.
