# One context chunk, one TP rank

A DeepSeek-V3 request has 16,384 tokens in the cache. vLLM schedules 256 more. Each query attends to **all 16,384 cached keys**, with no triangular mask. The causal attention among the 256 new tokens runs separately. The object here ends with the context output and its log-sum-exp, before vLLM merges those two attentions. With a longer prefix the object covers the keys of one context chunk per call. vLLM can merge several such calls. See M:3287–88,3363–88,3555–3620.

## Which build

**vLLM compiles the unedited source on the user's machine at run time.** Those three entries decode. The model rejects execution of the shipped forward at `setmaxnreg.dec` because four warps in one warpgroup use different instructions (sm_103a lines 244,418,810,1525, S:46453–57). Our theorem concerns the edited texts only. The explicit `.rn` marks prevent fusing and can change low bits.

**Time.** This kernel's own time, not a served model's, on a B300 with nothing else running, against the library's build: the mean of 5 processes, with the least and the greatest.

| Load | As shipped, µs | With the edits |
|---|---:|---:|
| 256 queries, 8192 keys | 60.0 | +0.7 % (−0.1 to +1.7) |
| 256 queries, 16384 keys | 95.9 | +1.4 % (+1.0 to +2.1) |
| 256 queries, 40000 keys | 165.5 | +0.4 % (0.0 to +0.6) |

Use `vllm-project/vllm@082951b789551a85f4469b2785137b9daea7c6a8` with the vendored `vllm-project/flash-attention@cb32b88131573a3d10784b851e583f3d8d47d406`. The pin and the copy of `flash_attn/cute` to `vllm/vllm_flash_attn/cute`, including import substitution, are in `cmake/external_projects/vllm_flash_attn.cmake` lines 39–43 and 103–116. The contract is for the three **edited PTX files here**, with `edits.patch` against the unvendored tree and final PTX changes. A stock vLLM installation will not run these edits.

The reference build is by Python 3.12.11, torch 2.14.1+cu130, nvidia-cutlass-dsl 4.8.1, QuACK 0.6.5, NVVM 23.0.0 V13.4.59. Both FA4 selection and CuTe code generation target **sm_103a**. An sm_100a build selects a different forward. In particular a B300 uses `tcgen05.ld.red` for row maxima and hardware exp2 (F:244–54, G:486–516). The dependency pins in `requirements/cuda.txt` lines 7,26–27 are torch 2.14.0 and DSL 4.8.0. This claim makes no binary equivalence assumption for a different toolchain.

Rebuilding from the source patch alone need not reproduce the final PTX spelling. [The edits](#the-edits) are below.

SHA-256 of the three proof texts after the nine groups of edits

```
654b36831d8431488b0645ac0b8cd76003b4fb99d802303af1762a0e9c45e8ca  scheduler.ptx
4c910e74d20d1d263a2b5966922cffaaf9d55e107dcb59d3d1e7e5b20cdee822  forward.ptx
6e17ddd67464c22ad66061c3d69833fa5af810820a48b2c8a8c1f9ee7f236724  combine.ptx
```

**F867 is an edit for our model alone (D-NTA).** After the scheduling warp sends the reply and takes its own copy, the target of `@%p376 bra` changes from `$L__BB0_98` to the immediately following `$L__BB0_124`. Both outcomes now drain the replies. Setting `FLASH_ATTENTION_NUM_SMS` above the B300's 148 SMs can leave work unfinished with this edit. The override raises the budget for selecting splits (`cute_dsl_utils.py` 68–79, I:1066–68, G:1449–67), while prepare and the grid use the device's actual count (P:166, T:1620–28). For example, with the override set to 296, nine requests of 256 queries each, one with 65,528 keys and eight with one each, give 16 × (2 + 8) = 160 tickets for 148 blocks. The first replies can assign the extra 12 tickets at F847–849. The shipped scheduler loops to send another reply. The edited scheduler exits, leaving those workers without the reply they need to finish (F6109–6120).

The contract uses 148 for both counts. [Host.no_next_ticket](Tile.lean) shows why the edit is harmless there. With T live tickets and grid width G we have T ≤ G. For an old atomic value j < T, the next index j + G is at least T and below 296. The suffix scan returns the end record. There is no branch back on those values.

We have to justify agreement at the election even in a partial execution, before using correct values for the ordinary loads in the scan. D-NTA omits the dependence from such a load through the thread's own arithmetic, and D-UB allows later events past a failed instruction (S:7474–7504, `SURFACE.md` 406–417). Assuming the scan saw the right counts would already rely on the confinement of later stores, which itself needs the election. Removing that edge lets the proof align the lanes' offers without relying on a reply value. This supplies no evidence of a hardware error at the branch.

On a B300 the [final texts](../../../hardware/b300-2026-12-27/split-context/README.md) matched the shipped build on the 256 by 16,384 example, whose queries and keys were all zero. Both wrong-count controls and the one-byte control were detected. With [random inputs](../../../hardware/b300-2026-12-27/timing-proved-kernels/README.md), in three calls of up to 40,000 keys in one request, all partial results still agree and both texts stay within the bound of Spec.lean. About 0.02 % of the final vector words and 12 to 13 % of the log-sums differ, by at most 0.0039 and 1.9e-6. By the machine code this is combine's `.rn` marks, which keep its multiplies and adds from being fused.

## The edits

There are nine groups. The first part of `edits.patch`, below `flash_attn/`, changes FlashAttention's CuTe source at cb32b88131; the second, below `ptx/`, changes the PTX that the changed source gives.

| Change | Reason and limit |
|---|---|
| One decrease before role dispatch, F239 | S:46453–57. Four paths now share one instruction. No new synchronization. |
| Respell the 11 abbreviated counted CTA barriers as `barrier`, retaining the same operands | `bar` implies `.aligned`, S:26734–37,26755–57. The participants are subsets of the CTA (D-APART). Warp sync and whole-CTA barriers stay as emitted. |
| Complete the opaque V map at F898–915 | S:5520–26,23378–79. Zeroing bytes 64…127 has no representation guarantee. Use the same elected lane and store width as for the low half. |
| Wait for completed tensor reads before recycling, use directional tensor fences at handoffs | S:41255–65,41351–41405, D-ORD. Completion and the ordering of a subsequent arrival are distinct. No block-wide fence on each MMA. |
| Recheck the previous full phase on input-slot reuse, release the Q fills before commits and bridge proxies before the overlapping O stores | An order that PTX leaves open, but for the proxies (S:41415–21). PTX does not say whether a commit of the products speaks also for the copies that these had read (S:7162–65,7240–44,45127–40). Our model says not (D-CR). |
| Bound decoded head, split and widened output row by the launch's own shapes, in F and C | D-NTA, S:7474–7504. Exclude circular justification of a bogus prefix or split by a store through that value. Keep the original addresses and check a tile once where possible. |
| Redirect only the scheduling warp's back edge at F867 to its fallthrough | D-NTA. Prove one reply even before trusting the loads that select the next batch. [The host](host.md#which-build) already covers all tickets with its initial grid. |
| Mark previously unrounded FP operations `.rn` (2,11,30) and omit guarded `.uni` in F on 39 shipped branches and the exit branches of seven added waits | S:11662–67,26346–47, D-UNF and D-UNI. Keep explicit FMAs and unguarded branches. These edits meet `LaunchesClaim`'s two diagnostics. |
| One `cp.async.wait_group 0` at C626 | S:1729–31,2852–53,21031–39, D-EXIT. A trailing −∞ can leave an unused initial fetch. Drain after arithmetic, outside the loop. |

**Forward still relies on D-EXIT.** F2573 commits to the Q0 empty barrier at offset 16 (F101,107). The wait at F1261 precedes the fill. There is no next ticket to wait for that commit. The final drain waits for Q1 empty at offset 24 (F1652–57,2578), leaving the Q0 signal without a matching wait. The model allows the CTA's own asynchronous signal to reach shared memory after the last thread exits. PTX gives that memory the CTA's lifetime (S:1729–31,2852–53). C626 drains combine's copies only.

## Dispatch and length family

Excluded real calls include those where the longest query has at most 128 rows, the longest context has fewer than 8,065 keys, or B × ⌈qmax/256⌉ exceeds four. The claim is for TP8 only. At one rank, 128 heads already rule out automatic splitting. It also excludes other dispatches such as padded, causal and context-parallel calls.

Line numbers below refer to the original sources. In `vllm/`, M is `model_executor/layers/attention/mla_attention.py` and A is `v1/attention/backends/mla/prefill/flash_attn.py`. In `flash_attn/cute/` use I for `interface.py`, G for `config.py`, P for `prepare_scheduler.py`, F for `flash_fwd_sm100.py`, T for `tile_scheduler.py`, C for `flash_fwd_combine.py`.

- Blackwell with FA4 available, no backend or split override, no batch invariance, bf16 prefill and cache, TP8 and no context parallelism. The 128 global heads give 16 local Q heads and 16 K/V heads. Q and K have 128 ordinary and 64 rotary columns, V has 128 columns with no padding. See `platforms/interface.py` 491–509, `v1/attention/backends/fa_utils.py` 94–117,181–203, A:470–82,523–46 and `model_executor/models/deepseek_v2.py` 970–83,1155–63.
- M:3322–69 gathers and projects the cache. This is varlen MHA over the projections (`qv=None`). A:104–12,321–36,603–42,691–711 supplies both cumulative arrays and both maxima, `causal=False`, LSE requested, no output supplied. `vllm_flash_attn/flash_attn_interface.py` 176–204,355–57,451–523 passes automatic splits, no page table, masks, window, sink, extra scores, caller metadata or quantized output. See I:347–416,692–708,1021–39,1066–1105.
- Let B be requests **in this chunk**, qᵢ and kᵢ the lengths, Q and K their sums, qmax and kmax their maxima. M:2920–42 subtracts scheduled query lengths from sequence lengths, exact for prefill. M:2513–37 uses the actual maxima of this slice. A maximum in another chunk has no effect.

| Host clause | Why this domain | Source |
|---|---|---|
| `lengths` | Real scheduled prefill rows have positive qᵢ. Exclude graph padding and speculative adjustments. Short requests routed to decode do not reach this call. | `v1/core/sched/scheduler.py` 963,1095,1544,1592,1782 and `v1/worker/gpu/model_runner.py` 1585–96, M:2904–25 |
| `lengths` | Positive kᵢ even in mixed batches. A zero-hit request ends the preceding plan and is skipped before forming another. A partial chunk is appended only for a positive split length. This excludes a forward tile with no keys whose O partial might never be stored. | M:2262–99 |
| `offsets` | Both arrays are separate contiguous int32 prefix sums of length B+1, starting at zero, copied to the device. Later slices may be only four-byte aligned. | M:2426–46,2490–99,2513–37,2942–62 |
| `selection`, K | For ordinary cache blocks dividing 65,536, K ≤ 65,536. The workspace cap applies to the **sum**. The pre-alignment budget is min(max(8 × model limit, 4 × sequence limit × block size), 65,536). With no DCP it rounds up to at least one whole block. A nonstandard page size rounding above that cap is outside this bound. | M:2302–14,2377–93,2475,2618–43. For example `v1/attention/backends/mla/flashinfer_mla.py` 205–06 gives 32 or 64 |
| `selection`, qmax | Initial tile 128 × 128, one query head per KV head. qmax > 128 gives two Q stages. Each logical work tile covers 256 query rows. SwapAB is excluded by the K prefix array. | G:169–74,634–79,682–85,1182–1202,1429–51. F:183–205 |
| `selection`, `tiles`, `splits` | D = B × ceil(qmax/256). Automatic splitting requires 16D ≤ 74. Unequal head dimensions keep splits only for ceil(kmax/128) ≥ 64, hence kmax ≥ 8,065. The host then changes the K tile to 64 and reevaluates. Its cap S = floor(148/(16D)) is 9, 4, 3 or 2 for D = 1, 2, 3 or 4. | G:194–211,224–27,1444–69,1479–82. I:122–38,819 and `cute_dsl_utils.py` 68–83 |
| same texts | P specializes on one warp up to B = 31. F keys on split enabled, two Q stages, four K/V stages, one-CTA MMA, Q/O overlap, no CLC, no static persistence. The semaphore selects dynamic persistence. C keys on 16 heads, tile 8 × 128, log split capacity 5, LSE leading dimension 0. | I:429–36,1539–1601,4723–34,4823–77,5054–5103. G:1309–24,1482–1584. F:261–69,300–15 |

These inequalities cover the automatic two-stage split case at this head count within the chunk budget. They allow unequal lengths and tails without page or tile divisibility conditions on each length. Some admitted shapes may be routed elsewhere by a particular vLLM scheduler. Enabling default JIT warmup (`config/kernel.py` 429) can compile the same keys earlier. A:56–62,184–95,265–319,339–96,420–56,556–72 probes qmax 129 and 257 at kmax 8,192 and warms combine separately.

## Launch and storage clauses

`stream` and `device` describe these launches only. Name this one B300 device 0. All three run on the current CUDA stream, with ordinary completion dependencies and no peer access, concurrent writer or multi-device launch. I:1384–1418,1648,2053–54,2165–83,2195–2219,4718–19,4882–88,5167–90 passes that stream through TVM FFI. The prepare kernel contains a dependent-launch hint (P:103,221–24), but no launch enables programmatic stream serialization here (I:4830–42,5037–38, P:189–94, F:848–54, C:375–81). I:1444–57,5198–5207 needs no prefix-sum launch. All dimensions omitted below equal one, with no multi-CTA cluster.

| Clause | Grid x | Threads | Dynamic shared bytes | Source |
|---|---|---|---|---|
| `prepare` | 1 | 32 | 4 for a single word | P:97–98,126–29,156–66,189–94 |
| `forward` | min(148, 16 S floor((Q + 255 B)/256)) | 512 | 232,448 = 3,072 through alignment + 131,072 for Q/O + 4 × 24,576 for K/V | F:203–05,325–46,681–83,688–727,729–83,848–54. T:246,1553–68,1613–28 |
| `combine` | floor((16 Q + 7 B)/8) | 256 | 17,536 = 1,024 for LSE + 128 through alignment + 4 × 4,096 for O | C:38–43,207–25,303–50,375–81. T:1361–73 |

The selector uses the **maximum** query length, the grid uses the **sum**. For (256, 16,384) the grids are 1, 144, 512 and S = 9. For queries (256, 192) with keys (16,384, 8,192), D = 2 and S = 4. The grids are 1, 148, 897, including an excess combine block. For every call, the number of valid F work tiles is at most 16 S D ≤ 144 and at most 16 S floor((Q + 255 B)/256). Both bounds matter to the one-tile-per-block argument.

| Clause | Storage before the first launch | Source |
|---|---|---|
| `arrays`, `given` | Packed bf16 Q[Q,16,192] and K[K,16,192], sliced Q from a dense projection after rotary embedding, K from a fresh concatenation. Caller supplies the actual initialized elements and the two int32 arrays above. | `model_executor/layers/mla.py` 224–33,247–53, M:3251–63,3322–69. I:1650–78 |
| `arrays`, `values` | V starts 256 bytes into a packed bf16 projection [K,16,256], with strides (4096,256,1) in elements. The remaining span is 8192 K − 256 bytes. Require just the last 128 columns of every projected head initialized. | M:3351–68, A:533–46,614–18, `vllm_flash_attn/flash_attn_interface.py` 117–18,357 |
| `separate`, `same` | The live inputs and fresh allocations are disjoint. Use one reservation list for the three launches. In Python the map scratch is allocated after enqueueing P, with all P buffers still live. Including it from the start is harmless because P cannot access it. | M:2498–99,3251–63,3351–69, I:913–33,1158–59,1384–1418,1516–37,5057–70 |
| `arrays` | CUDA storage spans the byte counts in `Call.bytes`. Maps need 128-byte alignment, int32 and scalar float arrays four, Q/K/V and partial O sixteen. Final O uses eight-byte stores and its fresh allocation also meets CuTe's sixteen-byte alignment. | I:1658–78,4680–89,4704–10,5117–32, F:466, C:271 |

The projection kernels, cache contents, allocator and address assignments are upstream obligations. The caller need not initialize the counter, counts, block counts, map scratch, partials, O or LSE. None is a hidden source of data.

## Parameter correspondence

Indices are zero based within each PTX entry. Each ordinary tensor argument has its 64-bit address at byte 0, dynamic 32-bit sizes from byte 8, then 64-bit strides in elements from the next eight-byte boundary. Static modes and unit strides can disappear. Rows below give the views **after** CuTe permutations. Read offsets are visible in the entry's `ld.param` instructions. The contract leaves unused fields free.

| Clause | Arguments and their source values | Source |
|---|---|---|
| `schedulerArgs` 0–7 | qmax and kmax unused, new K length 0, cuQ, cuK, B, 148, S | I:1385–1409,5010,5171–89. P:165–80 |
| 8–11 | `FastDivmodDivisorV2` for 128 and 64, each followed by its unused divisor. `FA4Causal.Divides` requires the library divider to implement unsigned division on inputs below 2³¹. The witness uses the proved power-of-two ABI of `Kernels/FA4Causal/Contract.lean` 76–79,119–43, multiplier 1 at +4 and shifts (1,6) or (1,5) at +8,+9. Other correct encodings work too. No packed divider words were captured at launch. | P:153–54,181–82. `scheduler.ptx` 46–49,86–111 |
| 12–14 | Three fresh int32 tensors, counter[1], blocks[B], counts[B]. P computes all three. F recomputes work rows from cuQ. The unused blocks tensor counts 128-row stages. | I:5054–70,5182–86. P:183–85,238–65,282–312 |
| `forwardArgs` 0–4 | 0–2 coordinate layouts unused. 3 is V[128,K,16] with +24,+32 = 4096,256. 4 is int64 map scratch [slots,16], +16 = 16. slots = max((floor(Q/128)+2 B+1) × 16 S, 296)+8, hence 728 in the ordinary call. | I:1516–37,1671–78. F:466–74,489–91,627–54,805–12 |
| 5–8 | Two fresh fp32 arrays [S,Q,16,128] and [S,16,Q]. F sees [Q,128,16,S] and [Q,16,S], strides from +24 equal (2048,128,2048 Q) and (Q,16 Q). Then cuQ and cuK. | I:1138–63,2124–33. F:475–88,811–14 |
| `maps`, `encodable` 9–11 | Q,K,V tensor maps by value. Axes (column,row,head), byte strides (2,6144,384) for Q,K and (2,8192,512) for V. One copy covers 64 columns of one head × 128 Q rows or 64 K/V rows, unit steps, 128-byte swizzle with 16-byte atoms. Whole tiles are assembled from three, three and two such copies. | F:601–10,621–54,818–20. `forward.ptx` 1239–55,1289–1305,1410–17 |
| `forwardArgs` 12–14 | Scale times log₂(e) in fp32, word `0x3e47c895`. The recorded YaRN factor 40 and mscale_all_dim 1 give (1 + 0.1 ln 40)² / √192 = 0.1352337788608801 before conversion. 13–14 are unused MMA constants. | `model_executor/models/deepseek_v2.py` 440–45,983,1068–75. I:2004–13,2130. F:786,822,836–37. `utils.py` 237–50 |
| 15–25 | Total Q unused, 16, B, S, L2 field unused, cuQ, counts, raw counter address. The last three repeat S, counts, counter and are unused. | I:1412–18,2165–75. F:681–724,838–41. T:983–1013,1556–68 |
| `combineArgs` 0–1 | Same partials. C sees [Q,128,S,16] and [Q,S,16], strides from +24 equal (2048,2048 Q,128) and (16 Q,Q). In 0 the 128 is static, +16 is 16 heads. | I:2195–2213,4680–85. C:271–89,352–54 |
| 2–5 | Fresh bf16 O[Q,16,128] and fp32 LSE[16,Q]. C sees [Q,128,16] and [Q,16], strides from +16 equal (2048,128) and (Q). Then cuQ and **the very same counts from P**. | I:903–33,2200–14,4685–89,4882–88. C:281–96,355–59 |
| 6–13 | Unused divisors and scheduling fields except B at 11 and cuQ at 13. | C:315–49,369–74. T:983–1013 |

`Call.maps` uses the model's parameter addresses, `paramGeneric + (i+1) × 2^18` for argument i (D-LAY, `Front/Decode.lean` 187,227–28,322). The launch supplies the corresponding 128-byte encodings (`Front/Kernel.lean` 226–34, S:5520–26).

`encodable` states a requirement on the model's tensor-map decoder. F makes V stop at cuK[b+1] in its private slot (`tensormap_utils.py` 13–36, `forward.ptx` 1155–67). Every such positive shortened shape must have a representation. Changes to axes beyond rank three leave the map unchanged (`Model/Tmap.lean` 197–204, `SURFACE.md` 161). The assumption fixes no bits returned by a replacement (`Model/Step.lean` 479–82,1155–61).

The host gives only the cap S. The ordinary count four follows from P:53–66,282–312, including the **+0.001** in the margin. Neither that count nor a single initialized partial is a premise.
