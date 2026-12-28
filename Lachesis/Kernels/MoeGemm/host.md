# The call

DeepGEMM's masked grouped FP8 product (462baad06a, `sm100_fp8_fp4_gemm_1d1d` for 32 groups, N 4096, K 7168) is **this kernel** as vLLM (082951b789) calls it for the first weight of DeepSeek-V3's experts on eight B300s. The device source has the changes in `edits.patch`. The host is unchanged. The claim concerns one launch. The host supplies counts, weights, weight scales and the tokens and scales of the counted rows.

vLLM serves DeepSeek-V3, stored in FP8, on eight B300s, each rank with its own requests and 32 of a layer's 256 experts (`--data-parallel-size 8 --enable-expert-parallel --all2all-backend deepep_low_latency --moe-backend deep_gemm`; the last names this library where vLLM's own choice may fall on another). In each such layer DeepEP sends every token to its eight experts, and DeepGEMM's masked grouped product multiplies what each expert got by its first weight. That product is this kernel's.

Files: `V` = vLLM's `fused_moe/experts/batched_deep_gemm_moe.py`, `P` = `fused_moe/prepare_finalize/deepep_ll.py`, `U` = `fused_moe/all2all_utils.py`, `E` = DeepEP a56d6156's `csrc/legacy/buffer.hpp` (vLLM's pin); of DeepGEMM 462baad06a's `csrc/`: `A` = `apis/gemm.hpp`, `I` = `jit_kernels/impls/sm100_fp8_fp4_gemm_1d1d.hpp`, `R` = `runtime_utils.hpp` beside it, `C` = `jit_kernels/heuristics/sm100.hpp`.

`S:` is a line of PTX's text (`reference/ptx-isa-9.4.txt`), and a name such as D-LO a place where our model differs from PTX or chooses a reading (`Lachesis/SURFACE.md`).

| Clause of `Contract` | The call | Host line |
|---|---|---|
| `grid`, `block`, `cluster` | 148 blocks, one an SM, whatever the work; 256 threads; pairs, since N is an even number of tiles | I:308-310; C:35-47, 265-271 |
| `arch` | a B300, for which DeepGEMM compiles the text to `sm_103f` | the entry's launch; DeepJIT 6e4bba8, `cuda/device.hpp:68-79`, `options.hpp:52` |
| `dyn` | 213,820 = 8 stages of 25,600 bytes, two store buffers of 4,096, 828 for barriers and a word | C:216-262; I:307 |
| `room` | M = ranks x the most tokens a rank may have in a step: here 8 x 256, so 2,048; the user may set another number. DeepEP asserts that 4 divides it | E:1516, 1526; U:264-301; `engine/arg_utils.py:3282-3284`; `scheduler.py:42` |
| `room`, the bound | the host multiplies M by 32 in an `int` | R, `make_tma_a_desc`, `make_tma_cd_desc` |
| `maps` | five maps, packed rows; boxes and swizzles from the layout | I:281-300; C:166-192; R, `make_tma_2d_desc` |
| `counts` | DeepEP's 32-bit count for each expert | E:1521, 1551; V:431, 457; A:313-325 |
| `fits`, count <= M | DeepEP packs what arrived into M rows | E:1516 |
| `fits`, the last tile | see below | |
| `buffers` | tokens and scales: DeepEP's; weights and their scales: made at loading; the output: the first part of vLLM's workspace. The host asks for 16-byte alignment | E:1516, 1536; V:381, 445; R, `make_tma_2d_desc` |
| `apart` | separate tensors | as above |
| `weights` | loaded before the first request | `DeepGemmExperts.prepare_fp8_weights` |
| `tokens`, `tokenScales` | the rows that arrived | E:1516, 1536 and P:169–173 |

**What ran before.** The receiving half of DeepEP's dispatch, on the same stream: it writes the tokens, their scales and the counts. If vLLM lets this kernel start early, it still waits (`griddepcontrol.wait`) before it reads any of them. Nothing else is waited for.

**What the arrays held before.** The output: anything. The tokens are quantized activations: any bits.

**`fits`, the last tile: launches that the contract leaves out.** The kernel stores whole tiles of 128 rows. Where M is no multiple of 128, an expert with more tokens than the greatest multiple of 128 below M has its last tile run into the next expert's rows. If the next expert has tokens too, two blocks write those rows, and its results may be wrong. With 100 tokens a rank, M is 800, and it takes more than 768 tokens for one expert; with fewer than 16 a rank, M is below 128, and every expert that got a token runs over. This is known: DeepGEMM pull request #492 (Blackwell, open) would refuse such an M in the host, issue #514 (Hopper, open) shows wrong results. No host line rules it out today, so this clause is ours, not the host's. It also leaves out the harmless overruns: those that end within the room of an expert without tokens (counts 800, 0 at M 800), whose rows nobody reads, and past the end of the tensors after the last expert. **An empty neighbour does not make every overrun harmless:** with M below 128 a tile runs over several rooms, so with M 32 and counts 1, 0, 1 the first expert's tile, rows 0 to 127, covers the third expert's token. With vLLM's default, and on eight ranks with any multiple of 16 tokens a rank, it always holds.

**Left out too:** scales with a gap between rows. DeepGEMM takes them where the stride is larger than the compact one (`utils/layout.hpp:119-129`, its tests' `add_sf_k_padding`); the contract has the compact stride, which is what vLLM gives.

**Not in the contract.** N, K and the epilogue's parameters: the kernel has the sizes compiled in and reads none of them.

# The text

The text is nvcc 13.3.73’s `sm_103f` output for the pinned source with `edits.patch` applied, by DeepJIT's options. We keep the shared declaration and the entire entry, omitting twelve unused global declarations. The user’s machine compiles DeepGEMM locally with the nvcc found at first use (vLLM `utils/deep_gemm.py:130–190`, `docker/Dockerfile:784–807`). A different compiler, including 13.2 in the image, can produce a different text. Only this entry is claimed.

- **E-release-cluster.** The releasing cluster meeting after allocation orders the grant, peer pickup and address. At the end each CTA orders its uses before its free by a local barrier. The relaxed cluster meeting then holds both freeing warps until both blocks get there (S:26700–26716,26921–26937,41030–41052,41456–41462,41571–41572, D-TL).
- **E-cluster-scope.** Use cluster scope on every word shared between blocks. The second block’s FULL is local. The relay's restricted release hands its bytes on, and the first block's full acquire takes them. Eight `fence.acquire.cluster` are all the acquires at cluster scope: one in each of the loader's four steps, after its waits on EMPTY and FULL, and one in each of the multiplying warp's, after FULL. The waits on TFULL and TEMPTY guard Tensor Memory alone and take the tcgen05 fences; the last waits guard no memory (S:7099–7108,27046–27054,41248–41265,41300–41311).
- **E-peer-load.** Each loader arms its own FULL for 24,576 bytes and 33 arrivals including the 32 transposers. A lane of the second block listens there and signals the first block’s FULL, its 34th contribution. On reuse each loader waits for its own EMPTY for product reads and its own previous FULL for writes. PTX does not say whether the products’ signal speaks also for the fill that they had read (S:7236–7244,45128–45156). In our model it does not (D-CR, D-PLACE), so the loader hears the fill itself. Four-step unrolling bounds code size. No full release is paid per stage.
- **E-drain.** Both loaders wait for all eight final EMPTY signals. The multiplying warp waits for both accumulator returns. The storing warp drains the last shared reads (S:1666–1670,1729–1731,23095–23100, D-EXIT). Parity 1 on an unused word follows D-FP.
- **E-tmem-rows.** Each storing warp names its own 32 rows (S:38627–38641,41652–41675).
- **E-px-read.** A proxy fence follows the group read wait before each store-buffer reuse. The loader also crosses proxies before reloading scales that will be transposed in place (S:20841–20843,27078–27096,41415–41421).
- **The counts, read once.** No order needs this edit; it is what makes the full fences cheap. After `griddepcontrol.wait` every thread reads the 32 counts into registers, and the schedule picks from those. The shipped text may stop before the last counts, so the contract's word that all 32 are written is used here. The picking halves their number, right for a power of two, which the source asserts.

**Padding.** The last tile reads and writes rows past the count. The backing allocations cover whole tiles. An unwritten global byte may supply arbitrary bits at each read (S:6873–6876, D-LO). The numbers in these rows control no address or decision. Only counted rows have a product and accuracy guarantee. All writes, even on an incomplete run, must stay in the output tiles.

**No restricted acquire (D-RACQ).** Where one block takes shared memory from another, it acquires as PTX words it: a relaxed wait that succeeds, then `fence.acquire.cluster` (S:7184–7186, 22491–22494). The readings left are those that [DETAILS.md](../../../DETAILS.md#twenty-six-production-kernels) lists: among them that a commit's or a copy's signal releases what it reports (D-CR), and that a peer's bulk work counts where its memory lies (D-PLACE).

**Why the full fences cost nothing here.** ptxas 13.3 makes each `fence.acquire.cluster` one `CCTL.IVALL`, which empties the L1 cache of what was read from global memory. The shipped schedule reads the experts' counts from global memory anew for each tile, and with the cache emptied each of these reads goes the whole way. That was the price: with the same 8 fences and the counts left there the text took 1.4, 1.6 and 3.1 % more than shipped on the three inputs; with fences for shared memory alone it took 0.9 % more. Read once into 32 registers and picked by a tree of 31 selections, the counts cost no load, and the fences cost no more than restricted ones. **For other kernels:** before weakening an acquire that is dear, look for what the thread reads again from global memory after it, and keep that in registers or shared memory (here shared memory did as well). Fewer fences help less: two waits, one on the reads and one on the last fill, already share one.

**Time.** This kernel's own time, not a served model's, on a B300, against the library's build: the mean of 2 to 3 processes, with the least and the greatest.

| Load | As shipped, µs | With the edits |
|---|---:|---:|
| 70 tokens | 156.0 | +0.5 % (+0.5 to +0.6) |
| 2,048 tokens, a sample of real routing | 166 | +1.0 % (+1.0 to +1.0) |
| 2,048 tokens, spread evenly | 161 | +0.8 % (+0.7 to +0.9) |
| 16,384 tokens | 427 | +0.9 % (+0.6 to +1.2) |

The counted rows of the output were the shipped kernel's byte for byte.



