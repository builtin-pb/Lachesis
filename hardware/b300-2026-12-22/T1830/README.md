# T1830 (B300): a tensor map may be edited again once its copies are seen complete, or after `wait_group.read 0` (0 of 14.6 G copies wrong, HW0 cal.), and not after the issue alone (364 M of 6.1 G wrong, HW+)

**Question.** A kernel keeps a tensor map in global memory, copies tiles through it and edits it for the next copies, as FlashAttention-4's split kernel does each time a block draws a tile of another request (K:vllm-fa4-mla-ctx-split-fwd:1137–1163) and CUTLASS's grouped GEMM at each change of batch. Can the edit reach a copy issued before it?

**Answer.** After the issue alone, yes. After any of the three waits tried, never seen, for loads and stores, whether the thread that copies edits, a thread of another warp or one of another SM.

| Before the edit | Tile loads wrong | Tile stores wrong |
|---|---|---|
| the copies' completion seen (mbarrier; a store: `wait_group 0`) | **0** of 3.39 G | **0** of 2.86 G |
| `commit_group; wait_group.read 0`, as FA4, CUTLASS and CuTe's `TensorMapManager` | **0** of 2.99 G | **0** of 2.46 G |
| `commit_group; wait_group 0` | **0** of 2.92 G | (the first row) |
| **nothing: the copies are issued** (calibration) | 250 M of 3.30 G, up to 84 % in one setting | 114 M of 2.77 G, up to 52 % |

With every fence production has. The loads complete on an mbarrier, and the group waits cover them all the same: they return before the tiles are there, once the maps are read.

| Fences around the edit, completion seen | Loads wrong | Stores wrong |
|---|---|---|
| release and acquire | 0 | 0 |
| no acquire (with the release or not) | 99.2 % read an old map, all but those before the first edit | all |
| no release | 20 of 398 M | 1,003 of 398 M |

## Program

[probe.cu](../../tests/map-reedit/probe.cu), run by [harness.cpp](../../tests/map-reedit/harness.cpp) from [plan.py](../../tests/map-reedit/plan.py). One CTA per SM (148), 128 edits a launch. In step k a warp issues N tile copies through the map as edit k left it, waits or not, and the map is edited for step k + 1; the tiles are checked every four steps, so three edits in four have copies on both sides.

- **What a copy read** is in its bytes. Edit k names a region of its own; a load's words are their own addresses, and a store's rows are looked for where each edit would put them. So a copy's address, row stride and number of rows each name an edit: its own (*fresh*), an earlier one (*stale*), a later one (*ahead*: the edit overtook the copy) or several (*mixed*: a map read half edited).
- **The edit** is production's: all ten fields by `tensormap.replace` in place, or the address alone, or one extent; or on a copy in shared memory, then the warp's `tensormap.cp_fenceproxy`. Then `bar.warp.sync`, the tensormap release, the acquire naming the map, `prefetch.tensormap`.
- **Who edits**: a lane of the warp that copies; a lane of another warp, which itself waits on the loads' mbarrier; or a thread of the next CTA, told by a flag (released after the wait; relaxed where nothing is waited for).
- **Varied**: 512-byte and 8 KiB tiles, 4 to 64 copies in flight, one map or four, bulk copies queued ahead, one warp loading and storing all over, and another warp acquiring the same maps again and again. ptxas 13.3 and 12.9; the programs alternate launch by launch.

## What the controls showed

- **After the issue, in every place the edit can come from:** 199 M loads and 91 M stores with the same warp editing, 49 M and 23 M with another warp, 1.1 M and 0.65 M with another SM.
- **What opens the window** is that the copy still has to fetch its map. With one map, few copies and no traffic: 0 of 455 M. With four maps, 8 KiB tiles and traffic: 22 % of loads and 3 % of stores by the same warp, 60 % and 3 % by another, 0 from another SM. When another warp's acquires also drop the cached maps: up to 84 %, and all three fire.
- **The waits order, they do not merely delay.** With 8 KiB loads in the same launches, a spin of 1,000 cycles after the issue leaves 62 % wrong, 4,000 cycles 33 %, 16,000 none (stores: 33 %, 9 %, 1,061 of 15.2 M). `wait_group.read 0` returns about 3,800 cycles after the issue, 1,500 before the completion, and leaves none.
- **An early edit also spoils the later copies.** 543 k copies issued after the edit, its release and its acquire read the *old* map, whole, only where earlier copies were still under way (address alone edited). I read it as an earlier copy's fetch putting the old map back in the cache after the acquire dropped it (an inference).
- **A map read half edited** is common there: 14.9 M mixed copies. Each was still one tile, so a copy reads its map once: no store's rows were split between two edits.
- **The missing release** fired, rarely, with four maps and traffic, when the same warp edited (177) and another (846); not from another SM, whose flag is itself a release. No earlier record had seen it.
- **After a bare `prefetch.tensormap`** (no copies in odd steps, so the edit follows the prefetch at once, with nothing that completes it) the next copies read the new map: 0 of 530 M wrong. Nothing shows that a prefetch was still under way at the acquire, so this zero is weak; without the acquire all were stale.
- The half of the stores counted `torn` without an acquire are stores through the first map whose rows a later step's store, through the same old map, covered. No other copy was torn; no wait timed out.

## Machine code

[sass-excerpts.txt](sass-excerpts.txt), by [audit.py](../../tests/map-reedit/audit.py), the same in both ptxas.

- `commit_group; wait_group.read 0` is `UTMACMDFLUSH`, `DEPBAR.LE SB0, 0x0`, for loads and stores alike; `wait_group 0` adds only `CCTL.IVALL`. FA4's own kernel has the same two instructions before its edit. The mbarrier wait is `SYNCS.PHASECHK…TRYWAIT` in its loop.
- `tensormap.replace` in global memory is `LDG.E` and `STG.E` of the words that hold the field, a whole address one `STG.E.64`. After the issue alone nothing but the copy's own register reads holds them back: the window is the machine's.
- The release is `MEMBAR.ALL.CTA`, `MEMBAR.ALL.GPU`; the acquire waits for every scoreboard, then `CCTL.E.C.LDCU.IV.DEEP`, `UTMACCTL.IV`.

## What PTX says

- "Once an asynchronous copy operation is initiated, modifying the source memory location or **tensor descriptor** or reading from the destination memory location before the asynchronous operation completes, exhibits undefined behavior" ([S:20645–20647](../../../reference/ptx-isa-9.4.txt#L20645)): the issue alone does not do, and the completion does. By its letter an edit after `wait_group.read 0`, the tile still landing, comes too early; by that letter `.read` would allow no reuse of a store's source either.
- `wait_group.read` waits until the group's operations have completed "reading from the tensormap" and "the reading from their source locations" (S:23095–23100).
- For a load that completes on an mbarrier, the bulk async-group "optionally can be used for the completion of reading of the tensormap object" (the table at S:22339–22374). Against it, a commit batches the instructions that "use bulk_group based completion mechanism" (S:23035–23038).
- The tensormap proxy's fences go one way, from the generic proxy (S:27013, S:27081–27083), and a completion's implicit fence is "generic-async" (S:20841–20843): no fence orders a map's read before a later edit.

CUTLASS's grouped GEMM waits by `commit_group`, `wait_group.read 0` (`tma_desc_wait_group`, `copy_sm90_tma.hpp`: "Wait until all TMA descriptor previously issued are safe to be modified") before it edits the maps of its operand loads, which complete on an mbarrier (`sm100_mma_array_warpspecialized.hpp`, `tensormaps_cp_fence_release`), and those of its epilogue: "Commit and wait for all TMA load/store instructions before updating the tensormap in gmem" (`sm100_epilogue_array_tma_warpspecialized.hpp`, f3fde58). CuTe: "wait until it's safe to update tensormap in global memory", then `commit_group`, `wait_group.read 0` (`tensor_utils/tensormap.py`, `update_tensormap`, 0383f97). No copy of the CUDA programming guide was found on this machine.

## What it does not show

Zeros are for this GPU, driver and two ptxas. Not run: a map edited after `cp.async.bulk.prefetch.tensor`; a multicast load; an A100 or H200; more than four maps. Copies of one launch are not independent.

## Machine, files, rerun

GPU 7, B300 SXM6 AC, driver 620.70.10, December 22, 2026, 18:36–18:43 EST, through the board, backfill; another user held 66 GB on it at 0 % utilization. Pilots from 17:53 chose the levers; a full run at 18:07, before the bare prefetches were added, gave the same zeros (0 of 14.6 G) and 368 M after the issue alone. Neither is used.

- [outputs/](outputs/): `sum.txt` ([table.py](../../tests/map-reedit/table.py): each setting with a copy not fresh, then the sums), the raw rows, packed, and `run.log`. [sha256.txt](sha256.txt).
- Rerun: [build.sh](../../tests/map-reedit/build.sh), [run.sh](../../tests/map-reedit/run.sh), about 7 minutes and 12 GB.
