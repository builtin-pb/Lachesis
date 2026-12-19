# T1582 (B300): after CUTLASS's whole-warp publication of an edited map, lane 31, acquiring the slot itself and loading through it, read the trial's map in every trial: 0 stale of 9,472,000 per build, as compiled (every tensor-map instruction after the copy waits for the copy's warp-wide store), against 99.97% stale without the acquire

**Question.** CUTLASS's Blackwell grouped GEMM (as FlashInfer, vLLM and SGLang build it) has one lane edit a shared copy of the map, `bar.warp.sync -1`, and all 32 lanes run `tensormap.cp_fenceproxy.global.shared::cta.tensormap::generic.release.gpu.sync.aligned [g], [s], 128` ([S:30249–30320](../../../reference/ptx-isa-9.4.txt#L30249)), each lane copying its own 4 bytes, then `fence.proxy.tensormap::generic.acquire.gpu [g], 128` and one lane's `cp.async.bulk.tensor` through `[g]`. The edited fields are copied by other lanes than the one that loads. Does a lane other than lane 0 (lane 31), acquiring `[g]` itself and then loading through it with no other synchronization, always read the trial's map? (The open question "publishing fields that `tensormap.cp_fenceproxy` copies from another lane" in [tensor-maps.md](../../index/tensor-maps.md).)

**Result.** Trials per row and build, over four levers of 2,368,000 trials each; a trial is stale when the tile came from the previous trial's map:

| Row | After the copy | ptxas 13.3 stale | ptxas 12.9 stale | Status |
|---|---|---:|---:|---|
| A | lane 31 acquires `[g]` and loads (question) | 0 of 9,472,000 | 0 of 9,472,000 | CO |
| B | lane 0 acquires and loads (control) | 0 of 9,472,000 | 0 of 9,472,000 | CO |
| C | lane 31 loads with no acquire (calibration) | 9,469,517 of 9,472,000 | 9,469,530 of 9,472,000 | HW+ |
| D | lane 31 acquired before the copy, loads after it (calibration) | 0 of 9,472,000 | 0 of 9,472,000 | CO, no window |
| E | all lanes acquire, lane 0 loads (CUTLASS's and T715's shape) | 0 of 9,472,000 | 0 of 9,472,000 | CO |

Every stale trial (row C) read the whole previous map, address and row count together; no trial read one field new and the other old, and none read anything else. C's current trials, 2,483 (13.3) and 2,470 (12.9), are spread over the levers (405–841 a lever). Per lever (flood warps, delay mask) C's stale count under 13.3 / 12.9: (0, 0) 2,367,480 / 2,367,591; (0, 1023) 2,367,579 / 2,367,595; (3, 0) 2,367,194 / 2,367,159; (3, 1023) 2,367,264 / 2,367,185 ([outputs](outputs/)).

So lane 31 always loaded through the trial's map, as did lane 0 and CUTLASS's own shape, while without the acquire the cached old map served almost every load (T278's and T976's lever). The zeros are compiled order, not a hardware race the test won: in both builds the copy is one warp instruction (`LDS`, then `ATOMG.E.EXCH.STRONG.GPU` of each lane's word, write scoreboard 5), and every later tensor-map instruction of that warp waits on its scoreboard: the acquire's `DEPBAR {5,4,3,2,1,0}` before `CCTL.E.C.LDCU.IV.DEEP; UTMACCTL.IV`, and, in the rows without a later acquire (C, D), the `ELECT` of the load's issue loop (wait bit 5) before `UTMALDG.2D`. A scoreboard is per warp, so lane 31's wait covers lane 0's and lane 9's words. D shows no hardware window behind that wait: with the old map invalidated before the copy and the load issued after the copy's scoreboard, no load read the old map.

For the model: as compiled by ptxas 13.3 and 12.9, a lane's acquire after the collective copy orders its load after every lane's copied word; the hardware never showed a lane reading the map before another lane's copied field.

## Program

[hardware/tests/tensormap-edit](../../tests/tensormap-edit/README.md) `test-b.cu`. One CTA per SM (148), warp 0 the trial warp, 0 or 3 flood warps streaming 16-byte global stores over 1 MiB each. Lane 0 copies the 128-byte `__grid_constant__` driver map (rank-2 u32, 4 × 32, L2 promotion 128 B) into shared memory as CUTLASS does (8× `ld.param.v2.b64` / `st.shared.v2.b64`) and the warp publishes it once into the CTA's slot (1 KiB apart). Each iteration runs rows A–E in turn, each a trial: after a random spin (0 or up to 1,023 cycles), the loading lane arms the count-one barrier (`mbarrier.arrive.expect_tx`, 512 bytes; armed first, since an arrive after the copy would wait for its stores) and prefetches the slot (the old map), lane 0 edits the shared map in CUTLASS's order (`global_address` to buffer B_j; `global_dim` 0 = 4, 1 = H, 2–4 = 1; `global_stride` 0 = 16, 1–3 = the shared address of the map), `bar.warp.sync -1`, all lanes copy it to the slot (`tensormap.cp_fenceproxy … release.gpu`), the row's acquire, and the loading lane issues a 2-D tile load of the 4 × 32 box at (0, 0) through the slot. j (of four buffers in separate allocations) and H (8, 16, 24 or 32 rows) both differ from the previous trial's, so the edit changes word 0 (copied by lane 0) and word 9 (by lane 9); the tile's tag says which buffer, its zero-filled rows which H. 4,000 iterations per launch, four launches per lever.

## SASS

[sass-excerpts.txt](sass-excerpts.txt) (`audit.py`, and each row from the copy to the load). In both builds: the copy is `LDS` then `ATOMG.E.EXCH.STRONG.GPU PT, RZ, [R80], R25` (write scoreboard 5, no separate fence instruction, as T503); rows A, B and E have `DEPBAR {5,4,3,2,1,0}`, `CCTL.E.C.LDCU.IV.DEEP`, `UTMACCTL.IV` (13.3 also `UTMACMDFLUSH`) after it; rows C and D reach `UTMALDG.2D` through an `ELECT` waiting on scoreboard 5. In every row of both builds the copy's `LDS` comes after the edit's reconvergence (`BSYNC.RECONVERGENT`, with a `WARPSYNC.ALL` near the `LDS`), as in T927. Row D's acquire precedes the copy's `LDS`.

## Run

2026-12-18, 19:11–19:13 EST, our B300 node (B300 SXM6 AC, cc 10.3, driver 620.70.10), GPU 7 through the agent board as backfill, shared with five other processes (about 120 GB in use, 44–70% utilization). ptxas 13.3.73 and 12.9.86, `sm_103a`. Outputs, binaries and SASS are hashed in [sha256.txt](sha256.txt); the binaries and full SASS are kept on the node.

## Caveats

- Compiled order: no ptxas we have issues the acquire or the load before the copy's scoreboard clears, so the hardware question (a lane's acquire racing another lane's copied word) is not reachable from this shape. A form that left the copy's store pending at the load could not be built from PTX here.
- One machine; no H200 run. One CTA's warp per SM; the flood and delay levers changed nothing.
- The calibration fires by the cached map (T278), not by a late copied word; no row shows a window after the copy's scoreboard (D).

Status: CO (A, B, D, E: 0 stale) · HW+ (C, the calibration) · B only · ptxas 13.3.73 and 12.9.86.
