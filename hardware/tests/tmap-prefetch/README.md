# TMAP-PREFETCH

Does `cp.async.bulk.prefetch.tensor` access its box? PTX calls it a hint that "may initiate an asynchronous prefetch of tensor data ... to the L2 cache" ([S:22830–22831](../../../reference/ptx-isa-9.4.txt#L22830)) and "a weak memory operation" ([S:22925](../../../reference/ptx-isa-9.4.txt#L22925)); a front end that reads it as the map's prefetch with no access to the box (D-TPF) assumes it neither faults on the box nor changes a value any read sees. Three questions, each beside calibrations meant to fire in the same run. Results: [T1641](../../b300-2026-12-18/T1641/README.md).

All kernels are in `tpf.cu`, compiled once to PTX ISA 8.8 (nvcc 12.9, `-arch=sm_103a`) and assembled by each ptxas or by the driver's JIT (`harness.cpp` loads PTX through `cuLink`), so every toolchain runs the same PTX. The prefetch is the corpus form `cp.async.bulk.prefetch.tensor.{3d,4d}.L2.global.tile [tmap, {coords}]`, no cache hint.

## Fault rows (Q1)

One warp, one operation, one row per process (a fault ends the context). Global memory and anchors as in [tmap-bounds](../tmap-bounds/README.md): `edge` maps only the first of two granules (Edge, the first never-mapped byte), `low` only the second (Low, the first mapped byte after a never-mapped granule), `twin` both. The tensor is u32 (64, 16, 2) at rank 3 or (64, 16, 2, 1) at rank 4, rows 256 bytes, slices 4 KiB; the box is one slice (64 × 16, 4 KiB). Geometries: `in` (base at the anchor, box slice 0), `oob` (base at the anchor, box at slice 2, wholly out of bounds), `split` (base 4 KiB below the anchor, box slice 1 at the anchor, in bounds).

| Row | Role | Operation, anchor, geometry |
| --- | --- | --- |
| `pf.twin-in`, `pf.twin-oob`, `pf.twin-split` | ctl | prefetch over mapped memory |
| `pf.unmapped-in` | q | prefetch; Edge, `in`: tensor and box never mapped, box in bounds |
| `pf.unmapped-oob` | q | prefetch; Edge, `oob`: base never mapped, box wholly out of bounds |
| `pf.box-unmapped` | q | prefetch; Edge, `split`: base and slice 0 mapped, the in-bounds box never mapped |
| `pf.base-unmapped` | q | prefetch; Low, `split`: base and slice 0 never mapped, the in-bounds box mapped |
| `ld.twin-in` | ctl | tile load (`cp.async.bulk.tensor` to shared, mbarrier) over mapped memory; first and last word checked |
| `ld.unmapped-in`, `ld.unmapped-oob`, `ld.box-unmapped` | cal | the tile load of the matching prefetch question's map and box |
| `ld.base-unmapped` | obs | the tile load of `pf.base-unmapped`'s map and box |
| `tmapf.mapped` | ctl | `prefetch.tensormap` of the global map slot (a live map) |
| `tmapf.unmapped` | cal | `prefetch.tensormap` of Edge (T973) |

Each row runs with the map in `.param` space (`__grid_constant__ const CUtensorMap`, its generic address by `cvta.param`, the corpus form) and in a global slot acquired by `fence.proxy.tensormap::generic.acquire.gpu`. A prefetch row issues four prefetches of its box and spins 50 µs before finishing. Since a prefetch's fault may be reported after the kernel's completion event (`tmapf.unmapped`'s is: `deferred-fault`), every completed row is followed by `cuCtxSynchronize` and one more launch; an error there is `deferred-fault:<error>`. A completed row then copies all three reservations back: `check=ok` means lane 0 finished, nothing timed out, a load's first and last words were right and no mapped word changed. `go.sh` runs all rows at both ranks with `.param` maps and the rank-3 rows with global maps under the `FULL` toolchain (13.3), and under the others the `.param` prefetch rows at both ranks with the rank-3 loads and `tmapf` rows, the rank-3 calibration standing for rank 4. A question row's fault counts only beside its control completing `check=ok` and its calibration faulting with the same error (`fault-summary.txt`); after any row that does not complete, a healthy load must complete or the run stops. Faulting rows leave Xid lines in the kernel log, recorded as `xid=` (as in tmap-bounds).

## Race rows (Q2, Q3)

A 4D u32 tensor (64, 16, T = 128, P = 64), rows 256 bytes, every word zero before each launch, and L2 flushed by streaming 1 GiB (L2 is 126.5 MiB): pair p's trial t owns the fresh 4 KiB box (0, 0, t, p). Writer CTA p and reader CTA 64 + p, one warp each, one CTA per SM (120 KiB of shared memory each); no pair shares a TPC. Per trial: the reader's pre-step, a rendezvous on a relaxed counter, the writer's random delay (0–4,095 cycles) and four rounds of stores to all 1,024 words (rounds 1 and 3 `st.relaxed.gpu`, 2 and 4 weak `st.global`), then `__syncwarp` and lane 0's flag `st.release.gpu` (`st.relaxed.gpu` in `cal3_relaxed`); the reader's mid-step, then every word read by a plain `ld.global` and by a tile load (after `fence.proxy.async.global`), each compared with round 4's value. After the launch the host checks every word's final value (`end_state_bad`).

| Row | Role | Reader's pre-step; mid-step |
| --- | --- | --- |
| `q2_race` | q (Q2) | none; loop {4 prefetches of the box, `ld.acquire.gpu` flag} until the flag, so prefetches issue throughout the writer's stores |
| `cal2_l1` | cal (Q2) | `ld.global.ca` of every word (L1 holds the zeros); loop {4 prefetches, `ld.relaxed.gpu` flag}; the plain reads are `ld.global.ca` |
| `q3_pf` | q (Q3) | one prefetch before the rendezvous; `ld.acquire.gpu` poll |
| `q3_pf_late` | q (Q3) | as `q3_pf`, the writer waiting 40,000 cycles more, so the prefetch's fill has landed (the warm rows) before the stores |
| `q3_nopf` | ctl | no prefetch; `ld.acquire.gpu` poll |
| `q3_cg` | ctl | `ld.global.cg` of every word (an ordinary read leaves the zeros in L2); `ld.acquire.gpu` poll |
| `cal3_early` | cal (Q3) | one prefetch; the tile load issued right after the rendezvous, before the poll |
| `cal3_relaxed` | cal (Q3) | as `q3_pf`, the writer's flag relaxed with no fence |

Stale words are counted by kind: zero (the value before the launch), an earlier round of the trial, or other; `prefetches_after_rendezvous` counts the reader's prefetches during the mid-step. Rows alternate launch by launch in one process per toolchain.

## Warm rows

Whether the prefetch fetches at all: after a flush, one thread prefetches a fresh box (`pf`), prefetches its 32 lines by `prefetch.global.L2` (`l2pf`), reads them once (`hot`) or does nothing (`none`), spins 20 µs, then times 32 dependent `ld.global.cg` loads, one per line. Every mode reads the same box in an iteration, flushed before each.

## Running

On a node with a B300, naming it in `CUDA_VISIBLE_DEVICES` and a new results directory in `OUT`:

```sh
CUDA_VISIBLE_DEVICES=<GPU> OUT=<new directory> bash go.sh
```

`TOOLCHAINS` (default `13.3 12.9 jit`), `FULL` (13.3), `PHASES` (`fault race warm`), `LAUNCHES` (200 per race row) and `WARM` (64 iterations) select the work; `NVCC` (12.9) makes the PTX. `go.sh` refuses to run beside an MPS control daemon, under which a deliberate fault could end other clients' work, and logs every compute process on the GPU before each phase; it writes only under `OUT`: `fault-results.txt` and `fault-summary.txt`, `race-<toolchain>.txt`, `warm-<toolchain>.txt`, `sass-tma.txt` (every function's tensor-memory-access instructions), `logs/` (each row's output and each cubin's SASS) and `sha256.txt`. The fault phase takes about 4 minutes, a race row about 40 ms per launch, the warm phase seconds.
