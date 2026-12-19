# T1641 (B300): `cp.async.bulk.prefetch.tensor` never faulted on never-mapped memory, in bounds or out, and changed no value a later read or tile load saw: HW0 cal.

**Question.** D-TPF (`prefetchTensor` in `Lachesis/Front/Async.lean`) reads `cp.async.bulk.prefetch.tensor` as the tensor map's prefetch with no access to its box, where PTX calls the instruction a hint that "may initiate an asynchronous prefetch of tensor data ... to the L2 cache" ([S:22830–22831](../../../reference/ptx-isa-9.4.txt#L22830)) and "a weak memory operation" ([S:22925](../../../reference/ptx-isa-9.4.txt#L22925)). Does "no access to the box" hold on the B300? Three questions, in the corpus form `cp.async.bulk.prefetch.tensor.{3d,4d}.L2.global.tile [tmap, {coords}]`:

1. **Fault.** Does a prefetch fault when its box, or its tensor's base, lies in never-mapped memory, in bounds or out of bounds?
2. **Writes racing the prefetch.** While a CTA on another SM stores (weak and relaxed) to the box's words, the reader prefetches the box again and again; after a release/acquire hand-off, does every later plain `ld.global` and tile load see the writer's final values, and does memory hold them after the kernel?
3. **A later copy's value.** The reader prefetches the box (so L2 holds it), then the writer stores new values and releases a flag; after the reader's acquire, does a tile load of the box ever return pre-write values?

**Result.** No prefetch faulted, no plain read or tile load after the hand-off was stale, and no final value was lost, while each question's calibration fired in the same run (for Q3, one of its two).

Q1, outcome per toolchain (`.param` map at ranks 3 and 4 unless noted; ptxas 13.3 also with a global map at rank 3); every row its own process:

| Row: box and tensor | Role | ptxas 13.3 `.param` 3D, 4D; global 3D | ptxas 12.9 `.param` 3D, 4D | driver JIT `.param` 3D, 4D | Status |
|---|---|---|---|---|---|
| `pf.unmapped-in`: tensor and in-bounds box never mapped | q | complete ×3 | complete ×2 | complete ×2 | **HW0 cal.** |
| `pf.unmapped-oob`: base never mapped, box wholly out of bounds | q | complete ×3 | complete ×2 | complete ×2 | **HW0 cal.** |
| `pf.box-unmapped`: base mapped, in-bounds box never mapped | q | complete ×3 | complete ×2 | complete ×2 | **HW0 cal.** |
| `pf.base-unmapped`: base never mapped, in-bounds box mapped | q | complete ×3 | complete ×2 | complete ×2 | HW0 uncal. (its tile load completes too) |
| `ld.unmapped-in`, `ld.unmapped-oob`, `ld.box-unmapped`: the tile load (`cp.async.bulk.tensor` to shared) of the same map and box | cal | fault ×3 each (`CUDA_ERROR_ILLEGAL_ADDRESS`, Xid 31) | fault (3D) | fault (3D) | HW+ |
| `tmapf.unmapped`: `prefetch.tensormap` of the never-mapped byte (T973) | cal | fault ×2 (reported at the synchronize after the kernel's completion event) | fault | fault | HW+ |
| `pf.twin-in`, `pf.twin-oob`, `pf.twin-split`, `ld.twin-in`, `tmapf.mapped`: the same over mapped memory | ctl | complete, `check=ok` | complete, `check=ok` | complete, `check=ok` | |
| `ld.base-unmapped`: `pf.base-unmapped`'s load | obs | complete, correct words ×3 | complete (3D) | complete (3D) | |

Every completed row passed `check=ok`: lane 0 finished, a later `cuCtxSynchronize` and launch succeeded, and no word of the three reservations changed. The kernel log holds no Xid line from any of the 49 prefetch-row processes, and one Xid 31 (`FAULT_PDE`) from each of the 19 calibration processes, its address the first never-mapped byte in all 19 ([xid-check.txt](outputs/xid-check.txt)).

Q2 and Q3, stale words per toolchain, plain `ld.global` / tile load (run 3: 3,276,800 trials and 3,355,443,200 words per read kind, row and toolchain; 64 writer–reader pairs on 128 SMs):

| Row | Role | ptxas 13.3 | ptxas 12.9 | driver JIT | Status |
|---|---|---:|---:|---:|---|
| `q2_race`: about 42 prefetches per trial between the rendezvous and the flag, through the writer's stores; `ld.acquire.gpu` | q | 0 / 0 | 0 / 0 | 0 / 0 | **HW0 cal.** |
| `cal2_l1`: L1 holds the words (`ld.global.ca` before), relaxed poll, `ld.global.ca` reread | cal | 3,325,846,294 / 0 | 3,326,151,459 / 0 | 3,340,252,141 / 0 | HW+ |
| `q3_pf`: one prefetch before the rendezvous, writer's delay 0–4,095 cycles | q | 0 / 0 | 0 / 0 | 0 / 0 | **HW0 cal.** |
| `q3_pf_late`: the same, writer's delay 40,000 cycles longer (the fill has landed) | q | 0 / 0 | 0 / 0 | 0 / 0 | **HW0 cal.** |
| `q3_nopf`: no prefetch | ctl | 0 / 0 | 0 / 0 | 0 / 0 | |
| `q3_cg`: an ordinary `ld.global.cg` of every word before the rendezvous | ctl | 0 / 0 | 0 / 0 | 0 / 0 | |
| `cal3_early`: the tile load issued right after the rendezvous, before the acquire | cal | 0 / 3,355,244,024 | 0 / 3,355,137,078 | 0 / 3,355,258,542 | HW+ |
| `cal3_relaxed`: the writer's flag relaxed, no fence | cal | 0 / 0 | 0 / 0 | 0 / 0 | never fired |

Every stale word in the calibrations held 0 (the value before the launch) or, in `cal3_early`, an earlier round (401,195–439,093 words); none held anything else. After every launch every word of the 32 MiB tensor held the writer's last value (0 bad words in 3,200 launches per toolchain; no timeouts). Runs 1 and 2 (200 and 400 launches of every row but `q3_pf_late`; run 2's PTX for them is run 3's, run 1's lacks the prefetch count in `q2_race` and `cal2_l1`) gave the same zeros and calibration rates within half a percentage point.

The prefetch does fetch: 20 µs after it, 32 dependent `ld.global.cg` loads over the box's 32 lines took about as long as after 32 `prefetch.global.L2` (within 1.5%) and far less than a cold read, in every one of 128 boxes and every toolchain (13.3, cycles median, [summary](outputs/summary-race-warm.txt)):

| Box's L2 home from SM 142 | nothing (`none`) | tensor prefetch (`pf`) | 32 line prefetches (`l2pf`) | read once before (`hot`) |
|---|---:|---:|---:|---:|
| near (64 boxes) | 20,866 (min 20,084) | 9,826 (max 10,561) | 9,709 | 9,765 |
| far (64 boxes) | 32,973 (min 31,585) | 21,799 (max 22,635) | 21,652 | 9,974 |

So "no access to the box" holds on the B300 as far as a program can see: no fault (the hardware drops the prefetch of a never-mapped box or base silently, where the tile load of the same box faults), and values unchanged. Physically the box is read: a mapped box lands in L2.

## Program

[`hardware/tests/tmap-prefetch/`](../../tests/tmap-prefetch/README.md): `tpf.cu` compiled once by nvcc 12.9 to PTX ISA 8.8 for `sm_103a`, assembled by ptxas 13.3 and 12.9, and JIT-compiled by the driver (`cuLink`) from the same PTX; `harness.cpp` (driver API); `go.sh`.

- **Fault rows.** One warp; global memory as in [tmap-bounds](../../tests/tmap-bounds/README.md): reservations of two 2 MiB granules with one or both mapped, so a never-mapped page lies right after (`edge`) or before (`low`) a mapped one. The tensor is u32 (64, 16, 2) or (64, 16, 2, 1), rows 256 bytes, slices 4 KiB, the box one slice. Lane 0 issues four prefetches of its box and spins 50 µs; the host then waits for the kernel, synchronizes, launches once more and copies every reservation back. The map is a `__grid_constant__ const CUtensorMap` (in `.param`, addressed by `cvta.param`, as the corpus passes maps) or a copy in a global slot acquired by `fence.proxy.tensormap::generic.acquire.gpu`, both encoded by `cuTensorMapEncodeTiled`. ptxas 13.3 ran every row at both ranks with `.param` maps and at rank 3 with global maps; 12.9 and the JIT ran the `.param` prefetch rows at both ranks with rank-3 loads, the rank-3 calibration standing for rank 4 (19 deliberate faults in all, on a shared GPU).
- **Race rows.** A 4D u32 tensor (64, 16, 128, 64): pair p's trial t owns the fresh 4 KiB box (0, 0, t, p), zero before each launch, L2 flushed by streaming 1 GiB (L2 is 132,644,864 bytes). Writer CTA p and reader CTA 64 + p, one warp each, one CTA per SM by 120 KiB of shared memory; no pair shares a TPC (pairs in [race-13.3.txt](outputs/race-13.3.txt)). Per trial: a rendezvous on a relaxed counter, the writer's random delay, four rounds of stores to all 1,024 words (rounds 1 and 3 `st.relaxed.gpu`, 2 and 4 weak), `__syncwarp`, lane 0's `st.release.gpu` flag; the reader's step (the table), then all 1,024 words by plain `ld.global` and by one tile load after `fence.proxy.async.global`, each compared with round 4's value. Rows alternate launch by launch. The 4 KiB boxes alternate between the two L2 homes by an address hash (the warm rows: 64 of 128 consecutive boxes far from SM 142), so every pair's trials cover both.
- **Warm rows.** One thread, a fresh box flushed from L2 before each mode, 20 µs after the mode's step, a timed dependent chain of 32 `ld.global.cg` loads, one per line.

## Calibrations, and why the zeros are the hardware's

**Q1.** The tile loads of the same maps and boxes faulted in every build and map kind they ran in, with `CUDA_ERROR_ILLEGAL_ADDRESS` and Xid 31 at the never-mapped page, so the memory is unreadable there and a fault is reported; `tmapf.unmapped` (T973) faulted too, but only at the synchronize after the kernel's completion event, so a prefetch's fault can surface late, which the harness's synchronize and second launch cover. Each prefetch is in every build's SASS ([sass-excerpts.txt](sass-excerpts.txt)): four unpredicated `UTMAPF.L2.3D [URc], [URm]` or `UTMAPF.L2.4D` (coordinates, map; the `.param` map's address from the constant bank, the global one after the acquire's `CCTL.E.C.LDCU.IV.DEEP; UTMACCTL.IV`, to which 13.3 and the JIT add `UTMACMDFLUSH`), identical under ptxas 13.3, 12.9 and the JIT (13.5.41). The tile loads are `UTMALDG.3D`/`.4D`, `prefetch.tensormap` is `UTMACCTL.PF`. `ld.base-unmapped` (an in-bounds load of a mapped box whose base page is never mapped) completed with the right words, so an in-bounds tile load does not touch its base's page, unlike a wholly out-of-bounds one (T1435).

**Q2.** `cal2_l1` reads the same words after a relaxed poll with `ld.global.ca` (`LDG.E.STRONG.SM`, which allocates in L1) and found 99.1–99.6% of them stale, all zero: the harness sees a stale value when one is served. In `q2_race` the reader issues 4 prefetches per poll iteration (`UTMAPF.L2.4D` in a loop with the poll's `LDG.E.STRONG.GPU; CCTL.IVALL`), about 42 per trial between the rendezvous and the flag's sighting, across the writer's stores; `UTMAPF` sets no scoreboard and nothing waits for a prefetch, so no compiled instruction orders a prefetch's L2 fill against the other SM's stores. The writer's code keeps all 128 box stores per lane (64 `STG.E`, 64 `STG.E.STRONG.GPU`) before `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR` and the flag's `STG.E.STRONG.GPU` in every build.

**Q3.** `cal3_early`, the same shape with the tile load issued before the acquire, read pre-write values in 99.99% of trials (3,276,608 of 3,276,800 under 13.3): stale tile-load values occur and are counted in this shape. In `q3_pf` the prefetch (`UTMAPF`) precedes the rendezvous's `REDG` and nothing waits for it; the tile load follows the poll's `LDG.E.STRONG.GPU; CCTL.IVALL` and `FENCE.VIEW.ASYNC.G; MEMBAR.ALL.CTA; FENCE.VIEW.ASYNC.S`, PTX's order, so the question is only whether a line the prefetch filled shadows the newer data. In `q3_pf_late` the fill has landed before the stores (the warm rows show a box resident 20 µs after its prefetch; the writer waits 40,000 cycles more, about 20 µs at 2,032 MHz). `cal3_relaxed` (no release) never fired, so the zeros rest on `cal3_early` alone.

## What it does not show

- Never-mapped (reserved, unbacked) memory only: not freed, protected, peer or host memory, and no maps whose fields are themselves invalid. A completed prefetch shows no reported fault, not that no translation was attempted: the hardware fills L2 for mapped boxes (the warm rows) and drops the never-mapped ones without a fault.
- By PTX's text `q2_race`'s prefetches race with the writer's stores (a weak memory operation unordered with them, S:22925): the zeros are evidence about this machine, not a PTX guarantee, which is D-TPF's departure. Likewise, `cal2_l1` and `cal3_early` read racing words by design and decide nothing.
- The warm table splits boxes by L2 distance: after an ordinary read by the SM, a far-homed box reads at near latency (`hot`), after a prefetch at far-L2 latency, so the prefetch fills the box's home and, by this reading of latencies, leaves no copy near the reader; `q3_cg` covers a near copy of old values left by an ordinary read (also 0).
- One machine, u32 words, 4 KiB boxes, no cache hint, `.L2::evict_last`, im2col, gather4 or override forms, no multicast, no cluster launches; the race rows' pairs are fixed by CTA index (64 pairs, SM ids listed). No litmus file is part of this record.
- The GPU was shared: five other processes (about 25 GB, unregistered on the board) and another helper's runs. The race rows rest on no timing and had no timeouts; the warm rows' latency classes did not overlap.

## Machine, runs, files

One B300 SXM6 AC (148 SMs, L2 132,644,864 bytes), driver 620.70.10, GPU 2 through the agent board (backfill), December 18, 2026 (EST): ptxas 13.3.73 and 12.9.86, the driver's JIT 13.5.41; host harness and `cuobjdump` from CUDA 13.3.

- Run 1, 18:58–19:06 (board entry `…-20261218-185806-small-kernel-probes`): every fault row (`go.sh` defaults), and race and warm rows at 200 and 64. Its `tpf.cu`, `harness.cpp` and `go.sh` preceded the race and warm additions (`q3_pf_late`, the prefetch count, `hot` read in-kernel); its fault kernels' PTX is identical to the final build's function by function, and the fault path of the harness and script did not change ([sha256.txt](outputs/sha256.txt) has both).
- Run 2, 19:08–19:15 (`…-190748-…`): race rows at 400 launches, warm at 128 (before `q3_pf_late`).
- Run 3, 19:15–19:22 (`…-191457-…`): the final sources, `PHASES='race warm' LAUNCHES=400 WARM=128`: the race and warm numbers above. Smoke runs at 18:53 and 18:57 (`…-185322-…`, `…-185644-…`) exercised the controls and the race and warm rows.
- [outputs/](outputs/): `fault-results.txt` and `fault-summary.txt` (run 1, each row with its outcome and `xid=`), `xid-check.txt`, `race-<toolchain>.txt` and `warm-<toolchain>.txt` (run 3; per-box samples for 13.3), `summary-race-warm.txt`, `sha256.txt`. [sass-excerpts.txt](sass-excerpts.txt): the fault kernels whole and the race and warm kernels' prefetch, copy, fence, flag and load lines, per toolchain. Raw logs, cubins and full disassembly: `<hw-outputs>/t1641/tpf.tar.zst` (SHA-256 `c66140cfe2c6b3494d4a275ef309dfec5c0c8c2709b20579f65f4bcdc0bc0d4e`).
- Rerun, on one GPU taken through the board: `CUDA_VISIBLE_DEVICES=<GPU> OUT=<new directory> bash hardware/tests/tmap-prefetch/go.sh`, and `PHASES='race warm' LAUNCHES=400 WARM=128` for run 3.

**Earlier records.** T973: `prefetch.tensormap` of an unmapped address faults, plain prefetches never do ([accesses.md](../../index/accesses.md)). T1434, T1435: a wholly out-of-bounds tile load faults when its tensor's base page is never mapped ([tensor-maps.md](../../index/tensor-maps.md)). T974, T975: an L1 prefetch never left an old line for a later load, uncalibrated.
