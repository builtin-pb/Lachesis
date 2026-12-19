# T1581 (B300): FA4's partial copy of a tensor map; with the slot's upper 64 bytes the driver map's own, FA4's edits, release, acquire and prefetch loaded every tile exactly (0 mismatched of 32,768 elements, both builds); the rows with other upper halves were not run (no GPU free of other users; a shared-GPU follow-up refused by the session's permission check)

**Question.** FA4's variable-length attention (`vllm-fa4-mla-ctx-split-fwd.ptx`) has an elected lane copy only the first 64 bytes of the 128-byte `__grid_constant__` map (4× `ld.param.v2.b64`, 2× `st.global.v4.b64`) into a 128-byte global workspace slot that torch allocates, so the slot's upper 64 bytes are whatever the allocator left; it then edits the slot (`tensormap.replace.tile.{global_address, global_dim 0–4, global_stride 0–3}.global`), releases (`fence.proxy.tensormap::generic.release.gpu`), acquires (`fence.proxy.tensormap::generic.acquire.gpu [slot], 128`), prefetches, and loads tiles through the slot. Driver maps differ from zero-seeded ones only in words 16 and 18, word 16 the box's byte count, both in the upper half (T1069, T1120, T1125). Does the hardware read the upper 64 bytes of such a map?

**Result.** Per row: the slot's upper half, and the eight tiles loaded (four sequences, two origins each, one half past the sequence's rows):

| Row | Slot's upper 64 bytes | ptxas 13.3 | ptxas 12.9 | Status |
|---|---|---|---|---|
| whole | the parameter map's own (control: a whole copy) | correct, 0 of 32,768 mismatched | correct, 0 of 32,768 mismatched | HW+ |
| zeros | 0 (a fresh allocation, memset 0) | not run | not run | not run |
| other | the upper half of a driver map of another element type and box (f32, 32 × 8, no swizzle: word 16 = 0x400, word 18 = 0x10, against 0x2000 and 0x400) | not run | not run | not run |
| ff | 0xFF bytes | not run | not run | not run |
| random | xorshift bytes | not run | not run | not run |

In the `whole` row every tile matched its sequence's tensor at its 128-byte-swizzle place, the rows past the sequence zero-filled, none from the parameter map's tensor; the slot after the run held the last sequence's address, dims and strides (words 0–12) and the driver's words 16 and 18 (0x2000, 0x400) untouched ([outputs](outputs/)).

The other four rows may fault the device, so they were to run each in its own process only on a GPU no one else was using; at each of four checks between 19:00 and 19:18 EST (`nvidia-smi --query-compute-apps`) every one of the eight GPUs had two to eight other users' processes, so they did not run. A follow-up at 20:12 EST, with the rule widened to a board-compliant shared GPU, found no booking or exclusive hold and chose GPU 4 (seven other processes, 37 GB of 275 GB in use, 0% utilization), but the session's permission check refused launching the four possibly faulting rows on a shared GPU, so they did not run then either. `./run.sh row OUT ROW` runs one in about two seconds. For `zeros`, prior evidence exists: T1069's zero-seeded device maps equal the driver's maps with words 16–31 zero (lower halves equal except, in its L2-promotion row, word 2) and loaded exactly at ranks 1–3 (T1120, T1125: 4 and 5), so a valid lower half with a zero upper half has loaded right on this machine, in that shape, not FA4's.

## Program

[hardware/tests/tensormap-edit](../../tests/tensormap-edit/README.md) `test.cu`. The parameter map (`cuTensorMapEncodeTiled` through `cudaGetDriverEntryPointByVersion`, as T1069): rank-3 bf16, 64 × 256 × 4, box 64 × 64 × 1, 128-byte swizzle, L2 promotion 128 B (CuTe's default). The host allocates the slot, writes the row's upper half and leaves the lower half zero. One warp: the elected lane copies the map's first 64 bytes into the slot, then `bar.warp.sync -1; fence.acq_rel.cta`; per sequence (rows 256, 200, 130, 72; two heads; each in its own allocation) the elected lane runs `cp.async.bulk.commit_group; cp.async.bulk.wait_group.read 0`, `bar.warp.sync -1`, FA4's ten edits in FA4's order (`global_dim` 3 and 4 = 1, `global_stride` 2 and 3 = 0 past the rank), `bar.warp.sync -1`, all lanes release, acquire and prefetch, and lane 0 loads two tiles (`cp.async.bulk.tensor.3d.shared::cta.global.tile.mbarrier::complete_tx::bytes`, origins (0, 0, h) and (0, rows − 32, h′); FA4's `.L2::cache_hint` left out) on a count-one barrier armed for 8,192 bytes, bounded by a trap after about 2 s. Before each load, lane 0 writes its position to mapped host memory with a system fence, so a faulting row names the load it stopped at; these marks are the harness's, not FA4's.

## SASS

[sass-excerpts.txt](sass-excerpts.txt). In both builds the 64-byte copy is two `STG.E.ENL2.256` of constant-bank reads; the global edits are plain `LDG`/`STG` read-modify-writes (word 7, which holds each stride's high bits, four times); the release is `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR`; the acquire `DEPBAR {5,4,3,2,1,0}; CCTL.E.C.LDCU.IV.DEEP; UTMACCTL.IV` (13.3 also `UTMACMDFLUSH`); the prefetch `UTMACCTL.PF`; the load `UTMALDG.3D`.

## Run

2026-12-18, 19:12 EST, our B300 node (B300 SXM6 AC, cc 10.3, driver 620.70.10), GPU 7 through the agent board as backfill, shared with five other processes: the `whole` row. The other rows' GPU checks, processes per GPU 0–7: 19:18 EST 2, 6, 7, 5, 8, 4, 2, 6; 20:12 EST 2, 6, 6, 5, 7, 4, 2, 4 (no booking; GPU 6 held by a backfill run; none free of other users), when the run on GPU 4 was refused by the session's permission check. ptxas 13.3.73 and 12.9.86, `sm_103a`. Outputs, binaries and SASS are hashed in [sha256.txt](sha256.txt); the binaries and full SASS are kept on the node.

## Caveats

- Unanswered: whether the hardware reads the upper half. The control shows only that the test sees FA4's edits take effect.
- One map shape (rank 3, bf16, 128-byte swizzle) and one machine.

Status: HW+ (whole) · not run (zeros, other, ff, random: no GPU free of other users; the shared-GPU follow-up refused) · B only · ptxas 13.3.73 and 12.9.86.
