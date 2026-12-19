# T1583 (B300): a rank-2 map edited as CUTLASS edits it, `global_dim` 2–4 set to 1 and `global_stride` 1–3 set to the map's shared address, loaded tiles identical to the unedited map's and to those of a map with only the in-rank edits, and in-rank changes took effect: 0 mismatched of 12,288 elements in every row and build

**Question.** CUTLASS's Blackwell grouped GEMM copies the 128-byte rank-2 parameter map whole into shared memory and edits it with `tensormap.replace` for every ordinal: `global_dim` 0–4, those past the rank set to 1, and `global_stride` 0–3, those past the rank set to a garbage value, the map's own shared address ([S:23100–23400](../../../reference/ptx-isa-9.4.txt#L23100) names ordinals 0–4 valid for any rank). After the whole-warp `tensormap.cp_fenceproxy` and the acquire, is a 2-D tile loaded through it identical to one loaded through the unedited map, and through a map with only the in-rank edits? And do in-rank edits take effect alongside?

**Result.** Per row, three 64 × 64 bf16 tiles (origins (0, 0), (64, 64), (0, 96), the last half past the tensor's rows) against the tiles the row's tensor predicts:

| Row | Map | ptxas 13.3 | ptxas 12.9 | Status |
|---|---|---|---|---|
| param | the driver's map, the kernel parameter (reference) | 0 of 12,288 | 0 of 12,288 | HW+ |
| copy | copied whole, published, no edit | 0, identical to param | 0, identical to param | HW+ |
| inrank | address, dims 0–1 and stride 0 rewritten with their own values | 0, identical to param and copy | 0, identical to param and copy | HW+ |
| past | inrank plus dims 2–4 = 1 and strides 1–3 = the map's shared address (question) | 0, identical to param, copy and inrank | 0, identical to param, copy and inrank | HW+ |
| newinrank | in-rank fields changed to another tensor (64 × 100, 128-byte rows) | 0 | 0 | HW+ |
| newpast | newinrank plus the past-rank edits (control that edits take effect) | 0, identical to newinrank | 0, identical to newinrank | HW+ |

The published maps ([outputs](outputs/)) differ from the copy only where the edits wrote: past sets words 4–6 (strides 1–3, stored as the byte stride over 16) to 0x40, the shared address 0x400 over 16; dims 2–4 = 1 are stored as 0 (the field holds the extent less one), the driver's own value, so they change no byte; newinrank changes words 0, 3, 8 and 9 (address, stride 0, dims 0 and 1). Words 16 and 18, the driver's size fields, are untouched by every edit.

So CUTLASS's past-rank writes are harmless for a rank-2 map on this machine: the strides past the rank hold garbage and the loaded tiles are bit-identical to the unedited map's, while the in-rank edits, made alongside them, take effect exactly.

## Program

[hardware/tests/tensormap-edit](../../tests/tensormap-edit/README.md) `test-c.cu`. One warp, one launch per row. The driver map (`cuTensorMapEncodeTiled`: rank-2 bf16, 128 × 128 with 256-byte rows, box 64 × 64, 128-byte swizzle, L2 promotion 128 B) is the `__grid_constant__` parameter. Lane 0 copies it into a 128-aligned shared map (8× `ld.param.v2.b64` / `st.shared.v2.b64`), applies the row's edits in CUTLASS's order (address, dims 0–4, strides 0–3), then `bar.warp.sync -1`, all lanes `tensormap.cp_fenceproxy … release.gpu` into a global slot and `fence.proxy.tensormap::generic.acquire.gpu [slot], 128`, and lane 0 loads the three tiles through the slot (param: through the parameter) on a count-one barrier, bounded by a trap after about 2 s (never reached). The host checks every element at its 128-byte-swizzle place and compares the rows' tiles byte for byte.

## SASS

[sass-excerpts.txt](sass-excerpts.txt): in both builds the publication is `ATOMG.E.EXCH.STRONG.GPU` (write scoreboard 5), then `DEPBAR {5,4,3,2,1,0}`, `CCTL.E.C.LDCU.IV.DEEP`, `UTMACCTL.IV`, and the load `UTMALDG.2D`.

## Run

2026-12-18, 19:12 EST, our B300 node (B300 SXM6 AC, cc 10.3, driver 620.70.10), GPU 7 through the agent board as backfill, shared with five other processes. ptxas 13.3.73 and 12.9.86, `sm_103a`. Outputs, binaries and SASS are hashed in [sha256.txt](sha256.txt); the binaries and full SASS are kept on the node.

## Caveats

- A 2-D load supplies no coordinate past the rank, so the test cannot tell a hardware that ignores strides 1–3 from one that multiplies them by a zero coordinate; either way the tile is the same. Dims past the rank set to 1 change no byte, so only the strides are tested.
- Rank 2 only, one element type and swizzle; one machine, no H200 run.

Status: HW+ (every row) · B only · ptxas 13.3.73 and 12.9.86.
