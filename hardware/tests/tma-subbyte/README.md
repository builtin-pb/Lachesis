# tma-subbyte: which bytes a tensor copy moves through a map of 4-bit elements, and where a store ends

**Question.** PTX's tensors have sub-byte element types (S:4395), `.b4x16` "copied as is" (S:4416–4417), and give a copy's coordinates in elements (S:4497–4500), its box a size and an address multiples of 16 bytes (S:4488–4489). They do not say which bytes a coordinate that is no whole byte names. `fi-mm-fp4-cutedsl` loads its operands through such maps.

**Reading, written before the first run.** A map of 4-bit elements (the driver's `CU_TENSOR_MAP_DATA_TYPE_16U4_ALIGN8B`) copies what the 8-bit map of the same bytes copies, at half the first coordinate; the first coordinate, the tensor's width and the box's count elements, the rows and swizzle are bytes', out-of-bounds bytes are zeros, the credit is the box's bytes. It must fail as "the coordinate counts bytes" in every row that separates the two.

**Modes** ([test.cu](test.cu); one CTA of 128 threads, driver-encoded maps, every byte of a 16 KiB shared window or of the global buffer and its guards compared):
- `load1-*`, `load2-*`, `store1-*`, `store2-*` for `u4` and the control `u8`: 1D and 2D tiles; rows of 16, 64 and 128 bytes unswizzled and up to the span under 32-, 64- and 128-byte swizzles; tensors 448, 434 and 433 bytes wide; shared side at 1024 and 1152; boxes inside, across and past the upper edges, and for loads across and below the lower ones.
- `edge`: 2D stores across a tensor's edge at 408 to 432 bytes of its 448-byte rows, elements of 1, 2, 4 and 8 bytes. Added after the first run, in which stores of both element sizes wrote past an edge that is no multiple of 16 bytes; that run's reading (`exact`) is kept as the alternative.
- `ends-2d`, `ends-3d`, `ends-im2col`: the same question at every swizzle, the 32-byte atom too, at rank 3, through `.im2col_no_offs`, and for boxes across or wholly past an outer axis ([T1721](../../b300-2026-12-21/T1721/README.md)); the alternatives are the exact end and a multiple of 32 bytes.
- `modes`: one gather4 and one im2col load through a 4-bit map against the 8-bit map's window.
- `start-u4-X`, `start-u8-X`: a 1D load whose box starts at element `X`, off 16 bytes but for the controls 64 and 32; one process each.
- `size-u4-865`, `size-u8-433`: a tensor of an odd number of 4-bit elements, which the driver refuses, its size written in the map's word as `tensormap.replace` writes it (less one, T1583).
- `a16-u4`, `a16-u6`, `a16-u6-store`: the driver's other sub-byte formats, `16U4_ALIGN16B` (`.b4x16_p64`) and `16U6_ALIGN16B` (`.b6x16_p32` loads, `.b6p2x16` stores).

A load's credit is exact where the barrier armed with `P` completes, a later plain arrive completes the next phase, and the barrier armed with `P + 16` stays open 50 ms, then completes after the thread's own `mbarrier.complete_tx` of 16.

`CUDA_VISIBLE_DEVICES=<the B300 the board gives you> hardware/tests/tma-subbyte/run.sh <output directory outside the repository>` builds with CUDA 13.3 and 12.9, checks that every kernel holds its copy, and runs each mode in its own process. The results are in [T1720](../../b300-2026-12-21/T1720/README.md) and, for the `ends` modes, [T1721](../../b300-2026-12-21/T1721/README.md).
