# T1721 (B300): a tensor store that crosses the end of a tensor's row writes on to the next multiple of 16 bytes at every swizzle, the 32-byte atom's too, at rank 3 and through `.im2col_no_offs`; a box wholly past an outer axis writes nothing: HW+ (B, two toolchains)

`hardware/tests/tma-subbyte/` ([README](../../tests/tma-subbyte/README.md)), its modes `ends-2d`, `ends-3d` and `ends-im2col`, with `edge` run again beside them. They ask what [T1720](../T1720/README.md) leaves open. The reading, T1720's, was fixed before the run: the box's bytes are written on to the next multiple of 16 past the row's end, and none past it. The alternatives are the exact end, and a multiple of 32, the unit the 32-byte atom suggests.

Elements of 1, 2, 4 and 8 bytes (u8, bf16, u32, u64); no swizzle, 32, 64 and 128 bytes with 16-byte atoms, 128 with 32-byte atoms; a row that ends 8, 16, 20, 24, 32 or 48 bytes into the box, which starts at byte 336 of it (im2col: at byte 0 of a 64-byte pixel); every byte of the buffer and its guards compared. Both toolchains gave the same outputs (`outputs/verdicts.txt`, `outputs/sha256.txt`).

| Mode | Rows that differ | The exact end refuted | A multiple of 32 refuted |
| --- | --- | --- | --- |
| `ends-2d`: boxes of 4 rows inside the tensor's rows, across the last, wholly past it | 0 of 333 | 110 of 110 | 88 of 88 |
| `ends-3d`: boxes of 3 rows by 2 planes inside the planes, across the last, wholly past it | 0 of 333 | 110 of 110 | 88 of 88 |
| `ends-im2col`: `.4d.im2col_no_offs`, a column of 8 pixels, the image's channels ending inside the box | 0 of 111 | 55 of 55 | 56 of 56 |

The 111 boxes of each tiled mode that lie wholly past the outer axis wrote no byte, though most cross the row's end too.

**Open.** Tiled maps of ranks 4 and 5, `.5d.im2col_no_offs`; 4-bit elements under the 32-byte atom; two CTAs' boxes that meet in one 16-byte unit; other machines.

Machine: one B300 SXM6 AC, driver 620.70.10, GPU 2 through the agent board (backfill, otherwise idle), December 21, 2026, 23:20–23:22 EST; ptxas 13.3.73 and 12.9.86.

```sh
bus run --gpus 2 --hours 0.3 --kind benchmark-timing --note "tensor-map store edge test (small, <2 GB)" -- 'cd <checkout> && MODES="edge ends-2d ends-3d ends-im2col" hardware/tests/tma-subbyte/run.sh <scratch>/run1'
```
