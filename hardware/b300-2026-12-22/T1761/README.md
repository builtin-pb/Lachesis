# T1761 (B300) — a tile load through a `16U4_ALIGN16B` map (`.b4x16_p64`) puts each 8 bytes of the tensor at the start of 16 in shared memory, leaves the 8 bytes of padding as they were, and credits the data's bytes alone

**Question.** PTX appends 64 bits of padding, "un-initialized", to each 16 elements (S:4419–4426). It does not say whether the copy writes the padding or counts it in `complete_tx::bytes`.

**Result.** All 32 loads under each ptxas (swizzle none and 128 bytes; boxes of 128 elements by 4 rows at (0, 0), (128, 2), (128, 6), whose last two rows are out of bounds, and (0, −1); two canary patterns; two `expect_tx`): `data_off=0 of 256`, `padding: kept 256 zero 0 other 0`, no byte past the box changed, an out-of-bounds row's data zero and its padding kept. With `expect_tx` 256 (the data) the phase completed; with 512 (data and padding) it did not.

**Method** ([hardware/tests/tma-p64](../../tests/tma-p64/test.cu)). A host-made 2D map (256 elements by 8 rows, stride 160 bytes), one `cp.async.bulk.tensor.2d` by one lane into a 1024-aligned buffer filled with a canary, the barrier polled for a bounded time, then a 2 ms sleep and a dump compared on the host with the predicted place of every byte.

**Controls.** The two `expect_tx` answer oppositely, so the credit is read; the data's bytes change, so the canary comparison sees writes.

**SASS**: one `UTMALDG.2D` per load ([sass-excerpts.txt](sass-excerpts.txt)).

**Run.** 2026-12-22 00:17 EST, our B300 node (B300 SXM6 AC, driver 620.70.10), through the agent board as backfill on one shared GPU; ptxas 13.3 and 12.9, outputs identical ([outputs](outputs/), [sha256.txt](sha256.txt)).

**Caveats.** One machine, one box shape, loads only; the canary does not show whether the padding is read.

Status: HW+ · B only · ptxas 13.3 and 12.9 · beside T928 (a short row's padding).
