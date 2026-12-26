# T1882 (B300): `tcgen05.ld.red` was ordered as a plain `tcgen05.ld` in every row: before the store that follows it, after the store before it, 0 wrong of 19,398,656 a row (HW0; the handoff CO)

**Question.** Is the reduction of `tcgen05.ld.red` ordered like the data it returns: (a) before the same thread's next `tcgen05.st` with no `wait::ld` (pipelined, [S:41195](../../../reference/ptx-isa-9.4.txt#L41195)); (b) after its last `tcgen05.st` with no `wait::st` (S:41191); (c) in FlashAttention's handoff: MMA, commit, relaxed wait loop, load, the reduction used, `wait::ld`, before-fence, arrive, and the next MMA over the cells?

**Answer.** Yes, in every load of both builds: the reduction was right, and always the maximum of the 32 registers returned with it. The late or early loads of the calibrations read the other value; no `ld.red` ever mixed old and new cells. The handoff's zeros say nothing of the machine: its code holds the arrive until the load has returned (CO).

| Row (19,398,656 loads each and build, for `ld` and for `ld.red`) | PTX | Read, `ld` | Read, `ld.red` |
|---|---|---|---|
| (a) load, then `st` | ordered | old, all | old, all |
| (b) `st`, then load | ordered | new, all | new, all |
| (c) value used, `wait::ld`, arrive; then the peer's MMA, or `st` | ordered | old, all | old, all |
| (c) value used, no `wait::ld` | undefined | old, all | old, all |
| (c) value not used, no `wait::ld` | undefined | old, all | old, all |
| (b) the thread's own MMA uncommitted, then load | undefined | new, all | new, all |
| **calibration (b): another warp's MMA uncommitted, behind four large ones** | undefined | **old, all** | **old, all** |
| the same with no MMAs ahead | undefined | new, all | new, all |
| **calibration (c): arrive, 256 or 1,024 cycles, load; then the peer's MMA** | undefined | **new, all** | **new, all** |
| the same, 1,024 cycles; then the peer's `st` | undefined | **new, all** | **new, all** |
| the same, 128 cycles; then `st` | undefined | new in 17,558,912 (13.3), 0 (12.9) | 0 |
| the same, 0 cycles; then MMA | undefined | old, all | old, all |

All but the calibrations ran both without and behind a queue (16 stores to other columns, and in (a) and (b) four 128×256 MMAs), with the same result; the two rows of (c) without `wait::ld` ran before a peer's `st` only behind it. Rows marked undefined are no evidence for an order.

## Program

[orders.cu](../../tests/tmem-ldred/orders.cu), from T1520's [tmem-ld-waw](../../tests/tmem-ld-waw/test.cu): one CTA on each of 148 SMs, 1,024 trials, 4 launches; `.32x32b.x32`, `.max.f32`; every cell value distinct within a trial. The value that would be wrong is the larger in every column, so one wrong column shows in the reduction. After each trial a plain load finds the later write in all cells. The peer is warp 1 for MMAs and warp 4 for stores: a store by any other warp cannot reach these lanes. The handoff's first MMA adds zero to stored cells, so a load before its completion would not show; that order is T563's.

## Machine code

[sass-excerpts.txt](sass-excerpts.txt). (a) is `LDTM.STAT.x32.MAX.F32` then `STTM.x32`, (b) the reverse, with no wait between, in both builds: the machine keeps the order. In (c) the store that uses the reduction waits for the load, and the arrive follows it; `wait::ld` adds no wait, so the rows with and without it have the same order, which the code gives and not the machine (CO). Where the value is not used the arrive waits for nothing. ptxas 12.9 has the same sequences.

## What it does not show

Which window (a) and (c) have: as in T1520, no pending load was ever overtaken, and only a load issued late read the new cells, so the zeros of (a), and of (c) without `wait::ld`, do not show that a slower load could not be. No `tcgen05.st` was seen pending either: (b)'s calibration is an MMA. One machine, one width, one operation.

## Machine, files, rerun

GPU 7, B300 SXM6 AC, driver 620.70.10, December 24, 2026, 19:16 EST, through the board, backfill, with others' work resident. [outputs/](outputs/), one file a ptxas (13.3, 12.9); [sha256.txt](sha256.txt). Rerun: [run.sh](../../tests/tmem-ldred/run.sh) `build OUT`, then `orders OUT`, half a minute.
