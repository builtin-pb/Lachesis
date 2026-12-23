# T1731 (B300): a `tcgen05.cp` must start at a Tensor Memory column that is a multiple of 4; at columns 1–3 and 5–7 it faults, whatever its shape

**Question.** T1730's smoke run faulted on a `.32x128b.warpx4` copy to a column 2 past a multiple of 4. PTX puts a copy at "the location specified by the address operand taddr" (S:42251–42252) and names no alignment, though it does for `tcgen05.shift`'s lane (S:42340). Which columns may a copy start at, and does it depend on the shape?

**Result.** Multiples of 4, for every shape, on one CTA and paired; the same under ptxas 13.3.73 and 12.9.86 (the outputs are byte-identical).

| shape | columns 0, 4, 8, 12 | columns 1, 2, 3, 5, 6, 7 |
| --- | --- | --- |
| `.128x256b`, `.4x256b`, `.128x128b`, `.64x128b.warpx2::02_13`, `::01_23`, `.32x128b.warpx4`, each `cta_group::1` and `::2` | every word placed (T1572's and T1661's lanes), every other cell kept | `misaligned address`, the launch lost |

So the 256-bit shapes need no wider alignment than the 128-bit ones. 120 cases a build: 48 landed with `wrong=0`, 72 faulted.

**Method** ([hardware/tests/cp-column](../../tests/cp-column/run.sh)). One process a case, since a fault ends its context. A 64-column grant (its base a multiple of 32) is set to `0xFFFFFFFF`; one copy of distinct words starts at the column; every cell of both CTAs is read back and compared with the shape's placement.

**SASS.** One `UTCCP.T.S` per kernel, its Tensor Memory address in a register (`tmem[UR8]`), so the column reaches the hardware unchecked.

**Caveats.** One machine. Lane 0 only. The Tensor Memory operands of `tcgen05.mma`, `.ld` and `.st` were not run.

**Run.** 2026-12-22 03:05 EST, our B300 node, B300 SXM6 AC, agent board, a GPU with no other process.

Status: HW+ · B only.
