# T1780 (B300): `stmatrix.m16n8.{x1,x2,x4}.trans.b8` stores every element where Figure 111 puts it (HW+)

**Question.** PTX gives the 16x8 layout of 8-bit elements only as a figure (S:35187–35195, Figure 111). Read off it: element `e` (byte `e`) of lane `l`'s `m`-th register is at row `l/4 + 8·(e/2)`, column `2·(l%4) + e%2` of matrix `m`, and `.trans` stores the matrix by columns, so it goes to byte `l/4 + 8·(e/2)` of the 16-byte row whose address lane `8·m + 2·(l%4) + e%2` offers. Does the machine do that?

**Answer.** Yes, for every element of all three forms, under every ptxas.

**Rows** ([stmatrix-b8.cu](../../tests/stmatrix-b8/stmatrix-b8.cu); the same counts in all six builds). A trial stores each element's number in two passes (low 7 bits, high bits) to rows at shuffled places 32 bytes apart, and the host compares the whole 1 KiB with the rule. Lanes past the matrices' `8n` offer an odd address, which changes nothing.

| form | elements stored a pass, 4,096 trials | bytes wrong | bytes changed outside the rows | wrong if the four elements were consecutive columns | wrong if elements 2, 3 and 0, 1 were exchanged |
| --- | --- | --- | --- | --- | --- |
| `.m16n8.x1.trans.b8` | 524,288 | **0** | 0 | 507,904 | 524,288 |
| `.m16n8.x2.trans.b8` | 1,048,576 | **0** | 0 | 1,015,808 | 1,048,576 |
| `.m16n8.x4.trans.b8` | 2,097,152 | **0** | 0 | 2,031,616 | 2,097,152 |
| `.m8n8{.trans}.b16`, `.x1`, `.x2`, `.x4` (calibration, Figure 110) | 262,144 to 1,048,576 | 0 | 0 | | |

**Spellings** ([outputs/spellings.txt](outputs/spellings.txt), ptxas 12.9 and 13.3, both alike). `.m16n8` without `.trans`, `.m16n8….b16` and `.m8n8….b8` are errors, so PTX's last example (`.m16n8.x4.b8`, S:35277), which has no `.trans`, does not compile. In SASS each form is one `STSM.8.MT168{.2,.4}`.

**Caveats.** One machine and driver. Placement only: the row of a misaligned address, and whether a row is written as 16 bytes at once, are not tested (T881 has the price of a warp barrier before `stmatrix`).

**Run.** 2026-12-22, 10:02:32–10:02:45 EST, GPU 6 (B300), driver 620.70.10, agent-bus backfill, `rc=0` in every process: ptxas 12.9, 13.0–13.3 and the driver's JIT. Another member's run started on the GPU meanwhile (61,774–85,600 MiB in use); no count depends on timing. Rebuild and rerun with ring-restricted's scripts: `SRC=stmatrix-b8.cu BIN=<dir> build.sh`, then `NAME=stmatrix-b8 BIN=<dir> OUT=<dir> run.sh`, both in [tests/ring-restricted](../../tests/ring-restricted/). Hashes in [sha256.txt](sha256.txt).
