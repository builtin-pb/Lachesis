# T1881 (B300): `tcgen05.ld.red` gives each thread PTX's `max.f32` (or `min`) folded over its own registers, bit for bit: 0 departures in 1,058,816 rows (HW+)

**Question.** PTX says that the reduction is "performed on the data that is loaded across columns in each lane", over absolute values with `.abs`, and is the canonical NaN with `.NaN` "if either of the inputs" is NaN ([S:41840–41849](../../../reference/ptx-isa-9.4.txt#L41840)). It leaves open the result without `.NaN` when inputs are NaN, the canonical NaN's bits, the order of the zeros, subnormals, whether `.abs` changes the loaded data, and whether under `.16x32bx2` a thread's result covers its own half or both halves of its lane.

**Answer.** The result is the fold of `max.f32` or `min.f32` as PTX defines them (S:12391–12654), with the same `.NaN`, over the registers the same thread receives, each taken without its sign under `.abs`. In particular:

- **NaNs without `.NaN`:** dropped, quiet or signaling; if all inputs are NaN, the result is `0x7fffffff`. With `.NaN`, any NaN gives `0x7fffffff`. No other NaN came out in 318,828 NaN results: no payload or sign survives.
- **Zeros:** +0 is above −0 in either order. **Subnormals:** kept, compared and returned as they are.
- **Order of folding:** not visible: with these rules every order gives the same bits.
- **`.abs`:** changes the reduction only; the data registers held the stored words, signs and NaN payloads included.
- **`.16x32bx2`:** a thread's result covers only its own half's columns (threads 0–15 at `taddr`, 16–31 at `taddr + immHalfSplitoff`): so in all 135,687 rows where the two readings differ.

| Forms, each with 12 operations | Rows | Differ from PTX's fold | Differ from the software fold |
|---|---:|---:|---:|
| `.32x32b` `.x2`, `.x32`, `.x128` and `.16x32bx2` `.x2`, `.x8`; `max`, `min` × plain, `.abs`, `.NaN`, `.abs.NaN`, `.f32` | 927,744 | 0 | 0 |
| the same shapes; `max`, `min` × `.u32`, `.s32` | 131,072 | 0 | 0 |
| data registers against the words stored | 32,641,024 words | 0 | – |

The rows can tell: flushing subnormals would change 119,880 results, and the zero of the other sign 47,145. Both ptxas builds gave the same output.

## Program

[value.cu](../../tests/tmem-ldred/value.cu): all four warps of a CTA store a row a thread, load it with `.red`, and also fold it with `max.f32` and its kin in PTX. All other cells of their lanes hold a value that would win the reduction. The host judges each result against `ref`, written from PTX's pseudocode. A thread's expected value often occurs nowhere else in its CTA, so a result from another lane would show. `.x2` rows: all ordered pairs of 29 special words (integers: 11), eight times over at shifting lanes. All widths: 2,048 rows of each of ten kinds (three for integers): special words, few NaNs, few numbers, all NaN, mixed zeros with and without NaNs, subnormals, one distinguished value in each column in turn, normal floats, random bits. The table of all pairs is at the end of [the output](outputs/value-13.3.txt).

## Machine code

One `LDTM.STAT.x32.MAX.F32 R77, R36, tmem[UR9]` for `.32x32b.x32.max.f32`; `.abs` is `MAXABS`, `.NaN` a final `.NAN`; `.16x32bx2` is two instructions, `.16dp32bit_t0_t15` and `.16dp32bit_t16_t31`, naming the same registers. All 60 kernels hold their own ([sass-excerpts.txt](sass-excerpts.txt)). ptxas 12.9 differs in registers and in the software fold only.

## What it does not show

One machine. `.x4`, `.x16` and `.x64`, and `.spcompress` (not on this target), were not run. A pair or row not tried could differ.

## Machine, files, rerun

GPU 7, B300 SXM6 AC, driver 620.70.10, December 24, 2026, 19:16 EST, through the board, backfill, with others' work resident. [outputs/](outputs/), one file a ptxas (13.3, 12.9); [sha256.txt](sha256.txt). Rerun: [run.sh](../../tests/tmem-ldred/run.sh) `build OUT`, then `value OUT`, seconds.
