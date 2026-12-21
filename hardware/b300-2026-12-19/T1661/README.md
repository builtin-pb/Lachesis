# T1661 (B300): where `tcgen05.ld` and `tcgen05.st` put each register half in Tensor Memory for every shape, repeat and packing, and where `tcgen05.cp` `.4x256b` and `.64x128b` put each word: CUTLASS's copy atoms in every register of every mode, a packed store's other 16 bits zero, `.64x128b`'s halves one to each warp pair: HW+ (B, two toolchains)

**Question.** PTX gives the per-thread placement of `tcgen05.ld` and `tcgen05.st` only in figures (Figures 186–190, S:39384–39484), says `.pack::16b` packs "two 16-bit elements from adjacent columns" (S:41887–41889) and `.unpack::16b` stores them "in adjacent columns" (S:42077–42079) without saying what the other 16 bits become, and for `tcgen05.cp` says only that `.64x128b`'s data "is multicasted into warp pairs and each warp in the warp pair receive half of the data" (S:42281–42288), giving no lanes for `.4x256b`. The model read `.32x32b`, `.16x256b` and `.16x32bx2` (T332's loads) and refused `.16x64b`, `.16x128b`, the packing and both copy shapes; the coverage corpus has 158 kernels (106 targets) using `.16x128b` and 36 using the packing. Which lane, column and half does each half of each register of each thread reach, and where do the copies land?

## Result

Every mode passed under both toolchains (123 of 123 under ptxas 13.3.73 and 12.9.86; the two runs' outputs identical but for the device line), each a complete map of every register half of every thread of the four warps of one warpgroup (`outputs/verdicts.txt`):

1. **Unpacked loads and stores.** For thread `l` (0–31) and register `j`, lane relative to the warp's `taddr` and column relative to its column, every register lay where CUTLASS's copy atoms put it (`include/cute/atom/copy_traits_sm100.hpp`), each register's high half the same cell's high half:
   - `.32x32b`: lane `l`, column `j`;
   - `.16x64b`: lane `l/4 + 8(l%2)`, column `(l/2)%2 + 2j`;
   - `.16x128b`: lane `l/4 + 8(j%2)`, column `l%4 + 4(j/2)`;
   - `.16x256b`: lane `l/4 + 8((j/2)%2)`, column `2(l%4) + j%2 + 8(j/4)` (T332's map, now in every repeat and in stores);
   - `.16x32bx2`: lane `l%16`, column `j`, plus `immHalfSplitoff` for `l ≥ 16` (offsets W and 2W, W the columns one half spans). Each shape's alternative failed in every mode: `.16x64b` lane `l/2`, column `l%2 + 2j`; `.16x128b` lane `l/2`, column `2(l%2) + j%2 + 4(j/2)`; `.16x256b` with the lane and column bits of `j` exchanged; `.16x32bx2` lane `l/2`, half by `l%2` (e.g. 480 of 512 register halves differ for `.16x64b.x2`).
2. **`.pack::16b` and `.unpack::16b`.** Half `h` of register `j`, whose cell unpacked is at column `c`, is the low half of column `2c + h`; for `.16x32bx2` of column `2j + h`, the offset added after the doubling, not doubled. A packed store wrote zero into the high half of every column it reached, in each of the 29 packed store modes (`CENSUS`: e.g. 32,768 of 32,768 cells zero for `.32x32b.x128.unpack::16b`, none kept the sentinel's half, none sign-extended). The alternative, a register half at the same half of column `c`, failed in every packed mode. Every cell no register reached kept its sentinel; no half named another warp's register.
3. **`tcgen05.cp`** at lane 0, column 40, from an unswizzled K-major descriptor (LBO 128, SBO 256; row `r` word `k` at `S + SBO·(r/8) + 16·(r%8) + LBO·(k/4) + 4·(k%4)`):
   - `.128x128b`, `.128x256b` (controls): every one of the 65,536 cells equal to the model's image (row `r` at lane `r`).
   - `.4x256b`: row `r` (0–3) at lane `32r`, its eight words at columns 40–47; every other cell kept the sentinel.
   - `.64x128b.warpx2::02_13`: rows 0–31 at lanes 0–31 and 64–95, rows 32–63 at lanes 32–63 and 96–127 (row `r` at lanes `r` and `r + 64`).
   - `.64x128b.warpx2::01_23`: rows 0–31 at lanes 0–31 and 32–63, rows 32–63 at lanes 64–95 and 96–127 (row `r` at lanes `64(r/32) + r%32` and that plus 32). So each warp pair received one half of the 64 rows, both warps of the pair the same 32 rows, the pair holding warp 0 the first half. Every copy moved 32, 256 or 512 distinct words, no shared word moved, no completion timed out.

## The model

`Lachesis/Model/Syntax.lean`: `TcShape` gains `.s16x64b`, `.s16x128b` and `TcShape.off` their maps (the half-split offset now added in `Env.tcCells`); `Instr.tcLd` and `Instr.tcSt` gain the packing flag. `Lachesis/Model/Step.lean`: `Env.tcCells` gives a packed register two cells, columns `2c` and `2c + 1`; `tcPack` makes the register of two cells' low halves, `tcUnpack` writes each half zero-extended; `CpShape` gains `.s4x256b`, `.s64x128b0213` and `.s64x128b0123`, with `CpShape.lane`. `Lachesis/Front/Async.lean` reads them. Decided steps: `Lachesis/Tests/Tmem.lean` (`ld_16x64b_16x128b`, `ld_pack`, `ld_16x32bx2`, `cp_shapes_more`), each against the alternative above.

## Program

`hardware/tests/tmem-shapes/` (its README gives the method): `test.cu`, one launch per mode of one CTA of 128 threads, warp 0 allocating all 512 columns; presets and readbacks by `.32x32b.x16`; loads decode labelled cells (each 16-bit half naming its lane, column and half), stores decode labelled register halves over a sentinel; 59 load modes and 59 store modes (`.x1`, `.x2`, `.x4`, `.x8` and the largest `.num`, each unpacked and packed; `.16x32bx2` at two offsets) and five copies. `run.sh` checks every kernel holds its tested instruction (`outputs/sass-check-*.txt`: `LDTM.16dp64bit.x2.PACK16BIT`, `STTM.16dp128bit.EXPAND16BIT`, `UTCCP.T.S.4dp256bit`, `UTCCP.T.S.2x64dp128bit_lw02_lw13`, …; ptxas lowers `.16x32bx2` to `…16dp32bit_t0_t15` at `taddr` and `…_t16_t31` at `taddr + immHalfSplitoff`).

## Machine, runs, files

One B300 SXM6 AC (148 SMs), driver 620.70.10, GPU 3 through the agent board (backfill, entry `…-20261219-111233-small-kernel-probes`), December 19, 2026, 11:12–11:19 EST; ptxas 13.3.73, then 12.9.86 (`nvcc -O3 -gencode arch=compute_103a,code=sm_103a`), each mode its own process; exit 0.

- `outputs/verdicts.txt`: each toolchain's `MODE`, `PRED`, `ALT`, `CENSUS` and `VERDICT` lines for every mode; `outputs/maps-13.3.73.txt`: the full output (the maps) of 17 modes, one or two per shape and packing and every copy; `outputs/sass-check-*.txt`, `outputs/toolchain-*.txt`.
- `outputs/sha256.txt`: the archive `<hw-outputs>/t1661/run1.tar.zst`, every mode's output under both toolchains and the SASS listings.
