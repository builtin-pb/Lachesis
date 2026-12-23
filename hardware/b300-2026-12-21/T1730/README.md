# T1730 (B300): a `tcgen05.cp` whose address is not the operand's, but whose cells the same thread's next `tcgen05.mma` reads as scale_A, scale_B or A, lands before those reads; decisive, calibrated in the question's own offset bin

**Question.** PTX pipelines a copy with a later MMA's A and metadata reads at "same N and address" (S:41183). FlashInfer's NVFP4 GEMM fills a scale_B eight columns wide with two `.32x128b.warpx4` copies, the second four columns past the operand's address (`fi-mm-fp4-cutedsl.ptx:628`, `:636`), and issues the MMA with no wait (`:700`). Does the MMA read that second copy?

**Result.** Yes. The same thread's MMA, issued at once, read a stale cell in none of 893,890,068,480 D cells per build (two runs; ptxas 13.3.73 and 12.9.86). Another warp's MMA whose offset from the last copy fell in the same 16-cycle bin (48–63 cycles) read the off-address copy's old cells in 90–100% of trials; the rows where it did so hold 670,417,551,360 of those cells.

| copies, in order | operand | calibrated for | stale, same thread | stale trials, another warp, same bin |
| --- | --- | --- | --- | --- |
| `[sfa]`, `[sfb]`, `[sfb+4]` (the kernel's) | scale_B, second half | both kinds, `::1` (behind MMAs) and `::2` (behind copies) | 0 | 97.7–100% |
| `[sfa]`, `[sfb+4]`, `[sfb]` | the copy at the address last | the same | 0 | 99.9–100% |
| `[sfb+4]` alone | scale_B, second half | both kinds, `::1`, `::2` | 0 | 90.2–100% |
| `[sfb]`, `[sfb+4]` as `.128x256b` | scale_B, second half | both kinds, `::1`, `::2` | 0 | 99.9–100% |
| `[sfa-4]` as `.128x256b` | scale_A, held but not addressed | both kinds, `::1`, `::2` | 0 | 99.6–100% |
| `[a]`, `[a+4]`, `.128x128b` | `kind::f16` A in Tensor Memory, second half | `::1`, `::2` | 0 | 93.7–100% |
| the second run: `[sfb]`, `[sfb+4]` as `.64x128b.warpx2::02_13` and as `::01_23` | scale_B, second half | both kinds, `::1`, `::2` | 0 | 100% |
| the second run: the kernel's order (`::2`), `[sfb+4]` alone, `[sfa-4]` | as above | `mxf4.block32`, `mxf4nvf4.block32` (UE8M0), `::1`, `::2` | 0 | 100% |
| the second run: `[a]`, `[a+4]` | `kind::tf32` A in Tensor Memory | `::1`, `::2` | 0 | 100% |

"Both kinds" are `mxf8f6f4` (UE8M0) and `mxf4nvf4.block16` (UE4M3); N 256, M 128 per CTA. In that bin the stale cells were the last copy's alone (in the reversed order the first half's), so the test sees one late copy. Bins to 95 cycles fired in most rows, later ones in few trials.

**Not calibrated,** so their zeros count as nothing: at `cta_group::2` behind 8 MMAs, or behind 16 and then 12 copies (another warp's MMA, issued as soon after, read only new cells: no window opens there); the f16 A at `::1` behind 8 MMAs (behind 16 and 12 copies it fires); with no queue at all; the kernel's order behind copies at `cta_group::1` or behind the mixed queue (its small last copy lands within 48 cycles; the row behind MMAs alone fires). No row issued a second MMA or copy after the first MMA, so what the copy precedes only through that read is untested.

**Method** ([hardware/tests/scale-copies](../../tests/scale-copies/README.md)). T918's: a queue of 60 copies or 8 MMAs, the copies, the MMA. Every trial first sets the scales to 1.0 and waits; the copies write 4.0 (scale_A) and 2.0 (scale_B), so each D cell names what it read. Offsets run from a clock read after the last copy to one after the MMA, in both clocked rows, so they bound the MMA's issue from above. The issuing warp's own `tcgen05.ld` right after the copies found the last one still pending in 99.9–100% of cells at `::2` behind copies.

**Controls.** With the copies waited for, every cell was new; with the MMA first, every cell was old (PTX's S:41173 order).

**SASS** (`outputs/sass-*.txt`, [excerpt](sass-excerpt.txt)). In all 120 question kernels of each build nothing between the last `UTCCP` and the MMA waits for a completion: an `ELECT` loop, and the scoreboard of the copy's register operands. That scoreboard is not the copy's landing: the probe's `LDTM` waits on it too and finds the copy pending.

**Caveats.** One machine. The first run shared its GPU with another user's job, whose interruptions make its few trials at 256 cycles and above; the second had an idle GPU. The other warp's MMA enters another sub-partition's queue, so a pipe and one shared queue are not separated (as in T918). Not run: FlashInfer's twelve copies before four MMAs, an odd issuer. A `.32x128b` copy to a column 2 past a multiple of 4 faulted (`misaligned address`, a smoke run, 13.3), a limit PTX's `tcgen05.cp` text (S:42235–42318) does not state; so a scale_A, four columns in each CTA whether M is 128 or 256, takes one such copy or a wider one.

**Run.** 2026-12-21 23:12–23:14 EST and, the second run (`more-*`, `DEFS=-DMORE`), 2026-12-22 01:29–01:30 EST, our B300 node, B300 SXM6 AC (148 SMs), agent board, backfill; 1,024 trials per CTA and launch, spins 0–640 by 16.

Status: HW0 cal. (the question), HW+ (another warp's) · B only.
