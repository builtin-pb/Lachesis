# T1770 (B300): while an arrival is pending, a phase never ends in the middle of a copy, whatever the tx-count passes (HW0 cal.); without it, it does (HW+)

**Question.** The B300 counts a bulk copy's bytes off its mbarrier in pieces as they land, so a phase with no arrival pending ends mid-copy where the tx-count passes zero (T1318). In FlashInfer's Mega MoE two warps bring copies to one phase and each announces its own bytes with its own arrival; the later warp's copies may land before their announcement, on the count the other's left, and take it past zero from above. An arrival, the later warp's own, is still pending. PTX ends a phase only when both counts are zero (S:28996–29002). Does the machine hold the phase open?

**Answer.** Yes: 0 early ends and 0 missing words in 26,673,152 trials in which the count passed zero from above, nor in 58 million more in which the two warps' bytes landed in either order. With the same updates but no arrival pending, 31 % of the phases ended mid-copy.

| Row | Arrivals | B's announcement | Trials | Ended early | Words missing at the end |
|---|---|---|---|---|---|
| late-own-after (A's bytes after B's announcement: zero passed from above) | 2 | 20,000 cycles after its copy | 26,673,152 | **0** | 0 |
| late (A's bytes at once, so the count may be at zero already) | 2 | the same | 29,097,984 | **0** | 0 |
| race (A's bytes at once) | 2 | 0 to 4,095 cycles after, while it lands | 29,097,984 | **0** | 0 |
| control (`late-own-after` without B's arrival: T1318's counts) | 1 | the same, by an `expect_tx` without an arrival | 26,673,152 | **8,176,374** (31 %) | in every one of them |
| landed | 1 | announced beforehand | 29,097,984 | complete after the delay in all | 0 |

The control, by size (E bytes announced, then N landing, the first F of them in a copy of their own where given; 2,424,832 trials each, the four runs within 2 points of each other):

| E, on the 32-byte grid | 32 | 128 | 2,048 | 8,704 | **16,384** | 16,384 | off it: | 16 | 48 | 2,064 | 4,112 | 4,112 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| N (F) | 64 | 256 | 4,096 | 15,360 | **16,896 (512)** | 32,768 | | 32 | 256 | 4,096 | 8,208 | 8,224 (4,112) |
| ended early | 61 % | 41 % | 31 % | 14 % | **22 %** | 13 % | | 79 % | 32 % | 10 % | 16 % | 18 % |

In bold Mega MoE's own sizes, for its tile of 240 rows: the rows' 16,384 bytes announced, then the weights' scales (512) and weights (16,384) landing before their announcement, so the count goes from 16,384 to −512.

At E = N = 4,096 a whole copy brings the count to zero and not past it: the phase ended there in every one of the control's 2,424,832 trials and in none of `late-own-after`'s, both left out of the table above. The rest of the control's phases skipped zero (a piece larger than the count left) and ended with every byte there. So pieces of 16 bytes occur, and larger ones; T1318, 9,472 trials a row with one thread and a fresh barrier for each trial, saw no early end at E = 2,064 nor at 16 of 32 bytes; why the rates differ is not known.

## Program

[test.cu](../../tests/two-announcements/test.cu): one CTA per SM (148), three warps, one mbarrier used for 256 phases in turn. Warp A arrives with `arrive.expect_tx E`, then sets a flag; warp B sees the flag, issues its copies of N bytes, waits, reads the phase and only then announces N; warp W polls the phase and, once it reads it complete, compares every byte of both copies with the source. "Early" is a complete phase that B reads just before it announces, or that W reads before B has set out to; the two agreed in all trials but one of the control. A brings its own E bytes at once (`late`, `race`), or after B's announcement (`late-own-after`, `control`), so that in the control they cannot end the phase themselves.

- **Calibrations.** `control` fires in every size. `landed` shows that 20,000 cycles are enough for the bytes to land, so in the late rows the count had passed zero when B read the phase.
- **SASS** ([sass-excerpts.txt](sass-excerpts.txt)). The announcement is one `SYNCS.ARRIVE.TRANS64`, with a `MEMBAR.ALL.CTA` before the flag's store; B's phase check stands between its `UBLKCP` and its announcement. `control` differs from `late-own-after` in B's announcement (`.RED.A0TR`, no arrival), the barrier's count, and an empty phase after each trial, which waits until every byte is counted.
- **Not shown.** Tensor copies (Mega MoE's rows and weights come by `cp.async.bulk.tensor`), copies from a peer CTA, other machines, other compilers' code (ptxas 13.3.73 and 12.9.86 ran). On a clean program a zero is what PTX promises; the control says it could have been seen.

## Run

2026-12-22, 10:19:19 to 10:19:35 EST, through the board, GPU 7 (B300 SXM6 AC, driver 620.70.10), another process holding 66 GB there, idle at the start. Two rounds a build: [outputs/](outputs/). [run.sh](../../tests/two-announcements/run.sh) builds and runs it. A first run (08:41, GPU 6, empty; 8,704 bytes for Mega MoE's 16,384, by mistake) gave the same picture and is not used. [sha256.txt](sha256.txt).

Status: HW0 cal. (arrival pending), HW+ (none pending) · B only. Model: D-TXP.
