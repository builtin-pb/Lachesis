# T1871 (B300): a launch started early, with no wait, reads by `ld.global.nc` what a launch ended before stored, the launch between still running and the old line in its L1 until then: 0 old of 147,000 a run (HW0 cal.)

**Question.** D-NC has a launch's start cross into the `ld.global.nc`'s proxy, an early start too, for what launches that have ended wrote. W stores x and ends. M runs on, and has loaded x's neighbour in the same line by `.nc`, so its L1 holds the line as it was before the store. R starts once W has ended, early behind M, and loads x by `.nc` at once. Can R read the old value?

**Answer.** Not seen, where such an R could be made to start early. The old line was in the L1 of M's SM while W ran, and gone once W had ended, before R started.

| How the host orders the three | R started while M ran | R old | M's own second `.nc` load of x, W having stored and not ended | The same after M's `griddepcontrol.wait` |
|---|---|---:|---:|---:|
| **chain: one stream, W, M, R, each allowed to start early behind the one before; M lets R start after its own wait for W** | in every round but one | **0 of 147,000** | **147,000 old of 147,000** | **0** |
| M, an awaited event of W's end, R allowed to start early, in one stream; W in another | never | 0 | – | – |
| W, M's programmatic event awaited, R, in one stream; M in another | never | 0 | – | – |
| a graph: R after W by an ordinary edge, after M by a programmatic one | never | 0 | – | – |

The four runs (ptxas 13.3 and 12.9, twice each; 1,000 rounds a row, 147 CTAs of M and of R, one per SM) agree. In the last three rows M waited 5 ms for R in every round and in vain: the driver starts R only after M's end, so they are ordinary starts and say nothing of an early one. They are the program of `litmus/launches/early-start-after-ended-writer-then-nc-load-clean` as a host would write it, so that program is not run. In the chain R may start early behind M alone, and nothing but M's wait orders it after W; PTX has `griddepcontrol.launch_dependents` order what came before it only by a release fence, so the model calls the chain racy.

The dashes stand for M's looks where nothing orders M after W: of 147,000, 86,768 to 88,787 old with the awaited event, 128,922 to 134,615 with the programmatic event, 17,740 to 20,251 in the graph, before M's last look and at it alike.

The chain's zeros agree with T1810, which inferred from its reads that the end of a launch and the start of one empty the L1 of every SM.

## Program

[probe.cu](../../tests/nc-early-start/probe.cu); its head comment has the rounds and the hosts. The `_look` rows run the same machine code with M's extra loads of x switched on; without them M loads only x's neighbour, which nobody writes. Of R's CTAs 98.6 % in the chain, nearly all elsewhere, ran on an SM where M had loaded the line this round (`on M's`).

## Machine code

[sass-excerpts.txt](sass-excerpts.txt), R and M under ptxas 13.3; 12.9 gives the same. R's `LDG.E.CONSTANT` is its first memory access. M's three `LDG.E.CONSTANT` stand before its count, after the poll of W's flag, and after `ACQBULK`; `PREEXIT` follows.

## Machine, files, rerun

GPU 1, B300 SXM6 AC, driver 620.70.10, December 23, 2026, 15:50–15:54 EST, through the board, backfill, shared with others' work. [outputs/run.txt](outputs/run.txt); [sha256.txt](sha256.txt). Rerun: [build.sh](../../tests/nc-early-start/build.sh), [run.sh](../../tests/nc-early-start/run.sh), four minutes.
