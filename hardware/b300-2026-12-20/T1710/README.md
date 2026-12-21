# T1710 (B300): does the paired `cta_group::2` allocation order the even CTA's earlier load before the odd CTA's later store? The even's cold `ld.relaxed.gpu X`, its value pending through its paired `alloc`, never read the odd's `st X = 1` made after its own `alloc`: 0 of 1,616,000 trials per build (ptxas 13.3.73 and 12.9.86). A no-allocation control read 1 in up to 100% of trials once a backlog of cold loads held the even's load in the SM. The hand-over leaves the SM after the even's queued loads, so the odd's store moved with the backlog, and at backlogs up to 32 it fell past the control's window (delay?). At backlog 64 the window has a tail. There, a fixed delay predicts 1,801 (13.3) and 2,020 (12.9) reads of 1 in 800,000 trials at the odd's measured store times; the allocation showed 0. **HW0 cal.** beyond a matched delay: the B300 keeps D-PA's order for this shape, which the model's reading (`Exec.Joins`, only the grant reaches the odd's lane) does not give, so the model admits the read, soundly.

**Question.** T1545 asked whether the hand-over orders the even CTA's earlier accesses before the odd CTA's later ones (**D-PA**, the hand-over a cluster release and acquire), with a store before and a load after. It found the order not separated from the allocation's latency (HW0 cal., delay?). The model now carries only the grant to the odd's allocating lane (`Exec.Joins`): an access before the even's `alloc` and one after the odd's are unordered. So both base and head admit this program's read of 1 (`evtchk`: base `bad [race]`, the grant race the reading removed; head no fault; both `outcome admitted`), and D-PA alone forbids it. Reading 1 refutes D-PA; never reading 1, with a delay-matched control reading it, is evidence for D-PA's order on this machine.

**Program** ([alloc_lb_dpa.cu](../../tests/alloc-lb-dpa/alloc_lb_dpa.cu), [drive.sh](../../tests/alloc-lb-dpa/drive.sh), [README](../../tests/alloc-lb-dpa/README.md)). A cluster of two CTAs, warp 0 of each running the trials, on SMs 142 and 143 in every launch (one TPC, as a pair must be). `X` is a global word, a fresh cold line per trial. Each trial opens with `barrier.cluster`, which is before both accesses.
- **REAL**: even lane 0 runs `ld.relaxed.gpu.global X`; the warp runs `tcgen05.alloc.cta_group::2`; the value is used after the alloc. The odd's `alloc` waits for the hand-over; odd lane 0 then stores `X = 1` (`st.relaxed.gpu`). Both free.
- **CAL** (spin `S`): no allocation; the odd spins `S` cycles, then stores.
- **Backlog `Q`**: `Q` warp-wide cold loads (32 lines each) are issued before `X`'s, their values unused until after the alloc.
- **Page mode**: a fresh 2 MiB page per trial, warmed by the odd only.
- **Flood**: 60 clusters streaming global loads.

The SASS ([sass-excerpts.txt](sass-excerpts.txt), both builds, backlogs 0, 32 and 64) puts every backlog load and `X`'s `LDG.E.STRONG.GPU` (scoreboard 5) before the even's `UTCATOMSWS.2CTA.FIND_AND_SET`. No instruction from the first load to the alloc waits on scoreboard 5; the first wait on it comes after the hand-over. The odd's `STG.E.STRONG.GPU` follows its pickup's `SYNCS.PHASECHK.TRANS64.TRYWAIT`.

**Result** (GPU 7 as backfill, shared with another member's processes; [outputs/](outputs/)). Store dclk is the odd's store issue, from its post-barrier start, in cycles. REAL read 1 in **0** trials in every row.

| Block, build | REAL trials, store dclk | CAL read 1 / 100,000 by spin (store dclk) |
|---|---|---|
| backlog 0, both | 200,000 each; 758 (13.3), 824 (12.9) | 0 at every spin 0–3072 (263–3337); 2 at spin 768 (12.9) |
| backlog 16, 13.3 | 200,000; 935–1092, min 908 | 100,000 (223), 99,999 (513), 0 (745–2311), 2 (3297) |
| backlog 32, 13.3 | 200,000; 1448, min 1426 | ≥ 99,911 up to spin 768 (1034), 0 at 1024 (1266) and later |
| backlog 64, 13.3 | 800,000; 2539, min 2436 | 99,999 (2020), 4,068 (2136), 436 (2252), 397 (2368), 345 (2426), 311 (2542), 118 (2658), 48 (2774), 22 (3296) |
| backlog 64, 12.9 | 800,000; 2589, min 2468 | 99,999 (2000), 7,867 (2102), 568 (2204), 413 (2306), 411 (2408), 348 (2510), 317 (2612), 70 (2714), 2 (3258) |
| page mode, both | 16,000 each; 758, 824 | 0 at every spin (8,000 each) |
| flood 60, both | 200,000 each; 757, 823 | 0 at spins 0, 512, 1024 |

12.9's backlog 16 and 32 rows have the same shape ([outputs/sweep-12.9.txt](outputs/sweep-12.9.txt)). REAL's store is 30–40 cycles later, and the window closes between 501 and 739, and between 980 and 1218.

**What it says.**
- **No window without a backlog.** A cold load that reaches L2 first reads the old value, however late its data returns (about 890 cycles), so neither page mode nor the flood opened one.
- **The backlog opens a window,** and the hand-over waits behind it. REAL's store moved from 758 to about 935, 1,448 and 2,539 cycles at backlogs 0, 16, 32 and 64, while the even's data returned at the same time in REAL and CAL (2,588 against 2,594 at backlog 32; 3,846 against 3,830 at 64). So the even's `X` request left the SM at the same time in both arms, and the hand-over left after it.
- **Backlogs 16 and 32:** REAL's earliest store lies past the control's window, so those zeros are delay-explained.
- **Backlog 64 separates the two.** Some `X` requests stay queued past 2,500 cycles; a fixed delay still reads 1 there. Weighting each REAL trial's 256-cycle store-time bucket by the control's rate at the bucket's later edge, delay alone predicts 1,801 (13.3) and 2,020 (12.9) reads of 1 in 800,000. REAL showed none (Poisson probability below e^-1800). The hand-over is late exactly when the load is.
- **For the model:** D-PA is not refuted, and for an earlier load against a later store the B300 keeps its order beyond a matched delay. `Exec.Joins` admits the read, looser than the B300 here and so sound; whether to grant D-PA is a model decision this record informs.

**What stays open.** One machine, one SM pair, two ptxas builds and the relaxed GPU-scope load only (no weak, L1-allocating or shared load). The mechanism is inferred from timing, not observed: the hand-over (`UTCATOMSWS`, then a `SYNCS.ARRIVE` to the peer) leaving the SM in order behind earlier global requests. An earlier store against a later load (T1545) is still delay-confounded. Earlier builds of this test gave the same zeros and are not kept: without the backlog argument; with the backlog consumed inside its loop, which waits on it; before page mode.

**Files.**
- [outputs/](outputs/): per block and build, with the histograms and `nvidia-smi` lines.
- [sass-excerpts.txt](sass-excerpts.txt) and [sha256.txt](sha256.txt). The binaries are kept with the job's raw outputs and hashed there.
- Rerun on one board-held GPU: `OUT=<dir> BINDIR=<dir> bash hardware/tests/alloc-lb-dpa/drive.sh`, with `QS=64 REPS=6 SPINS="1800 … 2500"` for the matched block, `QS=0 N=8000 PAGES=1` for page mode, and `QS=0 FLOODS=60 SPINS="0 512 1024"` for the flood.
- Run December 20, 2026, 04:31–04:35 EST, on a B300 SXM6 AC, driver 620.70.10, with ptxas 13.3.73 and 12.9.86.
