# T1450 (cta2-whole, B300): the odd ring's relay priced on the whole fa4-clc-causal-2cta

**Result.** On the whole captured `fa4-clc-causal-2cta`, launched as captured, the pick's G1 relay costs ×1.14–1.16 beyond E-reacquire. That holds at the production shape (batch 4, 32 heads, seqlen 8,192) and at T1448's two shapes (seqlen 4,096 and 8,192), under both ptxas 13.3.73 and 12.9.86. It is more than the reduced copy's ×1.083–1.098 (T1448): the kernel pays more than the copy that was argued to bound it.

The price is the relay's own. A, which is E with the relay's thirteen `.acquire.cluster` EMPTY waits but no relay, reads ×0.997–1.003 over E, so G1 over A equals G1 over E within 0.4%. E-reacquire itself is free at these shapes (×0.997–1.002).

The relay-warp route is no alternative on this kernel: G4 over G1 reads ×1.93–3.00. A 17th warp leaves the softmax 128 registers instead of 192, and that register plan alone (W) costs ×2.82–3.34 at production, f4k and f8k. ptxas reports 1.2–1.3 KB of spill stores a thread there, kernel-wide; that the price comes from them is an argument. The relay warp then adds ×1.026–1.038 over W.

At the witness shape (one cluster, one tile) G1 over E reads ×1.009, but the witness prices latency, not throughput, and its calibration is biased (below).

Every arm's output equals B's bit for bit, before and after timing, at every shape under both toolchains, and B meets FA4's reference.

**What it decides.**
- **D174's question stands, on fa4's own measurement.** The test's rule, stated before the run (its README, "What the readings decide"), was: if G1 over E is above 1% at a shape, the D174 question stands on fa4's measurement there. That is the case at production, f4k and f8k under both toolchains, with every interval's lower end at least 13.5% above 1, far beyond any noise (the widest half-width is 0.5%). The answer to "may a `tcgen05` completion carry the fill its MMA's issue carried?" is worth about 15% of this kernel's time.
- **The relay-warp route (G4) is no alternative for this kernel.** The basis is G4 over G1, ×1.93–3.00 at every shape: the route costs 2–3 times what the producer's relay does. Its register plan costs ×2.8–3.3 (the test's rule: "the relay warp is not free on this kernel"), and its protocol another 2.5–3.8% beyond that. A route without an added warp, the relay folded into an existing warp (untried alternative), is untested.
- **Free by this record, on the whole kernel:** E-reacquire at production, f4k and f8k (×0.997–1.002 over B), and the `.acquire.cluster` EMPTY waits (A over E ×0.997–1.003).

**Status.**
- **Prices:** B, `sm_103a`, one run under offline ptxas 13.3.73 and 12.9.86. Each toolchain is judged by its own rows, never pooled. The production, f4k and f8k cells are `inc.`: clock-event reason `0x4` (the software power cap) appears in most of their GPU samples (59–70 of 68–91). The witness cells are clean.
- **HW (functional):** every arm's O and LSE are bitwise equal to B's (`match=bitwise`), before and after timing, at all four shapes under both toolchains. B meets FA4's causal reference: max |O − ref| 0.0043 and max |LSE − ref| 6.3e-6 at production, with no poison word left.
- **`ptxas` (static lowering):** 14 builds, all audit PASS ([13.3.73/G1.audit](13.3.73/G1.audit), and the rest beside it). The SASS facts are below.

## Run

- **When and where:** November 25, 2026, 09:16:47–09:21:28 by the GPU samples' host clock (the first and last rows of `gpu.csv`), one B300 SXM6 AC (148 SMs, driver 13040).
- **Test source:** `hardware/tests/cta2-whole/` at `b57ac902b`. The run's `head.txt` is empty, because the host's copy of the source was not a git checkout. Every archived PTX and `.sites` file (14 of 14) is byte-identical to `edit.py`'s output at `b57ac902b` on the captured kernel, whose SHA-256 is in [kernel.sha256](kernel.sha256).
- **Command:** its `go.sh` with defaults: two toolchains, shapes production, witness, f4k and f8k, 400 rounds per bench, arms B E A G1 W G4 CAL plus R. The preflight inside the run passed all 14 builds, every bench exited 0, and the run exited 0 ([log](whole.out)).
- **Archive:** per toolchain, every arm's PTX, `.sites`, cubin, SASS, ptxas `-v` log and audit; per bench, `summary.md`, `timing.csv`, `checks.txt`, `bench.out`, `gpu.csv` and `apps.txt`; and the run's manifest [sha256.txt](sha256.txt). It verifies against the original run directory. In this archive, every file verifies except three: the redacted `kernel.sha256`, and `harness/harness` and `harness/build.log`, which are not archived (the built binary, and an empty build log).
  - Two files were redacted for a home path: the log's first line, and the path in `kernel.sha256` (now `kernels/in-scope/...`). The manifest's entry for `kernel.sha256` is the unredacted file's.
  - No other compute process was on the GPU (`apps.txt` is empty in every bench).
- **Tensor maps:** launched with the B300 driver's `cuTensorMapEncodeTiled` of the captured geometry. The captured bytes differ from it in every map and at every shape: word 1 by bit 1 (`0x20000246532` captured, `0x20000246530` driver), and words 8 and 9, which are 0 in the capture and nonzero from the driver (for example Q's `0x4000` and `0x400`) ([13.3.73/production/checks.txt:1](13.3.73/production/checks.txt?plain=1#L1)). The finding is cta2-launch's, posted on #215.

## Geometry

The [test's README](../../tests/cta2-whole/README.md) (at `b57ac902b`) gives the arms, checks and timing.
- **Launches:** the captured ones, `../cta2-launch/launches.hpp`. Each is 512 threads, a (2, 1, 1) cluster, 232,448 bytes of dynamic shared memory and one CTA per SM, taking tiles by `try_cancel`.
  - `production`: batch 4, 32 heads, seqlen 8,192: 2,048 clusters.
  - `f4k`: 1 × 32 × 4,096, 256 clusters.
  - `f8k`: 1 × 16 × 8,192, 256 clusters.
  - `witness`: 1 × 1 × 512 queries × 768 keys, one cluster and one tile, so no `try_cancel` claim and 6 of its 12 KV fills are refills.
- **Arms** (each a set of line edits of the captured PTX, listed in its `.sites`):
  - **B:** the kernel.
  - **R:** B's cubin as a second module (the A/A control).
  - **E:** E-reacquire's six waits.
  - **A:** E plus the 13 producer EMPTY waits made `.acquire.cluster`.
  - **G1:** E plus the pick's relay. The even producer's elected lane, after E's FULL wait, arrives `.release.cluster` on the odd CTA's EMPTY word of every refilled stage, and in the drain. The odd EMPTY words count two, and the EMPTY waits are A's.
  - **W:** 544 threads, `.maxnreg 96`, the softmax's `setmaxnreg.inc` at 128, and an added warp 16 that exits.
  - **G4:** W's plan with relay warp, plus E's and A's waits, the odd counts, and a CLC hand-back count of 1,088.
  - **CAL:** B with thread 0 of every CTA spinning before the second cluster barrier, for a number of clock64 cycles set to 1% of B's median launch time.
- **Statistics:** a ratio is an arm's microseconds per launch over its adjacent B batch's, per round, over a CUDA graph of L launches (L chosen for samples of about 4 ms). Intervals are 95% t intervals over 400 rounds. The pairs rotate X B B Y.

## Readings

"G1 over E" is the decision's reading (HW-G1). "G4 over W" holds E's and A's waits, the relay warp and its hand-back. Each cell is a mean over B (or over the arm named) with its 95% interval.

**ptxas 13.3.73**

| bench | B median µs (beside E) | R over B (A/A), sd | CAL over B | E over B | A over E | G1 over E | G1 over A | W over B | G4 over W | G4 over B | evidence |
|---|---:|---|---|---|---|---|---|---|---|---|---|
| `production` | 1398.97 | 1.0005 [0.9977, 1.0032], 0.0280 | 1.0074 [1.0047, 1.0101] | 1.0016 [0.9989, 1.0043] | 1.0025 [0.9988, 1.0062] | 1.1463 [1.1413, 1.1513] | 1.1439 [1.1396, 1.1483] | 3.3356 [3.3240, 3.3472] | 1.0302 [1.0254, 1.0350] | 3.4327 [3.4204, 3.4450] | [13.3.73/production:15–30](13.3.73/production/summary.md?plain=1#L15-L30) |
| `f4k` | 124.73 | 1.0014 [1.0006, 1.0023], 0.0089 | 1.0096 [1.0086, 1.0106] | 1.0007 [0.9998, 1.0017] | 1.0007 [0.9994, 1.0021] | 1.1554 [1.1536, 1.1571] | 1.1546 [1.1529, 1.1564] | 3.0456 [3.0416, 3.0496] | 1.0261 [1.0242, 1.0281] | 3.1247 [3.1203, 3.1291] | [13.3.73/f4k:15–30](13.3.73/f4k/summary.md?plain=1#L15-L30) |
| `f8k` | 223.46 | 1.0007 [0.9994, 1.0020], 0.0134 | 1.0115 [1.0103, 1.0127] | 1.0005 [0.9992, 1.0019] | 0.9993 [0.9974, 1.0012] | 1.1561 [1.1540, 1.1582] | 1.1571 [1.1549, 1.1593] | 3.2667 [3.2614, 3.2720] | 1.0262 [1.0238, 1.0286] | 3.3514 [3.3457, 3.3571] | [13.3.73/f8k:15–30](13.3.73/f8k/summary.md?plain=1#L15-L30) |
| `witness` | 13.40 | 1.0002 [1.0001, 1.0003], 0.0010 | 1.0303 [1.0302, 1.0304] | 1.0070 [1.0070, 1.0071] | 1.0037 [1.0036, 1.0038] | 1.0086 [1.0085, 1.0087] | 1.0049 [1.0048, 1.0050] | 1.9516 [1.9515, 1.9518] | 1.0247 [1.0246, 1.0248] | 1.9999 [1.9997, 2.0000] | [13.3.73/witness:15–30](13.3.73/witness/summary.md?plain=1#L15-L30) |

**ptxas 12.9.86**

| bench | B median µs (beside E) | R over B (A/A), sd | CAL over B | E over B | A over E | G1 over E | G1 over A | W over B | G4 over W | G4 over B | evidence |
|---|---:|---|---|---|---|---|---|---|---|---|---|
| `production` | 1440.13 | 1.0016 [0.9987, 1.0045], 0.0298 | 1.0047 [1.0023, 1.0072] | 0.9998 [0.9970, 1.0025] | 0.9970 [0.9936, 1.0004] | 1.1396 [1.1350, 1.1441] | 1.1435 [1.1394, 1.1476] | 3.0305 [3.0212, 3.0397] | 1.0381 [1.0339, 1.0423] | 3.1435 [3.1332, 3.1538] | [12.9.86/production:15–30](12.9.86/production/summary.md?plain=1#L15-L30) |
| `f4k` | 125.23 | 1.0016 [1.0004, 1.0027], 0.0116 | 1.0074 [1.0064, 1.0085] | 0.9980 [0.9970, 0.9990] | 1.0000 [0.9986, 1.0014] | 1.1614 [1.1597, 1.1631] | 1.1615 [1.1598, 1.1632] | 2.8171 [2.8132, 2.8209] | 1.0297 [1.0278, 1.0317] | 2.9003 [2.8960, 2.9045] | [12.9.86/f4k:15–30](12.9.86/f4k/summary.md?plain=1#L15-L30) |
| `f8k` | 225.03 | 1.0002 [0.9989, 1.0014], 0.0129 | 1.0090 [1.0078, 1.0103] | 0.9968 [0.9955, 0.9981] | 1.0000 [0.9982, 1.0017] | 1.1619 [1.1597, 1.1641] | 1.1621 [1.1600, 1.1643] | 2.9917 [2.9871, 2.9964] | 1.0299 [1.0277, 1.0322] | 3.0806 [3.0753, 3.0859] | [12.9.86/f8k:15–30](12.9.86/f8k/summary.md?plain=1#L15-L30) |
| `witness` | 13.18 | 1.0001 [1.0000, 1.0001], 0.0008 | 1.0553 [1.0552, 1.0554] | 1.0192 [1.0192, 1.0193] | 1.0000 [0.9999, 1.0001] | 1.0091 [1.0090, 1.0092] | 1.0091 [1.0090, 1.0092] | 1.9153 [1.9151, 1.9154] | 1.0375 [1.0374, 1.0376] | 1.9871 [1.9869, 1.9873] | [12.9.86/witness:15–30](12.9.86/witness/summary.md?plain=1#L15-L30) |

The SM clock's median over each bench's GPU samples:
- 13.3.73: production 1,680 MHz, f4k 1,995, f8k 1,987, witness 2,032.
- 12.9.86: production 1,642, f4k 1,999, f8k 1,972, witness 2,032.
- Power medians are about 1.03–1.06 kW at production, f4k and f8k, and 254–257 W at witness.

## What the timer resolves (CAL and R)

- **f4k and f8k:** CAL reads ×1.0074–1.0115, every interval within [1.005, 1.015] under both toolchains, and the A/A means are within 0.16% of 1 (sd per round 0.9–1.3%). The timer sees 1% there.
- **production: it sees less than 1%, but not within the test's criterion.**
  - CAL reads ×1.0074 [1.0047, 1.0101] (13.3.73) and ×1.0047 [1.0023, 1.0072] (12.9.86). Both exclude 1, but their lower ends fall below 1.005.
  - The per-round sd is 2.8–3.0% under the power cap (0x4 in 70 of 88 and 69 of 91 samples), so a mean's half-width is about ±0.3%.
  - The spin was also short of 1%, by argument. It was sized at the clock CAL's thread 0 saw in its clock launches, 1.536 and 1.460 cycles/ns, and on B's 1,315 and 1,317 µs before timing. The benches' median SM clock was 1,680 and 1,642 MHz, and B ran 1,399 and 1,440 µs beside E during timing. At that clock the 20,195- and 19,234-cycle spins last about 12.0 and 11.7 µs, about 0.86% and 0.81% of those B times.
  - 13.3.73's interval holds 1.0086. 12.9.86's [1.0023, 1.0072] lies below 1.0081, which is unexplained.
  - Either way, G1's ×1.14 is some 50 half-widths from 1.
- **witness: the timer resolves 0.01% (A/A sd 0.08–0.10% per round), but CAL is biased and does not calibrate there.**
  - CAL reads ×1.0303 and ×1.0553 for a spin of 261 and 258 cycles (about 0.13 µs, 1% of 13.2–13.4 µs).
  - A likely mechanism, an argument from the listing rather than a measurement. Thread 0 reads the clock (0x0bf0 in 13.3.73's CAL.sass), then loads the spin count from global memory (`LDG.E.64`, 0x0c40). The loop from 0x0c90 compares the time since that clock read with the loaded count, all before the cluster barrier (0x0d20). So the spin cannot end before the load returns: each cluster's start is delayed by about the larger of the spin and that load's latency (plus CTA (0, 0, 0)'s two stores).
  - At a spin of 0.13 µs, a load of 0.3–0.6 µs would explain the 2–4.5% excess of a 13 µs launch; at a 1.3 ms launch it would be 0.02–0.05%. The load's latency is not measured, and which latency 12.9.86's larger excess comes from is not shown.

## Predictions against readings

The predictions came first. The README's first ones are at `fd7fd8742`, A's at `34459a72e`, and the post-preflight ones at `146af1ba1`, all before this run. No tensor-map prediction was written into the README; the tensor maps below are an observation.

**Met:**
- **Builds:** all 14 assemble and audit PASS. B is at 128 registers with no spill. W and G4 enter at 96 and meet their plan at 128, with spills far above 176's 8 bytes (1,220–1,268 bytes of spill stores, 1,476–1,576 of loads).
- **The edits' SASS:** G1 adds 13 MEMBAR.ALL.GPU and 26 CCTL.IVALL over B, A none and 26, and G4 3 and 26, under both toolchains (B: 0 and 2).
- **Checks:** `ok=1` and bitwise everywhere, W and G4 included.
- **R over B:** within ±0.3% at production, f4k and f8k (+0.02% to +0.16%), and within ±1% at witness (+0.01% to +0.02%).
- **A over E:** ×0.997–1.005 everywhere (×0.9970–1.0037).
- **G1 over A within 0.5% of G1 over E:** everywhere, the largest gap 0.39%.
- **G4 over G1 above 1, given W over B above G1 over A:** ×2.50–3.00 at production, f4k and f8k, and ×1.93–1.97 at witness.
- **W over B at witness:** ×1.95 and ×1.92, inside 1.1–2.0 (though above the most likely 1.2–1.5).

**Observed, not predicted in the README:** the tensor maps differ again, in word 1 and in words 8–9 (the descriptor's second half).
- **G1 over E at witness:** within the predicted 1.00–1.06 (×1.0086 and ×1.0091).

**Missed:**
- **G1 over E at production, f4k and f8k: predicted 1.00–1.04 (most likely 1.005–1.02); read ×1.140–1.162.** It is also above the reduced copy's ×1.083–1.098, whose bound argument fails here.
  - **Where it sits (G1.sass, 13.3.73).** At every fill the producer runs its EMPTY wait (SYNCS.PHASECHK on +0x50), ELECT, E's FULL wait (on +0x20), then the guarded `MEMBAR.ALL.CTA` and `MEMBAR.ALL.GPU` (0x1640, 0x1650) and the remote `SYNCS.ARRIVE.TRANS64.RED` (0x1680), and only then the stage's expect_tx (0x1690) and `UTMALDG` copies (0x1820). So the fence delays the even CTA's own refill, and the odd CTA's refill waits for the arrive behind it.
  - **Why more than in the copy is not shown by the listings.** T746 found a `.release.cluster` fence costs what is in flight, and the whole kernel's SM carries the softmax's, correction's and epilogue's traffic, which the copy left out. That is an argument, not a measurement.
  - **The fence carries the price:** A over E is ×1.00, so the `.acquire.cluster` waits (26 more CCTL.IVALL) are free, and the price is the relay's fence, arrive and count.
- **W over B at production, f4k and f8k: predicted 1.1–2.0 (most likely 1.2–1.5); read ×2.82–3.34.**
  - ptxas reports the kernel spilling 1,264 bytes and reloading 1,516 a thread at 96 registers with the softmax at 128 (13.3.73; 12.9.86: 1,220 and 1,476). Those are kernel-wide totals; that they sit in the softmax, whose registers dropped, and that they carry the price, is an argument.
  - That is 244 STL and 329 LDL in W.sass against B's none, against 8 bytes at 176.
- **G4 over W: predicted 0.995–1.01; read ×1.025–1.038.**
  - G4 over W holds E's and A's waits, which are free on B's plan, plus the relay warp and its hand-back. So the relay warp's protocol costs about 2.5–3.8% here.
  - Two arguments, neither shown by the listings. The kernel is three times slower under W, so a fence a fill should fit easily. One reason for the excess could be the relay warp's serial fences, each of which waits for what is in flight across a spilling SM. Another could be the CLC hand-back's two more warps.
- **E over B at witness (12.9.86): predicted 0.995–1.01; read ×1.0192** (13.3.73: ×1.0070, within).
  - E adds three spill stores and four (13.3.73) or six (12.9.86) reloads (STL and LDL in E.sass). B has none.
  - The argument: in a one-tile launch of 13 µs, a few local-memory round trips weigh about 1–2%. At production, f4k and f8k E is free (×0.997–1.002).
- **E, A and G1's reloads under 12.9.86:** predicted (after the first preflight) the same as 13.3.73's 16 bytes; read 24.
- **CAL:** predicted ×1.008–1.012 at production, f4k and f8k, and ×1.005–1.015 at witness. It missed at production (×1.0074, ×1.0047), at 12.9.86's f4k (×1.0074), and at witness (×1.0303, ×1.0553), for the reasons above. It was met at 13.3.73's f4k (×1.0096) and at both f8k benches (×1.0115, ×1.0090).
- **G1 over B within 0.5% of G1 over E:** missed at witness only (0.7% and 1.9%), by E's witness price.
- **G4 over B within 1% of W over B:** missed by G4 over W's 2.5–3.8%.

## The SASS facts

- **G1** (both toolchains) adds 13 MEMBAR.ALL.GPU and 26 CCTL.IVALL over B. Its body holds B's 10 UTMALDG, and 4 more sit in collective fallback blocks after the last EXIT, as in E and A.
- **E, A and G1** spill 12 bytes and reload 16 (13.3.73) or 24 (12.9.86). The stores are in the prologue, before the roles' dispatch (0x0230, 0x0240 in 13.3.73's E.sass), and the reloads later in the roles' code.
- **W and G4** enter at 96 registers. The softmax's `USETMAXREG.TRY_ALLOC` asks 128, which the releases (4 × 48 + 4 × 16 a lane) exactly cover.
- **CAL's start** has the `LDG.E.64` of the spin count, two `STG.E.64` in CTA (0, 0, 0), the clock reads and the spin loop, all before the second cluster barrier.
