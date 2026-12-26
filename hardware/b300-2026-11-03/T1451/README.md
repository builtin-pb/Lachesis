# T1451 (cta2-whole, B300): cheaper relays for the odd ring on the whole fa4-clc-causal-2cta

**Result.** On the whole captured `fa4-clc-causal-2cta`, one fence for each K/V pair of relays, made after the even producer's K copies (G9), costs ×1.0036–1.0109 over E-reacquire at production, f4k and f8k under ptxas 13.3.73 and 12.9.86. The pick's relay (G1, one `.release.cluster` arrive per fill) costs ×1.111–1.154 in the same run.
- G9 is free within 1% at production and f8k under both toolchains. At f4k it straddles 1% under both: ×1.0098 [1.0086, 1.0110] (13.3.73) and ×1.0109 [1.0097, 1.0122] (12.9.86).
- The same pairs with the fence before the K copies (G8) read ×1.0087–1.0153, free nowhere. G9 is below G8 in every cell at those shapes, by ×0.9944–0.9965, with intervals excluding 1.
- **G1's cost is its fences.** F, with a `fence.acq_rel.cluster` at each of G1's 13 relay sites and no arrive or count change, reads ×1.105–1.153 over A. That is within 0.006 of G1 over A in every cell. The arrives, the odd counts and the odd producer's waiting on them add ×1.009–1.013 (G7 over F).
- **The fence-then-relaxed-arrive form alone saves nothing.** It costs ×1.006–1.010 more than the release arrive (G7 over G1), its CCTL.IVALL included.
- **Halving the fences removes almost all of the price.** G8 over G7 reads ×0.865–0.903: 90–95% of G7's excess over E goes, not half.

Every arm's output equals B's bit for bit, before and after timing, at every shape under both toolchains.

**What it decides, by the rules committed before the run** (`hardware/tests/cta2-whole/README.md`, "What the readings decide", at `50ebec37e` and `9df65b80d`).
- **"G8 or G9 free within 1% at production, f4k and f8k under both toolchains": not met.**
  - G9 is free in 4 of the 6 cells and straddles 1% in the other 2 (f4k); G8 is free in none (table below).
  - So by that rule D174's question is not removed for fa4.
  - The rule names a route only when it is met, and its other branch ("G8 and G9 above 1% at a shape") is not triggered either: at f4k G9 straddles 1% rather than exceeding it. So no committed rule picks a route.
- **"G9 below G8 beyond their intervals: where the fence sits matters": met in all six cells.** G9 over G8's upper ends are 0.9959–0.9977, and the two arms' intervals over E are disjoint in every cell.
  - A fence after the refill's copies, where the producer would wait anyway, costs less than one before them (by 0.35–0.56%), and later routes should fence where the producer would idle.
- **The branches for a non-free reading are not reached as worded:** neither "about half of G1's excess" nor "near G1" applies.
  - Of G7's excess over E, G8 keeps 5–10% and G9 2–7%.
  - That tests the prediction, not a rule: "G8's size tells the two apart". It fits the producer-throughput reading stated before the run (G1's two serial fences per iteration outlast the consumer's iteration, one does not), not a fixed cost per fence to the SM, which would have halved the price. That reading is an argument.
  - What remains is about what G7 over F gives the arrives (×1.009–1.013); that the arrives carry G9's remaining ~1% is also an argument.

**Beyond the committed rules (my reading, not a rule's output).**
- **D174's question's stake.** What D174 would buy on fa4 falls from G1's ×1.11–1.15 to G9's ×1.0036–1.0109, under 1% at production and f8k.
  - These are means. At f4k the intervals reach 1.0110 and 1.0122.
  - Every decision cell is `inc.` for the power cap, and G1 moved by up to −0.035 from T1450 as the production clock fell, so G9's borderline f4k reading may move with the clock too.
  - Whether about 1% at f4k warrants asking D174 is for whoever weighs it.
- **The relay I would give the two-CTA pick on fa4 is G9's form:** ×1.0036–1.0109 over E-reacquire, ×0.998–1.010 over B.
  - It is the cheapest relay tested on the existing warps at production, f4k and f8k.
  - At the one-tile witness it is the most expensive (×1.0147 and ×1.0199 over E, against G1's ×1.0048 and ×1.0087 and G7's ×1.0013 and ×1.0028), a latency the decision shapes do not show.
  - The form:
    - **Per K fill:** after the K fill's copies and before the producer's next EMPTY wait, the even producer's elected lane (the lane E-reacquire's K-site wait elected; `elect.sync` elects the same lane for the same membermask) does three things:
      - it waits the FULL word of the next stage (the V stage this pair refills) at its parity;
      - it makes one `fence.acq_rel.cluster`;
      - it makes two `mbarrier.arrive.relaxed.cluster`, for the K and V stages' previous fills.
    - **At K0:** the same fence also covers Q0's and Q1's relays, after waiting their FULL words, before the Q EMPTY waits.
    - **The drain:** keeps a fence per relay.
    - **Odd counts and waits:** G1's odd counts and `.acquire.cluster` EMPTY waits.
    - In the protocol model, `sim.py`'s mutant without the added FULL wait fails, in 433 of 1,400 schedules: the model needs that wait.
  - The model's design reads the form as a release: an mbarrier arrive is an end, `.relaxed` included, and a release fence before it in program order is its release side (`Lachesis/design/Consistency.md`, "Ends and observations" and "Sides"). This is not checked in Lean.

**Status.**
- **Prices:** B, `sm_103a`, one run under offline ptxas 13.3.73 and 12.9.86, each toolchain judged by its own rows.
  - The production, f4k and f8k cells are `inc.`: clock-event reason `0x4` (the software power cap) appears in 63–76 of each bench's 72–101 GPU samples.
  - The witness cells are clean.
- **HW (functional):** `ok=1` on all 20 check lines per bench, before and after timing, at every shape under both toolchains. Every arm compared with B is `match=bitwise` (18 of the 20 lines; B's own two are the reference), and B meets FA4's reference.
- **`ptxas` (static lowering):** 18 builds, all audit PASS. The SASS facts are below.

## Run

- **When and where:** November 25, 2026, 13:10:23–13:15:32 by the GPU samples' host clock (the first and last rows of the `gpu.csv` files), one B300 SXM6 AC (148 SMs, driver 13040).
- **Test source:** `hardware/tests/cta2-whole/` at `597f55a90`. `head.txt` is empty, since the host's copy was not a git checkout. Every archived PTX and `.sites` file (18 of 18) is byte-identical to `edit.py`'s output at `597f55a90` on the captured kernel, whose SHA-256 is in [kernel.sha256](kernel.sha256).
- **Command:** `go.sh` with its defaults: two toolchains; shapes production, witness, f4k and f8k; 400 rounds; arms B E A G1 G7 F G8 G9 CAL plus R. The preflight inside the run passed 18 of 18, `timed.txt` lists all nine arms under both toolchains, every bench exited 0, and the run exited 0 ([log](whole.out)).
- **Archive:**
  - Per toolchain: every arm's PTX, `.sites`, cubin, SASS, ptxas `-v` log and audit.
  - Per bench: `summary.md`, `timing.csv`, `checks.txt`, `bench.out`, `gpu.csv` and `apps.txt`.
  - The run's manifest, [sha256.txt](sha256.txt): every listed file verifies but three. The redacted `kernel.sha256` fails, and `harness/harness` and `harness/build.log` are not archived (the built binary and an empty build log), as in T1450.
  - Two files were redacted for a home path: the log's first line, and the path in `kernel.sha256` (now `kernels/in-scope/...`).
  - No other compute process was on the GPU: `apps.txt` is empty in every bench.
- **Tensor maps:** the B300 driver's encoding of the captured geometry. The captured bytes differ in word 1 and words 8–9 of every map, as in T1450 (`checks.txt`, `bench.out`).
- **Clocks:** the SM clock's median per bench was:

  | Toolchain | production | f4k | f8k | witness |
  |---|---|---|---|---|
  | 13.3.73 | 1,428 MHz | 1,927 | 1,912 | 2,032 |
  | 12.9.86 | 1,440 | 1,920 | 1,912 | 2,032 |

  - Power medians: 1,048–1,079 W at production, f4k and f8k; 256–258 W at witness.
  - Production ran 200–250 MHz slower than in T1450 (1,680 and 1,642 MHz), and B's median there is 1,631–1,632 µs against T1450's 1,399–1,440.

## Geometry

The [test's README](../../tests/cta2-whole/README.md) (at `597f55a90`) gives the arms, checks, timing and audit.
- **Launches:** as in T1450, the captured ones: 512 threads, (2, 1, 1) clusters, 232,448 bytes of dynamic shared memory, one CTA per SM, tiles by `try_cancel`. The shapes:
  - `production`: 4 × 32 × 8,192, 2,048 clusters;
  - `f4k`: 1 × 32 × 4,096, 256 clusters;
  - `f8k`: 1 × 16 × 8,192, 256 clusters;
  - `witness`: one cluster, one tile of 6 KV blocks.
- **Arms:** B, R, CAL, E, A and G1 are T1450's, written byte for byte as there. The new ones:
  - **G7:** G1 with each relay a `fence.acq_rel.cluster` and a `.relaxed.cluster` arrive.
  - **F:** A with a `fence.acq_rel.cluster` (G7's fence) at each of G1's 13 relay sites, under G1's guards, and no arrive or count change.
  - **G8:** one fence for each K/V pair at the K fill, after E's wait and before the K copies. The tile's K0, V0, Q0 and Q1 relays share K0's fence. The drain is G7's.
  - **G9:** G8 with each K fill's waits, fence and relays after its copies, before the producer's next EMPTY wait (K:447 for K0, K:626 for Kj). A tile of n KV blocks makes n fences in G8 and G9, against G1's 2n + 2.
- **Statistics:** each ratio is an arm's microseconds per launch over its adjacent B batch's, per round, over a CUDA graph of L launches. Intervals are 95% t intervals over 400 rounds; the arms rotate in X B B Y pairs. "Free within 1%": the interval's upper end is at most 1.01. "Above 1%": its lower end exceeds 1.01.

## Readings

Each cell is a mean with its 95% interval: the arm over the arm named, round by round.

**The decision cells** (G8 and G9 over E, at production, f4k and f8k):

| ptxas | bench | G8 over E | reading | G9 over E | reading |
|---|---|---|---|---|---|
| 13.3.73 | production | 1.0094 [1.0081, 1.0107] | straddles 1% | 1.0055 [1.0042, 1.0067] | free within 1% |
| 13.3.73 | f4k | 1.0134 [1.0122, 1.0146] | above 1% | 1.0098 [1.0086, 1.0110] | straddles 1% |
| 13.3.73 | f8k | 1.0094 [1.0079, 1.0109] | straddles 1% | 1.0036 [1.0021, 1.0051] | free within 1% |
| 12.9.86 | production | 1.0120 [1.0107, 1.0133] | above 1% | 1.0081 [1.0068, 1.0094] | free within 1% |
| 12.9.86 | f4k | 1.0153 [1.0142, 1.0165] | above 1% | 1.0109 [1.0097, 1.0122] | straddles 1% |
| 12.9.86 | f8k | 1.0087 [1.0072, 1.0102] | straddles 1% | 1.0037 [1.0021, 1.0054] | free within 1% |

**ptxas 13.3.73**

| bench | B median µs (beside E) | R over B, sd | CAL over B | E over B | A over E | G1 over E | G7 over E | F over A | G8 over E | G9 over E | G9 over B | evidence |
|---|---:|---|---|---|---|---|---|---|---|---|---|---|
| production | 1630.65 | 0.9998 [0.9989, 1.0007], 0.0092 | 1.0098 [1.0089, 1.0108] | 0.9987 [0.9978, 0.9996] | 0.9999 [0.9986, 1.0012] | 1.1112 [1.1098, 1.1126] | 1.1194 [1.1179, 1.1209] | 1.1054 [1.1039, 1.1068] | 1.0094 [1.0081, 1.0107] | 1.0055 [1.0042, 1.0067] | 1.0040 [1.0032, 1.0049] | [13.3.73/production:17–39](13.3.73/production/summary.md?plain=1#L17-L39) |
| f4k | 131.94 | 1.0007 [0.9998, 1.0015], 0.0087 | 1.0097 [1.0089, 1.0106] | 1.0000 [0.9992, 1.0008] | 1.0006 [0.9995, 1.0018] | 1.1393 [1.1380, 1.1406] | 1.1459 [1.1445, 1.1472] | 1.1326 [1.1313, 1.1339] | 1.0134 [1.0122, 1.0146] | 1.0098 [1.0086, 1.0110] | 1.0097 [1.0089, 1.0105] | [13.3.73/f4k:17–39](13.3.73/f4k/summary.md?plain=1#L17-L39) |
| f8k | 235.61 | 1.0007 [0.9996, 1.0018], 0.0113 | 1.0109 [1.0097, 1.0120] | 0.9988 [0.9977, 0.9999] | 1.0010 [0.9995, 1.0025] | 1.1456 [1.1438, 1.1475] | 1.1552 [1.1533, 1.1570] | 1.1402 [1.1384, 1.1419] | 1.0094 [1.0079, 1.0109] | 1.0036 [1.0021, 1.0051] | 1.0023 [1.0011, 1.0035] | [13.3.73/f8k:17–39](13.3.73/f8k/summary.md?plain=1#L17-L39) |
| witness | 12.89 | 1.0003 [1.0003, 1.0004], 0.0007 | 1.0393 [1.0392, 1.0394] | 1.0140 [1.0140, 1.0141] | 0.9999 [0.9998, 1.0000] | 1.0048 [1.0047, 1.0049] | 1.0013 [1.0012, 1.0014] | 1.0046 [1.0045, 1.0047] | 1.0098 [1.0097, 1.0098] | 1.0147 [1.0146, 1.0148] | 1.0289 [1.0289, 1.0290] | [13.3.73/witness:17–39](13.3.73/witness/summary.md?plain=1#L17-L39) |

| bench | G1 over A | G7 over G1 | G7 over F | G8 over G7 | G9 over G8 |
|---|---|---|---|---|---|
| production | 1.1114 [1.1100, 1.1129] | 1.0074 [1.0063, 1.0086] | 1.0129 [1.0118, 1.0141] | 0.9018 [0.9006, 0.9030] | 0.9962 [0.9949, 0.9974] |
| f4k | 1.1386 [1.1373, 1.1399] | 1.0059 [1.0047, 1.0070] | 1.0112 [1.0101, 1.0124] | 0.8845 [0.8834, 0.8855] | 0.9965 [0.9953, 0.9977] |
| f8k | 1.1446 [1.1429, 1.1464] | 1.0085 [1.0069, 1.0100] | 1.0124 [1.0108, 1.0141] | 0.8739 [0.8726, 0.8753] | 0.9944 [0.9928, 0.9959] |
| witness | 1.0048 [1.0048, 1.0049] | 0.9965 [0.9964, 0.9966] | 0.9968 [0.9967, 0.9969] | 1.0084 [1.0083, 1.0085] | 1.0049 [1.0048, 1.0050] |

**ptxas 12.9.86**

| bench | B median µs (beside E) | R over B, sd | CAL over B | E over B | A over E | G1 over E | G7 over E | F over A | G8 over E | G9 over E | G9 over B | evidence |
|---|---:|---|---|---|---|---|---|---|---|---|---|---|
| production | 1632.15 | 1.0006 [0.9996, 1.0017], 0.0108 | 1.0084 [1.0074, 1.0094] | 0.9940 [0.9930, 0.9949] | 0.9986 [0.9972, 1.0001] | 1.1128 [1.1112, 1.1144] | 1.1214 [1.1199, 1.1230] | 1.1106 [1.1089, 1.1122] | 1.0120 [1.0107, 1.0133] | 1.0081 [1.0068, 1.0094] | 1.0019 [1.0010, 1.0029] | [12.9.86/production:17–39](12.9.86/production/summary.md?plain=1#L17-L39) |
| f4k | 131.93 | 1.0000 [0.9992, 1.0008], 0.0086 | 1.0092 [1.0084, 1.0100] | 0.9965 [0.9956, 0.9973] | 1.0010 [0.9997, 1.0022] | 1.1434 [1.1420, 1.1448] | 1.1515 [1.1501, 1.1529] | 1.1401 [1.1387, 1.1416] | 1.0153 [1.0142, 1.0165] | 1.0109 [1.0097, 1.0122] | 1.0073 [1.0064, 1.0081] | [12.9.86/f4k:17–39](12.9.86/f4k/summary.md?plain=1#L17-L39) |
| f8k | 235.75 | 1.0006 [0.9994, 1.0017], 0.0118 | 1.0073 [1.0061, 1.0085] | 0.9945 [0.9934, 0.9956] | 0.9989 [0.9973, 1.0005] | 1.1541 [1.1522, 1.1560] | 1.1659 [1.1640, 1.1678] | 1.1526 [1.1509, 1.1544] | 1.0087 [1.0072, 1.0102] | 1.0037 [1.0021, 1.0054] | 0.9981 [0.9969, 0.9992] | [12.9.86/f8k:17–39](12.9.86/f8k/summary.md?plain=1#L17-L39) |
| witness | 12.79 | 1.0001 [1.0000, 1.0002], 0.0007 | 1.0417 [1.0415, 1.0418] | 1.0154 [1.0153, 1.0155] | 1.0003 [1.0002, 1.0004] | 1.0087 [1.0086, 1.0088] | 1.0028 [1.0026, 1.0029] | 1.0064 [1.0063, 1.0065] | 1.0130 [1.0129, 1.0131] | 1.0199 [1.0198, 1.0200] | 1.0356 [1.0355, 1.0357] | [12.9.86/witness:17–39](12.9.86/witness/summary.md?plain=1#L17-L39) |

| bench | G1 over A | G7 over G1 | G7 over F | G8 over G7 | G9 over G8 |
|---|---|---|---|---|---|
| production | 1.1144 [1.1128, 1.1161] | 1.0079 [1.0066, 1.0092] | 1.0114 [1.0100, 1.0127] | 0.9025 [0.9013, 0.9037] | 0.9962 [0.9949, 0.9975] |
| f4k | 1.1424 [1.1410, 1.1438] | 1.0072 [1.0060, 1.0083] | 1.0092 [1.0079, 1.0104] | 0.8818 [0.8807, 0.8828] | 0.9957 [0.9946, 0.9968] |
| f8k | 1.1555 [1.1536, 1.1574] | 1.0103 [1.0087, 1.0120] | 1.0129 [1.0112, 1.0146] | 0.8653 [0.8639, 0.8667] | 0.9952 [0.9936, 0.9968] |
| witness | 1.0084 [1.0083, 1.0085] | 0.9941 [0.9940, 0.9942] | 0.9961 [0.9960, 0.9962] | 1.0102 [1.0101, 1.0103] | 1.0068 [1.0067, 1.0069] |

## What the timer resolves (CAL and R)

- **production, f4k and f8k:** CAL reads ×1.0073–1.0109, every interval within [1.005, 1.015] under both toolchains, so the timer sees 1% at all three decision shapes.
  - Production meets the criterion this time, unlike in T1450.
  - Yet by its calibration line the spin was about 0.8% of B's timed median: 18,467 and 19,194 cycles, sized on a B of 1,324–1,329 µs, are 12.9–13.3 µs at the bench's median clock, against 1,631 µs. Why CAL reads ×1.0098 and ×1.0084 is not shown.
  - The A/A means are within 0.07% of 1, sd per round 0.86–1.18%.
- **witness:** A/A resolves 0.01% (sd 0.07%). CAL reads ×1.039 and ×1.042, biased high as in T1450 (×1.030, ×1.055), so it does not calibrate there. T1450 argues the cause: the spin count's global load lies inside the spin.

## Predictions against readings

The predictions were committed at `50ebec37e`, and G9's revised after the review at `9df65b80d`, both before this run (test README, "arms, before any run"). Each is judged per toolchain at the cells it names.

**Met:**
- **Builds:** all 18 assemble and audit PASS. G7, F, G8 and G9 enter at 128 registers. G7 and F spill as E, A and G1 do: 12 bytes stored, and 16 (13.3.73) or 24 (12.9.86) loaded. G8 and G9 spill exactly the same; the prediction allowed a few bytes more, which did not occur.
- **SASS, as predicted:**
  - MEMBAR.ALL.GPU 13 more than B in G7 and F, 9 in G8 and G9, +0 against each arm's sites.
  - CCTL.IVALL 39, 39, 35 and 35 more.
  - PHASECHK probes 26, 26, 34 and 34 more.
  - Remote arrives 13 more in G7, G8 and G9, none in F.
  - G9's own `elect.sync` adds collective fallback copies: 6 UTMALDG there against the others' 4, reported, not judged.
  - Each `.relaxed.cluster` arrive is a bare `SYNCS.ARRIVE.TRANS64.RED.A1T0`, as 21 of B's 23 remote arrives are: G8's and G9's 13 relays come with 9 MEMBAR.ALL.GPU.
- **Checks:** `ok=1` everywhere, and `match=bitwise` for every arm compared with B.
- **The repeated arms:** R within ±0.3% (−0.02% to +0.07%). A over E 0.997–1.005 (×0.9986–1.0010). CAL within [1.005, 1.015] at f4k and f8k (×1.0073–1.0109); production was allowed either way and sees 1%.
- **G7 over G1 0.99–1.02 at every shape:** ×0.9941–1.0103.
- **F over A 1.10–1.17 at production, f4k and f8k:** ×1.1054–1.1526. Within 0.02 of G1 over A in every cell; the largest gap is 0.0060.
- **G7 over F 0.99–1.03:** ×0.9961–1.0129.
- **G8 over E 1.00–1.05, most likely 1.00–1.02:** ×1.0087–1.0153.
- **G9 over G8 0.99–1.01:** ×0.9944–0.9965.
- **G9 over E 1.00–1.05:** ×1.0036–1.0109.
- **F over E at witness, 1.003–1.015:** ×1.0045 [1.0045, 1.0046] and ×1.0067 [1.0066, 1.0068], computed round by round from `timing.csv` (the summaries give F over A: ×1.0046, ×1.0064).

**Missed:**
- **"G8 free within 1%, more likely than not":** free in none of the six cells (3 straddle, 3 above).
- **G1 over E within ±0.01 of T1450's:** missed in 5 of 6 cells, by −0.010 to −0.035. G1 read ×1.111–1.154, against T1450's ×1.140–1.162; it is met only at 12.9.86's f8k (×1.1541 against ×1.1619).
  - The gap is largest at production (×1.1112 against ×1.1463; ×1.1128 against ×1.1396), the bench whose SM clock fell most (200–250 MHz below T1450's).
  - An argument, not shown: a slower consumer leaves the producer's serial fences more room, so they bind less.
- **G7 over E 1.13–1.18:** missed at production under both toolchains (×1.1194, ×1.1214), with G1's lower price there; met at f4k and f8k.
- **E over B 0.995–1.005:** missed at 12.9.86's production (×0.9940) and f8k (×0.9945): E is about 0.5% faster than B, as A is. T1450 read ×0.9968–0.9998 there. The cause is not shown. R, B's own cubin loaded again, does not test placement in another cubin.
- **G8 and G9 1.000–1.010 over E at witness:** G8 ×1.0098 (met) and ×1.0130 (missed), G9 ×1.0147 and ×1.0199 (missed). G9 costs more than G1 there (×1.0048, ×1.0087), the reverse of the other shapes.
  - The witness is one tile of 6 KV blocks, priced in latency. G8 and G9 make 3 fences at its refills where G1 makes 6, no Q relays, and the drain's 7 in all three.
  - The cause is not shown. One argument: G9's own-lane `elect.sync` block at each K fill, and its collective fallback paths, on a 13 µs launch's critical path.
- **G7 over E 1.003–1.015 at witness:** ×1.0013 and ×1.0028, below.

## The SASS facts

Per toolchain, from each arm's `.audit`; both toolchains alike:

| Arm | MEMBAR.ALL.GPU | CCTL.IVALL | PHASECHK probes | Remote arrives (`SYNCS.ARRIVE*.RED*`) |
|---|---|---|---|---|
| B | 0 | 2 | 165 | 23 |
| G1 | 13 | 28 | 191 | 36 |
| G7 | 13 | 41 | 191 | 36 |
| F | 13 | 41 | 191 | 23 |
| G8 | 9 | 37 | 199 | 36 |
| G9 | 9 | 37 | 199 | 36 |

- G1's fence and G7's lower alike (MEMBAR.ALL.CTA, MEMBAR.ALL.GPU, ERRBAR, CGAERRBAR), plus one CCTL.IVALL per `fence.acq_rel.cluster` (T1449).
- The relaxed arrives add no MEMBAR: G8's and G9's 13 relays share 9 fences.
- Collective fallback blocks after the last EXIT hold 4 UTMALDG in E, A, G1, G7, F and G8, and 6 in G9. The bodies hold B's 10 in every arm.
