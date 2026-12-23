# T1840 (B300): a peer CTA's tensor refill, issued after a paired MMA's multicast commit is waited for, never reached an operand the MMAs read; the refill's own way (about 0.24 µs) could hide a read that trails the commit by less

**Question.** The two CTAs of a pair load each other's operands (E-peer-load in the FP8 and NVFP4 GEMMs, `kernels/index.json`). After the MMAs that read a stage and their multicast `tcgen05.commit`, does the peer's `cp.async.bulk.tensor.2d.shared::cluster.global.tile.mbarrier::complete_tx::bytes.multicast::cluster….cta_group::2` into that stage ever reach what the MMAs read? D-PLACE (`ctaOf`, `Lachesis/Model/Model.lean`) says never, and rested on bulk copies that are not tensor copies (T5015, T1032, T676, T1447).

**Result.** Never: 0 wrong cells in either CTA over 14.6 G refills, two ptxas, with the kernels' fences and `.acquire.cluster` wait and with no fence and a `.relaxed.cta` wait. How far the zeros reach:

- **Alone on the GPU, a plain chain: never broken, and the margin alone could explain it.** A refill let go with 1, 2, 4 or 6 of the 32 multiplies still to run also read 0. The first that fires is 7 (rank 0 alone, 1.8 × 10⁻⁵ of cells), then 8 (both ranks, 11–14 %), 10 (96 %), 12 and more (every trial). A multiply takes 34 ns here, so a refill's first bytes land 0.20–0.24 µs after the signal it waits for.
- **One multiply is enough to show, in two other settings,** where the question rows read 0 too: with 16 `tcgen05.cp` queued before the last multiply (as the NVFP4 kernel queues its scale factors), a refill let go before that multiply spoils every trial; and with a second process of ours sharing the GPU in time slices, a refill let go one multiply early spoils 1.4–1.9 × 10⁻⁵ of cells, in both ranks. So a commit that signalled one multiply early would have been seen.
- **Still open:** a read of the last multiply that trails its own commit by less than the refill's way. No refill we could build is shorter (below).

Status: HW0 cal. for a commit that comes a multiply early; HW0, delay? for the last multiply's own reads · B only · ptxas 13.3.73 and 12.9.86.

## Program

[probe.ptx.in](../../tests/tensor-refill/probe.ptx.in), from `cta2-pair`'s Part 3 (T1447). Two-CTA clusters on all 148 SMs, one CTA per SM. In each CTA a stage: A (bf16, 16 KiB, 128-byte swizzle) and B (8 KiB). Per trial:

1. Each CTA's loader waits for the last trial's return and issues two tensor copies, A and B, into the **other** CTA's stage, as `K:fi-mm-fp4-cutedsl:303–335` does: destination at its own cluster address, multicast mask naming the peer alone, both signals on the even CTA's FULL.
2. Rank 0's MMA thread waits FULL, runs the row's fences, issues 32 paired M = 256, N = 128 `kind::f16` multiplies over the whole of both stages, and commits multicast to EMPTY in both CTAs.
3. Checkers read all 16,384 cells of D per CTA and compare them with 16 · 32 · A · B. Values step through four phases, chosen so that any mixture of two trials' operands gives a wrong cell.

| Row | Loader's wait | MMA thread's fences |
|---|---|---|
| `q_kernel` | EMPTY, `.acquire.cluster` | `fence.release.cta`, `fence.release.sync_restrict::shared::cta.cluster`, before the MMAs and commit |
| `q_weak` | EMPTY, `.relaxed.cta` | none |
| `q_*_128` | the same two | chain of 128 |
| `q_queue16_*` | the same two | 16 paired `tcgen05.cp` before the last multiply |
| `g_geom` | EMPTY, then until D is read | the kernels' |
| `g_stale` | as `g_geom`; from trial 1 on the copies land beside the stage | the kernels' |
| `c_issue`, `c_issue_nofence` | GO, arrived on right after the commit is issued | the kernels'; none |
| `c_lateN` | GO, a second multicast commit placed before the last N multiplies | the kernels' |
| `c_queueK_late1` | GO before the last multiply, K `tcgen05.cp` queued between | the kernels' |

## Counts

Trials are refills issued after an earlier trial's MMAs; cells are per rank, 16,384 a trial. "All": every trial that had a refill behind it. Wrong cells are rank 0 / rank 1. Ptxas 13.3 and 12.9 are never pooled.

Alone on the GPU ([13.3](outputs/run1-13.3.txt), [12.9](outputs/run1-12.9.txt); the queue rows [13.3](outputs/run2-13.3.txt), [12.9](outputs/run2-12.9.txt)):

| Row | Trials, 13.3 | Wrong cells, 13.3 | Trials, 12.9 | Wrong cells, 12.9 |
|---|---:|---:|---:|---:|
| **`q_kernel`** | 1,638,266,982 | **0 / 0** | 1,586,638,218 | **0 / 0** |
| **`q_weak`** | 1,645,912,884 | **0 / 0** | 1,613,815,236 | **0 / 0** |
| **`q_kernel_128`** | 224,607,834 | **0 / 0** | 215,447,892 | **0 / 0** |
| **`q_weak_128`** | 222,715,284 | **0 / 0** | 214,388,064 | **0 / 0** |
| **`q_queue16_kernel`** | 1,170,201,516 | **0 / 0** | 1,142,191,776 | **0 / 0** |
| **`q_queue16_weak`** | 1,177,998,822 | **0 / 0** | 1,155,591,030 | **0 / 0** |
| `g_geom` | 268,666,398 | 0 / 0 | 264,502,788 | 0 / 0 |
| `g_stale` | 54,732,546 | 75 % / 75 % | 53,899,824 | 75 % / 75 % |
| `c_issue` | 49,130,598 | all / all | 47,313,750 | all / all |
| `c_issue_nofence` | 48,676,386 | all / all | 47,010,942 | all / all |
| `c_late16` | 36,261,258 | all / all | 32,778,966 | all / all |
| `c_late12` | 35,352,834 | all / all | 33,687,390 | all / all |
| `c_late10` | 35,277,132 | 96 % / 96 % | 34,595,814 | 96 % / 96 % |
| `c_late8` | 49,736,214 | 13 % / 11 % | 49,736,214 | 14 % / 11 % |
| `c_late7` | 148,224,516 | 1.8 × 10⁻⁵ / 0 | 152,842,338 | 1.8 × 10⁻⁵ / 0 |
| `c_late6` | 163,516,320 | 0 / 0 | 168,664,056 | 0 / 0 |
| `c_late4` | 514,395,090 | 0 / 0 | 535,213,140 | 0 / 0 |
| `c_late2` | 519,542,826 | 0 / 0 | 539,906,664 | 0 / 0 |
| `c_late1` | 525,826,092 | 0 / 0 | 533,623,398 | 0 / 0 |
| `c_queue16_late1` | 57,003,606 | all / all | 51,931,572 | all / all |
| `c_queue12_late1` | 50,871,744 | all / all | 49,054,896 | all / all |
| `c_queue8_late1` | 51,477,360 | 30 % / 26 % | 48,752,088 | 30 % / 25 % |
| `c_queue6_late1` | 167,452,824 | 0 / 0 | 169,723,884 | 0 / 0 |
| `c_queue4_late1` | 166,014,486 | 0 / 0 | 173,054,772 | 0 / 0 |

`g_stale`'s 75 % is every cell that can differ: every fourth trial expects trial 0's values. It shows that the MMAs read what the tensor copies brought, and `g_geom` that each copy lands in the peer and completes on the even CTA.

With a second process of ours running `q_weak` on the same GPU ([13.3](outputs/two-processes-13.3.txt), [12.9](outputs/two-processes-12.9.txt)):

| Row | Trials, 13.3 | Wrong cells, 13.3 | Trials, 12.9 | Wrong cells, 12.9 |
|---|---:|---:|---:|---:|
| **`q_kernel`** | 645,662,358 | **0 / 0** | 661,711,182 | **0 / 0** |
| **`q_weak`** | 651,567,114 | **0 / 0** | 671,855,250 | **0 / 0** |
| `c_late4` | 232,026,630 | 3.4 × 10⁻⁵ / 3.4 × 10⁻⁵ | 212,722,620 | 3.4 × 10⁻⁵ / 3.3 × 10⁻⁵ |
| `c_late2` | 436,346,328 | 2.5 × 10⁻⁵ / 2.5 × 10⁻⁵ | 432,636,930 | 2.6 × 10⁻⁵ / 2.5 × 10⁻⁵ |
| `c_late1` | 433,772,460 | 1.9 × 10⁻⁵ / 1.9 × 10⁻⁵ | 432,409,824 | 1.5 × 10⁻⁵ / 1.4 × 10⁻⁵ |

In every firing calibration but `g_stale` the logged wrong values lie toward the next trial's operands, so the refill was what the MMAs read.

**What did not shorten the refill's way** (1 s each, 13.3 alone): a `test_wait` spin in place of `try_wait`; two or eight warps flooding the stage with loads; N = 256 multiplies (fires with 6 left, not 4); a refill from the peer's own shared memory by plain `cp.async.bulk` (fires with 6 left, not 5). `kind::i8` does not assemble for `sm_103a`.

**SASS** ([sass-excerpts.txt](sass-excerpts.txt), each row checked before the run by [audit.py](../../tests/tensor-refill/audit.py)). In every row of both builds the two `UTMALDG.2D.MULTICAST.2CTA` come after the wait loop's exit branch, on its true side only; `.acquire.cluster` adds a `CCTL.IVALL` on that path and `.relaxed.cta` nothing; the kernels' two fences are a `MEMBAR.ALL.CTA` each, and none is there without them; all 32 multiplies are issued. The check FAILs listings with that branch inverted or removed.

## Without D-PLACE: the fences PTX's text asks for

By reading, with `ctaOf` taken as the issuer's CTA for an MMA's read and for a copy's write. L is the pair's leader (it issues every MMA), F the follower.

- **F's operand** needs nothing: L issues both the MMAs and the refill, so both are "by the same thread block" and one proxy (S:7350–7351), and the commit L's loader waits for orders them.
- **L's operand** is read by L's MMAs and refilled by F: one proxy, two CTAs. PTX's clauses then order the two only through the generic proxy (S:7348, S:27078–27096), and that takes a crossing at each end:
  1. **in L, after the commit is seen: `fence.proxy.async.shared::cta`**, which orders the MMAs' asynchronous reads before generic operations (S:27085–27090; the bytes are L's own, S:27100–27102);
  2. a release in L that F acquires, at cluster scope;
  3. **in F, before the copies: `fence.proxy.async.shared::cluster`** (`.shared::cta` would name F's memory, not L's). Or, for 2 and 3 together, the uni-directional pair: `fence.proxy.async::generic.release.sync_restrict::shared::cta.cluster` in L and `fence.proxy.async::generic.acquire.sync_restrict::shared::cluster.cluster` in F (S:27048–27055, S:27104–27106).

**One fence in F is not enough** by the model's rule or NVIDIA's (Lustig, Cooksey and Giroux, §5.4). `ProxyPreserved`'s first case fails (`ctaOf` differs). Its second needs `Surfaces x f`, that is `ProxyFence f f x` with `f` in `x`'s CTA, L; and `ProxyFence q g y` with `g` in `y`'s, F. PTX itself says only that such a fence takes "effect within a single thread" and composes (S:27089–27096); read as naming no place, it would let one fence in F serve both ends.

**Where in the kernels.** L's MMA thread never waits for its commit, and the commit goes to F directly. So L's loader, which already waits for the same commit, runs 1 and passes the return on to F's EMPTY; the commit then names L alone. If a read of a fill is judged the same way, L's MMAs need `fence.proxy.async.shared::cta` after the FULL wait too, for what F's loader copied in; S:20688–20691 may already grant that order.

**Price.** Outputs byte-identical in every variant. None of these is a reviewed edit.

| Variant | Harness, 13.3 / 12.9 | NVFP4 GEMM, three shapes | FP8 GEMM, three shapes |
|---|---:|---:|---:|
| one fence in F | +1.8 / +1.6 % | +53 to +63 % | +106 to +193 % |
| L's fence, `.release.cluster` arrive, F's fence | +1.3 / +1.0 % | +99 to +157 % | +273 to +382 % |
| L's fence, restricted release, F's fence | +0.3 / +0.2 % | not run | +106 to +202 % |
| **L's fence and the uni-directional pair** | −0.3 / −0.2 % | **−0.0 to +0.6 %** | **+13 to +24 %** |
| the base again | 0.0 / 0.0 % | −0.3 to +0.2 % | −0.0 to −16 % |

- `fence.proxy.async.shared::cluster` compiles to `MEMBAR.ALL.GPU` and `FENCE.VIEW.ASYNC.S`. The likely cause of its price is that it waits for the loader's copies still in flight, as other GPU-wide releases do; the harness has none in flight, the kernels several. The acquire half of the pair compiles to nothing, the release half to `MEMBAR.ALL.CTA` and `FENCE.VIEW.ASYNC.S`.
- Paired medians: the harness 200 rounds ([13.3](outputs/fences-13.3.txt), [12.9](outputs/fences-12.9.txt)); the NVFP4 GEMM 100 rounds, one launch and 16 back to back, at 8192 × 10240 × 8192, 2048 × 57344 × 8192 and 3000 × 8192 × 28672 ([output](outputs/fences-fi-fp4.txt); `relay2` is the full release, `relay3` the pair); the FP8 GEMM 121 and 101 rounds of 100 launches at M 4096 with N, K 8192, 8192; 57344, 8192; 8192, 28672 ([output](outputs/fences-vllm-fp8.txt); `relay1` the restricted release).
- The FP8 base ran at two speeds: 185 µs on the first shape in the first run (rows 1–3) and 227 µs in the second (the pair's), and within a run it drifted by up to 7 % on the second shape and 16 % on the third. Rows 1–3 are therefore exact only to tens of per cent, the pair's to about ten points on the third shape.
- The base is each kernel's in-scope text, compiled for `sm_103a`. Patches on it: [NVFP4](../../tests/tensor-refill/fences-fi-fp4-relay-pair.patch) ([one fence](../../tests/tensor-refill/fences-fi-fp4-one-fence.patch), [full release](../../tests/tensor-refill/fences-fi-fp4-relay-release.patch)), [FP8](../../tests/tensor-refill/fences-vllm-fp8.patch) (`-DDPLACE_ONE`; `-DDPLACE_RELAY=2`, `1` and `3` for rows 2 to 4).

## Run

2026-12-22, 19:26–20:23 EST, one shared B300 node, B300 SXM6 AC, driver 620.70.10, through the agent board as backfill on one GPU that no other process used during the counted runs (sampled every 5 s in the first two); about 50 minutes of GPU time in all, pilots included. [go.sh](../../tests/tensor-refill/go.sh) assembles, checks and writes the run script; [load.sh](../../tests/tensor-refill/load.sh) is the two-process run. The third run holds the uni-directional pair's rows ([13.3](outputs/run3-13.3.txt), [12.9](outputs/run3-12.9.txt)). Hashes: [sha256.txt](sha256.txt).

**Caveats.** One machine. `kind::f16` multiplies, not the kernels' `f8f6f4` and `mxf4nvf4`; one pair per cluster; a ring of one stage. The calibrations race on purpose; their values are used only to say which trial's operands were read.
