# T1469 (B300): a peer's bulk store never missed a remote `st.shared::cluster` handed over by a `.release.cluster` arrive, whether the proxy fence was in the writer's CTA, the reader's, both or neither: HW0 cal., the fence readings not separated

**Question.** PTX orders a generic write X before an asynchronous-proxy read Y of the same bytes when "there is an alias proxy fence along the base causality path from X to Y" ([S:7343–7354](../../../reference/ptx-isa-9.4.txt#L7343); for the async proxy, `fence.proxy.async`, S:20837–20839). A bidirectional proxy fence takes "effect within a single thread", and "their cross-proxy synchronizing effect composes with other forms of synchronization" (S:27092–27096). Read literally, a fence anywhere on that path counts, the writer's own included. a proposed rule (`CoversCross`, `asyncSide`) counts a proxy fence only in the CTA whose async proxy the crossing meets. In the program below that is the bulk read's CTA, so a fence in the writer's CTA alone leaves the writer's store racing the peer's bulk read. D-PF's basis notes that no record places the fence in the generic side's CTA for shared memory. SYN3 keeps D-PF until a calibrated hardware test with the fence only in the generic side's CTA (shared memory, a peer's bulk read after a `.release.cluster` arrive), and drops it if that test never fires (`question.md`). This is that test. The earlier test of a peer CTA's fence, T1444, never opened a stale window ([proxies-writes.md](../../index/proxies-writes.md)). Does the B300 ever show the peer's bulk store missing a remote generic store fenced only in the writer's CTA? Does it miss one fenced only in the reader's CTA, or not fenced at all?

A bulk copy's shared source is the issuer's own CTA (`cp.async.bulk.global.shared::cta`), so the writer stores into the reader's tile through the cluster window (the witness's shape). The global-memory form, a writer's `st.global` before a peer's bulk copy of global memory, is R31's (CO: 0 behind every `.release.cluster` writer, [proxies-global.md](../../index/proxies-global.md)).

**Program** (`hardware/tests/xcta-proxy-fence/test.cu`, `run.sh`, `audit.py`). Each pair is two CTAs on two SMs, one CTA per SM (120 KiB of dynamic shared memory each). With CS 2 a pair is a 2-CTA cluster, and every pair landed on one TPC's two SMs (TPC taken as `%smid / 2`). With CS 4 it is ranks r and r + 2 of a 4-CTA cluster, and no pair shared a TPC. Each pair runs 1,024 trials. Each trial writes a fresh value v (the launch's epoch plus the trial plus 1) over a 256-byte tile in rank 1's shared memory. Rank 1's thread 0 (C) then:
- waits with `mbarrier.try_wait.parity.acquire.cluster` on its FULL barrier;
- bulk-stores the tile to a fresh 256-byte global slot (`cp.async.bulk.global.shared::cta.bulk_group`, `commit_group`, `wait_group.read 0`);
- arrives `.release.cluster` on an EMPTY barrier, which the next trial's writer waits on.

The host counts each slot's words as the trial's v, an older value (stale), a newer one or any other word. Trial 0 is counted apart, since its old bytes are the launch's initialization. Rows, by family:
- **Direct (the question).** Rank 0's thread 0 (W) stores v into rank 1's tile by 16 `st.shared::cluster.v4.u32`, then runs `mbarrier.arrive.release.cluster.shared::cluster` on rank 1's FULL. The arms:
  - `none`: no fence.
  - `wfence`: W runs `fence.proxy.async.shared::cluster` before its arrive, so the fence is in the writer's CTA only.
  - `rfence`: C runs `fence.proxy.async.shared::cta` after its wait, so the fence is in the reader's CTA only.
  - `both`: both fences.
  - Calibrations: `cal_d0` and `cal_d2000` move W's arrive above its stores, which then follow a spin of 0 or 2,000 cycles; `cal_rlx` makes the arrive `.relaxed.cluster` with no fence.
  - Controls: `wacq` (`fence.acq_rel.cluster` in wfence's place), `wspin2000` and `rspin2000` (a 2,000-cycle spin in W's or C's fence's place).
- **Local (is a window open in the reader's SM?).** Rank 1's warp 5, lane 0 (X) stores v into its own CTA's tile by `st.shared.v4.u32`, then arrives on FULL in its own CTA. Its whole warp first queues 96 `st.shared.u32` per lane, each with all 32 lanes in one bank, so X's stores wait behind them. The arms:
  - `l_none`: a `.release.cluster` arrive;
  - `l_xfence`: X's `fence.proxy.async.shared::cta` before it;
  - `l_rcta`: a `.release.cta` arrive, T596's in-SM window;
  - `l_cal`: the arrive above the stores.
- **Chain (a fence on the path, outside the copy's CTA).** X stores as in local, then arrives `.release.cluster` on rank 0's MID. Rank 0's thread 0 (B) waits `.acquire.cluster` on MID, then arrives `.release.cluster` on rank 1's FULL. The arms:
  - `c_none`: no fence;
  - `c_xfence`: X's fence;
  - `c_bfence`: B's `fence.proxy.async.shared::cluster`, in neither the stores' CTA nor the copy's;
  - `c_cfence`: C's fence;
  - `c_bacq`: B's `fence.acq_rel.cluster`;
  - `c_bspin1000`: a 1,000-cycle spin by B;
  - `c_cal`: X's arrive above its stores.
- **Cumulativity.** After lane 0's stores, X's warp meets warp 6 (R) at `barrier.sync 1, 64`, and R's lane 0 arrives `.release.cluster` in X's place. In `l_cum`, R arrives on FULL; `l_spin1000` and `l_spin3000` add a spin by C after its wait. In `c_cum`, R arrives on MID and B relays as in chain. Its variants: `c_cum_bfence`, `c_cum_rfence` (R's fence before its arrive), `c_cum_cfence`, `c_cum_bacq`, `c_cum_bspin1000` and `c_cum_bspin3000`.
- **Floods**, applied to each row:
  - `f0`: none;
  - `f1`: rank 0's warps 1–4 stream `st.shared::cluster` into rank 1's flood area (T395's);
  - `f2`: rank 1's warps 1–4 stream `st.shared` into their own flood area.

In local, chain and cumulativity rows, the arriving thread (X or R) stamps `%clock64` after its arrive, and C stamps it just before its copy, on the same SM. Stale trials are binned by that latency. The top bin holds both negative latencies, where the copy issued before the stamp, and latencies of 5,000 cycles or more. X's stamp also waits for its stores to issue: in the SASS, its `CS2R` overwrites a source register of the last `STS.128`s.

Every row ran under three compilers, all for `sm_103a`: ptxas 13.3 (V13.3.73), ptxas 12.9 (V12.9.86), and the driver JIT of 13.3's PTX (release 13.4, V13.4.89, in the JIT cubin's notes; driver 615.71.10). Each ran with CS 2 and CS 4 under floods 0–2. A cell is one row × compiler × CS × flood. It holds 2,422,464 counted trials with CS 2 (74 pairs × 32 launches × 1,023) and 2,356,992 with CS 4 (72 pairs). That gives 14,338,368 trials per row and compiler. `l_cum` is listed twice in the row list, so it ran twice per cell.

**Result.** Stale trials per row, summed over its six cells (CS 2 and 4 × floods 0–2), with the number of cells in which any trial was stale (`outputs/run-<compiler>-cs<n>.txt`):

| row | 13.3 | 12.9 | jit |
|---|---|---|---|
| `cal_d2000` | 14,337,589 of 14,338,368 (6/6 cells) | 14,337,579 of 14,338,368 (6/6 cells) | 14,337,445 of 14,338,368 (6/6 cells) |
| `none` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `wfence` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `rfence` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `both` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `cal_d0` | 11,126,465 of 14,338,368 (6/6 cells) | 11,351,619 of 14,338,368 (6/6 cells) | 11,760,206 of 14,338,368 (6/6 cells) |
| `cal_rlx` | 4,758,616 of 14,338,368 (2/6 cells) | 4,755,818 of 14,338,368 (2/6 cells) | 4,758,662 of 14,338,368 (3/6 cells) |
| `wacq` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `wspin2000` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `rspin2000` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `l_cal` | 6,839,392 of 14,338,368 (6/6 cells) | 6,421,229 of 14,338,368 (6/6 cells) | 6,636,712 of 14,338,368 (6/6 cells) |
| `l_rcta` | 43,981 of 14,338,368 (6/6 cells) | 36,015 of 14,338,368 (6/6 cells) | 7,102,116 of 14,338,368 (6/6 cells) |
| `l_none` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `l_xfence` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `l_cum` | 0 of 28,676,736 | 0 of 28,676,736 | 0 of 28,676,736 |
| `l_spin1000` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `l_spin3000` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `c_cal` | 22 of 14,338,368 (6/6 cells) | 13 of 14,338,368 (5/6 cells) | 23 of 14,338,368 (6/6 cells) |
| `c_none` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `c_xfence` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `c_bfence` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `c_cfence` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `c_bacq` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `c_bspin1000` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `c_cum` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `c_cum_bfence` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `c_cum_rfence` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `c_cum_cfence` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `c_cum_bacq` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `c_cum_bspin1000` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |
| `c_cum_bspin3000` | 0 of 14,338,368 | 0 of 14,338,368 | 0 of 14,338,368 |

Every process exited 0 within its cap. No wait reached the timeout count, every pair ran, no pair shared an SM, and no word was newer than its trial or any other value.
- **Direct rows.** `none`, `wfence`, `rfence` and `both` gave 0 in every cell of every build. In the same processes `cal_d2000` was stale in nearly every trial and `cal_d0` in 39–100% of each cell's trials. `cal_rlx` fired in every `f1` cell, under the remote-store flood (99.0–100% of its trials). It fired in one `f2` cell (JIT, CS 2: 1,305 trials) and never at `f0`. `wacq`, `wspin2000` and `rspin2000` gave 0. W spent about 570 cycles per trial in `none` (13.3, CS 2, `f0`) and about 720 in `wfence`.
- **Local rows.** `l_rcta` fired in every cell (at `f0` and `f1`, 0.32–0.53% of trials under ptxas and 72.7–74.4% under the JIT; at `f2`, 0.001% and 1.35%), almost always in the latency's top bin. That bin holds negative latencies, where a copy issued before X's stamp after its `.release.cta` arrive, as well as latencies of 5,000 cycles or more. Under the JIT the median itself is negative: 4,294,967,101 as printed, that is, −195 cycles (`f0`). The rest, at most 1,752 per cell (JIT, `f2`), came within 500 cycles after that stamp. The JIT's window, about 170 times wider than ptxas's, is not explained: X's stores, arrive and stamp and C's wait and copy appear in the same order in both builds. `l_none`, `l_xfence` and `l_cum` gave 0, with stamp-to-copy latencies of p1 71–86 and p50 166–235 cycles (13.3, CS 2; in `l_cum` the stamp is R's). `l_spin1000` and `l_spin3000` gave 0 too, C's spin putting their p1 at 1,154–1,163 and 3,144–3,165 cycles. So the in-SM window that a `.release.cta` arrive leaves open (T596's) was closed by a `.release.cluster` arrive alone, its own or another warp's after a named barrier.
- **Chain and cumulativity rows.** `c_cal` fired in only 58 of 43.0M trials, in 17 of 18 cells and at most 8 per cell: the relay through rank 0 takes longer than X's own stores take to land, so the chain's detector barely fires. From X's arrive to C's copy, `c_none` at `f0` took p1 441–448 and p50 612–634 cycles with CS 2, and p1 602–605 with CS 4. Every other chain and cumulativity row gave 0.

**SASS** (`sass-excerpts.txt`: every row at `f0`, each build; floods 1 and 2 pass the same audit). `audit.py` checked every function of every build (93 per build, 0 FAIL).
- **W**: 16 `ST.E.128` (the remote stores, generic through the cluster window), then the `.release.cluster` arrive's lowering, `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR; SYNCS.ARRIVE.TRANS64.RED.A1T0`.
  - `wfence` and `both`: the fence's `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; FENCE.VIEW.ASYNC.S` before the arrive's own lowering.
  - `cal_rlx`: the arrive alone, with no membar or `ERRBAR`.
  - `cal_d*`: the arrive and its membars come before the stores.
- **C**: the `SYNCS.PHASECHK.TRANS64.TRYWAIT` loop, then `UBLKCP.G.S` and `DEPBAR.LE SB0, 0x0`. In `rfence`, `both` and `c_cfence`, `MEMBAR.ALL.CTA; FENCE.VIEW.ASYNC.S` comes before the copy.
- **X**: 96 `STS` of the backlog, then 16 `STS.128`, then the same release lowering before its arrive (in `l_rcta`, the arrive alone).
- **R**: in the cumulativity rows, after `BAR.SYNC.DEFER_BLOCKING 0x1, 0x40` with no fence or membar between X's stores and its barrier.
- **A compile-only check, not run.** `barrier.cluster.arrive.release` also lowers with `MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR` before `UCGABAR_ARV`, under ptxas 13.3 and 12.9.
- **What `audit.py` does not check**: `MEMBAR.ALL.CTA`, `ERRBAR`, `CGAERRBAR` and the spins. The spins show in the cycle means instead: W took 2,506 cycles per trial in `wspin2000`, and C took 2,165 in `rspin2000` (13.3, CS 2, `f0`).

**Caveats.**
- **The release's lowering drains the stores.** The `.release.cluster` arrive lowers to `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR` before its `SYNCS.ARRIVE`. In the copy's own SM, the arrive without that lowering (`l_rcta`) left stale copies, while the one with it (`l_none`) never did. Across SMs, with the arrive after the stores, only the relaxed arrive (no lowering) left stale copies, and only under the remote flood. The rows compared differ by all four instructions, so this does not separate which of them holds the stores. Together they, not a proxy fence, kept the stores ahead of the arrive. So the unfenced row gave 0, the question's window never opened, and a writer-only 0 says nothing about the writer's fence.
- **No other release tried avoids it.** A program PTX orders across CTAs needs a release of at least cluster scope. The two kinds tried both lower with this membar: the mbarrier arrive and `barrier.cluster` (compile-only), as does `fence.acq_rel.cluster` (R31). One cluster-scope release that lowers without `MEMBAR.ALL.GPU` is known: `fence.release.sync_restrict::shared::cta.cluster`, lowering to `MEMBAR.ALL.CTA; FENCE.VIEW.ASYNC.S` ([proxies-remote.md](../../index/proxies-remote.md)). It orders only the writer's own `.shared::cta` operations (S:27050–27052), so it cannot order this program's remote stores. A test through it would need another shape (for example, the peer's bulk reduction into the writer's CTA), and its lowering already carries the view fence a proxy fence would add. It was not tried here.
- **Calibration, and why the question rows are not CO.** The SASS of the unfenced rows has no `FENCE.VIEW.ASYNC` on the path, so it leaves the copy's async view of the tile free to be stale. That none was seen is the hardware's doing (HW0). The moved-arrive calibrations (`cal_d0`, `cal_d2000`) show that the detector catches late stores in every cell. But the only calibration that removes just the release (`cal_rlx`) fired only in the remote-flood cells and in one JIT local-flood cell. So the direct rows are calibrated in that sense only under the remote flood.
- **Where windows opened.** With a releasing arrive after the stores, a stale window opened only in the copy's own SM, behind a `.release.cta` arrive (`l_rcta`: 0.3–0.5% of trials at `f0` and `f1` under ptxas, 73–74% under the JIT). Across SMs, a window opened only when the order was removed, by moving the arrive above the stores or making it relaxed. The direct rows' handoff latency was not measured; the chain's relay took at least about 440 cycles (p1).
- **The chain rows are drained the same way.** X's own `.release.cluster` arrive on MID carries the same lowering before B runs. So `c_bfence` and `c_cum_bfence` cannot separate B's fence, for the same reason as the direct rows. And `c_cal` fired in about 1 in a million trials, so the chain's zeros are weak as well.
- **Scope of the setup.** B300 only, one GPU. It ran on GPU 1 through the agent board as a backfill (`bus run`, 2026-12-07 04:07–04:22 EST). The board listed an ml-testbed training run on GPU 1 during this run (`outputs/gpu.txt`: GPU 1 at 99–100% before and during it), and with no MPS daemon on the node the two time-sliced the GPU.

**Meaning.** Neither reading is refuted, and the record does not separate them. The outcome that would refute the literal reading, a stale bulk read after the writer CTA's fence and release, was not seen: 0 of 43.0M trials across three compilers, with calibrations firing in the same processes (HW0 cal.). But the unfenced handoff also gave 0, so the fence is not what kept those trials fresh. D-PF calls the writer-only program racy, and a racy program need not show its stale outcome, so the zero does not refute D-PF either.

What the record does show is that D-PF's concern has no hardware basis here. The copy's TMA read remote stores fresh with no `FENCE.VIEW.ASYNC` in its SM at all, and no PTX-ordered cross-CTA handoff tried leaves a window in which a writer-side fence could fail. condition for dropping D-PF is met: this calibrated test, with the fence only in the generic side's CTA, never fired. It is met only because no arm fired, though. The firmer ground is the project's rules': D-PF is stricter but not simpler than the text (one conjunct and one definition more), it rests on an analogy with S:7350's "by the same thread block", and no record supports it. Where the text is thin, the simpler plausible meaning wins, so the literal reading stands: any proxy fence on the base causality path counts.

The record also shows, beyond PTX, that a `.release.cluster` mbarrier arrive alone made a remote or local generic shared store visible to the target CTA's later bulk store. That held in every row whose arrive followed the stores: HW0 cal. for the local family and, under the remote flood, the direct one; weakly calibrated for the chain. PTX does not grant this order. Granting it would be a separate departure (looser) needing its own design and tests across its class, and this record proposes none.

**Files.**
- `outputs/run-<compiler>-cs<n>.txt`: every row's result line, with stale and fresh words, stale trials, timeouts, placement, cycle means, stale words by position and latency bins.
- `outputs/status.txt`: each build's audit line and each process's exit and seconds.
- `outputs/gpu.txt`: `nvidia-smi` at the start and after each process, and the visible GPU.
- `sass-excerpts.txt`.
- `sha256.txt`.

The raw outputs are in `<hw-outputs>/t1469/` on our B300 node (`SHA256SUMS`): every build's binary, SASS and full audit (xz), the JIT build's PTX and cubin, the run's copy of `test.cu`, per-second utilization, the board's log, the scripts that tabulated this record and wrote its litmus files (`tools/`), and the compile-only lowering check (`lowering/`). Rerun: `OUT=<new dir> LAUNCHES=32 hardware/tests/xcta-proxy-fence/run.sh` (`TOOLCHAINS`, `CSS` and `ROW_CAP` select builds, cluster sizes and the per-process cap).
