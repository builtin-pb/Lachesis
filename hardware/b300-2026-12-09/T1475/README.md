# T1475 (B300): a peer CTA's bulk copy into a CTA's shared memory, completing on that CTA's barrier, read with generic loads after the receiver's `.acquire.cta` or default wait loop: HW0 cal.; the loads after the loop's exit: CO

**Question.** PTX: the complete-tx "operation on the mbarrier has .release semantics at the .cluster scope" ([S:21326–21328](../../../reference/ptx-isa-9.4.txt#L21326)); morally strong operations each name a scope including "the thread executing the other operation" ([S:7101–7103](../../../reference/ptx-isa-9.4.txt#L7101)), which the completion, "triggered by the system on the mbarrier object" ([S:45132–45134](../../../reference/ptx-isa-9.4.txt#L45132)), does not have; once a phase completes, "all threads participating in that mbarrier object can access the result of the asynchronous operations" ([S:20688–20691](../../../reference/ptx-isa-9.4.txt#L20688)). A wait reads only its own CTA's barrier ([S:29863–29875](../../../reference/ptx-isa-9.4.txt#L29863)), and its default semantics and scope are `.acquire` and `.cta`. Does a `.cta`-scoped wait on a CTA's own barrier order its later generic loads behind a bulk copy a peer CTA issued into this CTA's shared memory, completing on that barrier, the last-landing bytes included? T070 and T105 read once forward; this test adds the default spelling, a tail-first read and a calibration that reads after the issue with no wait. The kernels' cross-CTA completions (a multicast `clusterlaunchcontrol.try_cancel` response, K:c70-blackwell-gemm:1204, waited at :1223; m1-cluster-multicast's paired tensor copies, K:m1-cluster-multicast:254–257, waited at :285) are all waited by default `.cta` loops.

**Program** (`hardware/tests/peer-copy-cta-wait/test.cu`, `run.sh`; T070's harness). 74 two-CTA clusters, one warp per CTA, one CTA per SM (dynamic shared memory padding). Rank 0 (producer) fills a 4 KiB tile and hands it to rank 1 (consumer) on rank 1's `full` barrier (count 1; rank 1's lane 0 arms it with `mbarrier.arrive.expect_tx` for 4,096 bytes each iteration); rank 1 waits on parity `it & 1`, checks every word against `it + 1` with `ld.volatile.shared`, then hands the buffer back on rank 0's `free` barrier (`mbarrier.arrive.release.cluster`, waited `.acquire.cluster`). Rows:
- `q`: `cp.async.bulk.shared::cluster.shared::cta.mbarrier::complete_tx::bytes` from rank 0's own filled tile (behind `fence.proxy.async.shared::cta`), rank 1's `mbarrier.try_wait.parity.acquire.cta.shared::cta.b64` loop, then the loads.
- `qdef`: `q` with the default `mbarrier.try_wait.parity.shared::cta.b64` (no `.sem` or `.scope`), the kernels' spelling.
- `qg`: `q` with the source in global memory (`cp.async.bulk.shared::cluster.global…`, T105's form; a fresh 4 KiB per iteration, 400 MB in all).
- `qt`: `q` with each lane loading from the tile's end down, the last-landing bytes read first.
- `iss` (calibration): `qg`'s copy, after which rank 0's lane 0 arrives on rank 1's `iss` barrier with `mbarrier.arrive.relaxed.cluster`; rank 1 waits on `iss` (`.acquire.cta`) and loads the tile tail first with no wait on `full`, then waits on `full` before the handback. A stale word is a copy issued and not yet landed when read.
- `early` (detector): `q` with rank 1's loads before its wait.
- `cal`, `rel` (T021's shape, informative): rank 0's lane 0 stores word 0 of rank 1's tile with a weak `st.shared::cluster`, then arrives on `full` relaxed (`cal`) or `.release.cluster` (`rel`); rank 1 waits `.acquire.cta` and loads word 0. 400,000 iterations.

Each copy row ran 100,000 iterations (7,400,000 tiles of 1,024 words). Toolchains: ptxas 13.3 (cuda_13.3.r13.3/compiler.38244171_0) and 12.9 (cuda_12.9.r12.9/compiler.36037853_0) for `sm_103a`, and the driver JIT from `compute_103a` PTX (driver 620.70.10). GPU 3 through `bus` (entry `user-20261209-230842-tricaus3-t1475-full-run-3-buil`), shared with a single-thread probe job.

**Result.** Tiles with a stale word (`outputs/run-*.txt`):

| row | ptxas 13.3 | ptxas 12.9 | driver JIT |
|---|---|---|---|
| `q` | 0 of 7,400,000 | 0 of 7,400,000 | 0 of 7,400,000 |
| `qdef` | 0 of 7,400,000 | 0 of 7,400,000 | 0 of 7,400,000 |
| `qg` | 0 of 7,400,000 | 0 of 7,400,000 | 0 of 7,400,000 |
| `qt` | 0 of 7,400,000 | 0 of 7,400,000 | 0 of 7,400,000 |
| `iss` | 7,399,434 of 7,400,000 | 7,399,649 of 7,400,000 | 7,399,464 of 7,400,000 |
| `early` | 7,399,951 of 7,400,000 | 7,399,943 of 7,400,000 | 7,399,932 of 7,400,000 |
| `cal` | 0 of 29,600,000 | 0 of 29,600,000 | 0 of 29,600,000 |
| `rel` | 0 of 29,600,000 | 0 of 29,600,000 | 0 of 29,600,000 |

**SASS** (`sass-excerpts.txt`, both offline builds). Each consumer wait is a `SYNCS.PHASECHK.TRANS64.TRYWAIT` loop (13.3: 0x2110, 0x21a0, 0x2230) whose exit branches to the loads (0x2250 on); an `.acquire.cta` wait on shared memory compiles to no `CCTL.IVALL` (only the producer's `.acquire.cluster` wait on `free` has one, 0x1550). The copy is `UBLKCP.S.S` (`q`, `qdef`, `qt`) or `UBLKCP.S.G` (`qg`, `iss`); `iss`'s relaxed arrive follows `UBLKCP.S.G` directly (`SYNCS.ARRIVE.TRANS64.RED.A1T0`, 0x1360). The JIT's SASS was not dumped.

**Caveats.**
- Earlier runs (`hw/T1475` in the job directory, not kept): run 1 read `q`, `qdef`, `qg` 0 of 7,400,000 on each build, and `cal` fired 29 of 29,600,000 on 12.9 only, so T021's shape is flaky here and is not this record's calibration. An `iss` row arriving `.release.cluster` read 0 of 7,400,000 with a shared source (UBLKCP.S.S) and with a global one: that arrive compiles to `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU` before `SYNCS.ARRIVE`, and the zero says the membar held the issuer's copy landed as compiled, which PTX does not grant (the copy is not the issuer's prior access, S:7240–7244); not relied on.
- The calibration catches bytes not yet landed, not a lag in the generic proxy's view after landing (T5007's caveat): the zeros bound only what it sees. The window is wide: a read right after the issue was stale in nearly every tile.
- B300 only. The H200 is not reachable from this node (jobs never connect to remote machines); T5007's relaxed `.cta` wait then bulk store ran on both (`hardware/index/async.md`).

**Meaning.** A `.cta`-scoped wait, explicit or default, on a CTA's own barrier ordered every generic load after its loop's exit behind a peer CTA's bulk copy completing on that barrier, the last-landing bytes included, from shared or global source, on three toolchains, while the same reads after the issue alone saw the copy unlanded in nearly every tile. This supports reading the completion as performed at its barrier, so the barrier's CTA's `.cta` waiter synchronizes with it (`Exec.ctaOf`); it says nothing of the issuer's earlier work, which the copy's completion does not carry (T1463's empty routed commit, HW+).

**Files.** `outputs/run-{13.3,12.9,jit}.txt` (one line per row), `outputs/build.txt` (nvcc lines), `outputs/gpu.txt`, `sass-excerpts.txt`, `sha256.txt` (sources, binaries, outputs).
