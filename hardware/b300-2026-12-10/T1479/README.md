# T1479 (B300): a `tcgen05.commit.cta_group::1` routed to a peer CTA's barrier, observed by an `.acquire.cta` wait there, then relayed back: no stale Tensor Memory read, HW0 cal., delay? (T1463's caveat)

**Question.** T1463's `q_peer` routes a commit to a peer CTA's barrier (`mapa`, `.shared::cluster`, no multicast). The peer waits on it at `.acquire.cluster`, then relays back to the issuer's CTA with `mbarrier.arrive.release.cluster`, where the reader waits `.acquire.cluster` and reads the MMA's Tensor Memory. The model now places a commit's signal on its barrier (`Exec.ctaOf`), so the peer's wait synchronizes with the signal at any scope. The kernels' waits are default `.acquire.cta` ones. Does the order hold when the peer waits at `.acquire.cta`? PTX: the commit's signal "is triggered by the system on the mbarrier object" ([S:45132–45134](../../../reference/ptx-isa-9.4.txt#L45132)); the scope rule names "the thread executing the other operation" ([S:7103–7104](../../../reference/ptx-isa-9.4.txt#L7103)).

**Program.** `hardware/tests/peer-commit-cta-wait/` is T1463's `commit-release` test copied. The only change is the peer V's wait on P, which is `.acquire.cta` when built with `-DVCTA`; `run.sh` passes `EXTRA` into `NVFLAGS`. Everything else is T1463's: two-CTA clusters, A issuing 8 pad MMAs and the target MMA, and C reading lanes 64–95 of the target's columns, 512 cells per trial. Rows:
- `q_peer`: A commits onto rank 1's P. V waits `.acquire.cta`, then arrives `.release.cluster` on rank 0's R, where C waits `.acquire.cluster`.
- `k_peer` (calibration): the commit is replaced by a relaxed remote arrive on P right after the target's issue.

Run on December 10, 2026, 00:26 EST, on GPU 0 of our B300 node (driver 620.70.10), bus entry `user-20261210-002551-tricaus3-peer-commit-cta-wait-`. Settings: `EXTRA=-DVCTA CUDAS="13.3 12.9" PADS=8 FLOODS="0 2" TIMEOUT=600 run.sh q_peer k_peer`, ITERS 20000, LAUNCHES 4, 74 clusters.

**Result.** Stale trials of 5,920,000 per row and build (`outputs/<build>/run.out`):

| build | `q_peer` | `k_peer` (calibration) | `q_peer` gap mean (cycles) |
|---|---|---|---|
| ptxas 13.3, no flood | 0 | 5,919,583 | 1,079 |
| ptxas 13.3, MMA flood | 0 | 5,919,443 | 1,552 |
| ptxas 12.9, no flood | 0 | 5,912,939 | 1,701 |
| ptxas 12.9, MMA flood | 0 | 5,919,741 | 1,719 |

**SASS** (`sass-excerpts.txt`; `outputs/<build>/audit.txt`, T1463's audit, PASS for both rows in all four builds). V's wait on P is a `SYNCS.PHASECHK.TRANS64.TRYWAIT` loop with no `CCTL.IVALL` (13.3: 0x1b70–0x1bd0), followed by `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU` and the release arrive. C's `.acquire.cluster` wait keeps its predicated `CCTL.IVALL`.

**Caveats.**
- As in T1463, the commit arrives at or after the MMA's completion edge. So the zeros say the `.cta` waiter never saw the signal before the MMA's write was readable through the relay. They are not beyond delay (delay?).
- The calibration catches a signal sent before the MMA completes.
- B300 only; one non-multicast `cta_group::1` spelling.

**Meaning.** A peer CTA's `.acquire.cta` wait on its own barrier, observing a commit routed there, ordered the relay after the commit's tracked MMA on both toolchains, with and without a flood. This is the class the model grants by placing the signal on its barrier. With T947 (a paired multicast commit read by the odd CTA's default wait), it covers the commit spellings the kernels and the front end use.

**Files.**
- `outputs/<build>/{run.out,audit.txt,ptxas.version,flags.txt}`
- `sass-excerpts.txt`
- `sha256.txt`
