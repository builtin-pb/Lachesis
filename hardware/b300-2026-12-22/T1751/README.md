# T1751 (B300): a late, contended Tensor Memory grant handed to another warp by a relaxed flag was never overtaken by that warp's store, with or without the before-fence; the flag store follows the grant's retry loop in the code (HW0 cal., CO)

**Question.** Warp A runs `tcgen05.alloc`, `tcgen05.fence::before_thread_sync` and a relaxed `.cta` store of a flag. Warp B spins on the flag with relaxed loads, runs `tcgen05.fence::after_thread_sync`, stores to the granted columns, waits, loads them back and compares. The model now calls this clean (`litmus/tcgen05/relaxed-flag-handoff-grant-fences-other-warp-st-clean.litmus`) and its twin without the before-fence a race. Does B's store ever take effect before the grant?

**Answer.** Never: 0 of 42,624,000 trials per row, in all six rows. Controls in the same processes, in which B does not wait for the grant, failed in up to 100% of trials, so the test sees an early store. But every ptxas puts the flag store after the exit branch of the grant's retry loop, so the zero is compiled order. The before-fence is a `NOP` that waits on nothing, and the twin without it read 0 as well, so the test does not separate the clean program from the racy one.

**Program** ([grant.cu](../../tests/grant-relaxed-flag/grant.cu)). Two CTAs share each of 148 SMs.
- **The holder** allocates all 512 columns as 16 grants of 32, marks each, and gives up its allocation permit so the tester can start. For each of 16 trials it waits for A's request, spins 0–2,047 cycles, reads the marker, stores it again, waits for that store, stamps the SM's clock and frees that one grant.
- **A** asks for 32 columns while none is free, so its `alloc` is blocked until the holder's free. The holder is another CTA because ptxas's per-CTA allocation record traps a CTA whose own free grants its blocked request (T1470).
- **B**, on the holder's lane quarter, stores to the column about to be freed. Its address is checked against A's grant afterwards.

An early store shows in three ways: the holder reads B's value, B later reads the holder's marker (its value is lost), or B's clock stamp precedes the holder's.

**Result**, summed over ptxas 13.3, 12.9, 13.0, 13.1, 13.2 and the driver's JIT; per build in [outputs/](outputs/). The lag is from the holder's stamp just before its free to B's store, in cycles.

| row | flag | early | trials | lag, least to greatest |
| --- | --- | --- | --- | --- |
| **the litmus program** | global | **0** | 42,624,000 | 343 to 827 |
| | shared | **0** | 42,624,000 | 341 to 664 |
| **the twin with no before-fence** | global | **0** | 42,624,000 | 350 to 796 |
| | shared | **0** | 42,624,000 | 342 to 663 |
| **the flag stored by lane 31** | global | **0** | 42,624,000 | 342 to 729 |
| | shared | **0** | 42,624,000 | 341 to 664 |
| control: A's flag before its `alloc` | global | 1,420,238 | 1,420,800 | −3,345 to 465 |
| | shared | 1,420,800 | 1,420,800 | −3,400 to −102 |
| control: B spins 0 cycles from the request, no flag | – | 710,400 | 710,400 | −3,380 to −167 |
| the same, 1,000 | – | 553,578 | 710,400 | −2,396 to 869 |
| the same, 2,000 | – | 205,473 | 710,400 | −1,438 to 1,860 |
| the same, 3,000 | – | 405 | 710,400 | −405 to 2,849 |
| the same, 4,000 and 6,000 | – | 0 | 710,400 each | 631 to 5,849 |

In every early trial the values agreed with the clock: B's value was gone at its second read, 4,000 cycles later. No row had another value, a fault, an address differing from A's grant, or a pair on different cells (`other`, `addr_mismatch`, `cells_apart` 0).

**As compiled** ([sass-audit.txt](sass-audit.txt), by [audit.py](../../tests/ring-restricted/audit.py)), in all six builds:
- `tcgen05.alloc` is an elected lane's `UTCATOMSWS.FIND_AND_SET.ALIGN`, retried behind a branch on its answer, then the address store and a `WARPSYNC.ALL`. The flag store (`STG.E.STRONG.SM` or `STS`) comes after both.
- `tcgen05.fence::before_thread_sync` is one `NOP` with no wait. The twin's code lacks only that. B's spin ends in a branch on the loaded flag, before its `STTM`.
- In the first control the flag store precedes the request.

**What it shows.** As compiled, a relaxed flag after a grant is never seen before the grant, even when the grant is late and contended. That supports the clean verdict as far as every ptxas we have, not the fences' part in it: the twin's race could show only if a store issued past an unresolved branch. No lowering we have issues the flag store before the retry loop ends.

**Caveats.** One machine and driver; grants of 32 columns, not the litmus file's 512 at address 0; 256-thread CTAs. B accesses columns whose marker the holder has already checked and restored; a store landing between the holder's last store and its free would show only in the clock stamps. A first version of the harness paired warps of equal rank, whose lane quarters differ between co-resident CTAs (tcgen05.md): its controls did not fail in value, so its runs do not count.

**Run.** 2026-12-22, 02:16:28–02:19:38 EST, GPU 7 (B300 SXM6 AC, 148 SMs), driver 620.70.10, agent-bus backfill, `rc=0` in every process. Another tenant held 66,040 MiB on the GPU. Rebuild and rerun with [tests/ring-restricted](../../tests/ring-restricted/)'s scripts: `SRC=../grant-relaxed-flag/grant.cu BIN=<dir> build.sh`, then `NAME=grant BIN=<dir> OUT=<dir> run.sh`. Hashes in [sha256.txt](sha256.txt).
