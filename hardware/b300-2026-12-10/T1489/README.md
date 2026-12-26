# T1489 (B300; the H200 program written): after `cp.async.bulk.wait_group.read 1` and `bar.sync 1, 128`, a sibling warp's generic overwrite of the waited group's tensor-store source, with no proxy fence, never reached the copy, while a spin of the wait's own length let it through in 6.0–7.6% of trials: HW0 cal., beyond delay (same-bin), six builds; plain bulk stores the same (run 2)

**Question.** The model takes `cp.async.bulk.wait_group.read` as a proxy fence at the waiter (`Cross`, `Lachesis/Model/Model.lean`), so a sibling released by a barrier after the wait may overwrite the source by generic stores with no `fence.proxy.async`. inventory ranked this third. The reading is used by one central kernel at 15 sites: c70-blackwell-gemm's epilogue (K:c70-blackwell-gemm:3120–3163, then :3261). There the warps write a staging buffer, `fence.proxy.async.shared::cta`, `bar.sync 1, 128`; warp 0 issues `elect.sync`-guarded `cp.async.bulk.tensor.3d.global.shared::cta.bulk_group` stores of it, `commit_group`, `cp.async.bulk.wait_group.read 1`; `bar.sync 1, 128`; then the warps write the other buffer, which the waited group read. PTX: `.read` waits "until all the bulk async operations in the specified bulk async-group have completed … the reading from their source locations" ([S:23095–23100](../../../reference/ptx-isa-9.4.txt#L23095)). Earlier records: T358 (the waiting thread's own later store; delay?) and T912 (the issuing thread's own overwrite after `.read 1` with empty groups; beyond delay). No record had a live issuer's `.read` wait carried to a sibling warp by a CTA barrier (T1018's siblings followed an issuer that exited or did not wait).

**Program** (`hardware/tests/read-cross/test.cu`, `run.sh`, `audit.py`, `samebin.py`). One CTA per SM (148), 128 threads, 32 iterations per launch.
- **Buffers.** 16 KiB buffers, each four 32 × 32 `u32` boxes, stored by a 3D tensor map (unswizzled).
- **Each iteration i:**
  - warps 1–3 write V(i) into every word of the iteration's buffer, tail first, with `st.shared.u32`;
  - every thread runs `fence.proxy.async.shared::cta` and `bar.sync 1, 128`;
  - warp 0 issues eight rounds of the buffer's four boxes to scratch, then the four measured boxes to `out[cta][i]`, all `elect.sync`-guarded tensor stores. The rounds are a flood that queues ahead and slows the measured reads;
  - warp 0 then runs one of the modes below; all four warps then run `bar.sync 1, 128`.
- **Modes:**
  - `q`: one buffer S. `commit_group` (group A, S's copies), four boxes of a second buffer T to scratch, `commit_group` (group B), then `.read 1`, which covers A. The next iteration overwrites S.
  - `cal D`: as `q` with the first commit left out (A and B one group), a clock spin of D cycles, then `.read 1`, which covers nothing. Same instructions, one commit fewer, as T912's mode 0. D is 0, 256, 512, 768, 1024 or 1536.
  - `c70`: c70's own double buffering, buffer i & 1. One group per iteration and `.read 1`, which covers group i−1, the source of iteration i+1's writes.
  - `ref`: as `q` with `.read 0`.
- **Measurement.**
  - Warp 0 times each wait from its last commit to the wait's exit, spin included.
  - A check kernel then counts, per trial (CTA and iteration), words of `out[cta][i]` that are V(i) (old), V(k) for k > i (fresh: a later overwrite read by the copy) or anything else. It bins trials by wait length in 64-cycle bins.
  - The last iteration of each CTA is never overwritten (37,888 of 1,212,416 trials per row).
- All rows run in one process per build.

**Runs.** 256 launches per row (1,212,416 trials, 4,966,055,936 words). Builds: ptxas 13.3 (V13.3.73), 12.9 (V12.9.86), 13.0 (V13.0.88), 13.1 (V13.1.115) and 13.2 (V13.2.78) for `sm_103a`, plus the driver JIT (compute_103a PTX from nvcc 13.3, driver 620.70.10). The run used GPU 4 through `bus run` backfill, entry `…-135519-…`, 13:55:19–13:56:06 EST. The board showed GPU 4 free; another process held 179.9 GB on it, 11% busy at the start (`outputs/gpu-135519.txt`). The same source was built for `sm_90a` under the five ptxas for its SASS; there is no H200 here.

**Result** (`outputs/run-<build>.txt`, `outputs/samebin.txt`). In every build:

| row | trials with a fresh word | fresh words | wait (cycles, from the bins) |
|---|---:|---:|---|
| `cal` D = 0 | 1,174,528 (every exposed trial) | 2,267,479,312–2,438,317,696 | 128–383 |
| `cal` D = 256 | 1,174,528 | 1,628,023,552–1,688,349,456 | 256–511 |
| `cal` D = 512 | 1,170,775–1,174,528 | 419,491,136–453,057,848 | 512–639 |
| **`q`** | **0** | **0** | **768–1,343** (76–77% in 768–895) |
| `c70` | 0 | 0 | 0–63 in every trial |
| `ref` | 0 | 0 | 1,280–2,239 |
| `cal` D = 768 | 72,368–92,595 | 8,521,256–11,157,736 | 768–895 |
| `cal` D = 1024 | 0–1 | 0–128 | 1,024–1,151 |
| `cal` D = 1536 | 0 | 0 | 1,536–1,663 |

No word was ever "other". In three calibration rows (12.9 at D = 1536, 13.1 at D = 1024 and 1536) 236, 88 and 328 trials fell in the last bin, 4,032 cycles or more. **Same-bin prediction** (`samebin.py`; T1157's rule): the question's trials in each 64-cycle wait bin, times the calibration's fresh rate in that bin. Summed over the bins both reached, 939,710–943,263 of the question's trials (bins 768–895 and 1,024–1,151), this gives 68,727–81,273 fresh trials per build, against 0 observed. A spin as long as the question's wait (D = 768) let the sibling's overwrite reach the copy in 6.0–7.6% of trials. `.read 1` with the barrier never did. So the zero is beyond the wait's delay: the wait held until the reads were done, not merely for its length. (`samebin.py` counts only bins where the calibration has at least 1,000 trials; the floor, added for run 2, leaves run 1's numbers unchanged.)

**Run 2: plain bulk stores, and run 1 again under load** (`outputs/run2/`). `test-b.cu` is `test.cu` with every tensor store replaced by `elect.sync`-guarded `cp.async.bulk.global.shared::cta.bulk_group [g], [s], 4096` of the same box to the same global bytes. This is the litmus file's form; its rows are named with a `p` prefix. `run.sh` now builds and runs both programs. Run 2 used the same six builds on GPU 3 through `bus run` backfill, entry `…-141626-…`, 14:16:26–14:17:32 EST. GPU 3 also carried another member's training run, 28.0 GB at 100% (`outputs/run2/gpu-141626.txt`). Results, every build:
- `pq` gave 0 fresh in 1,212,416 trials, as did `pc70` and `pref`.
- `pcal` fired: at D = 0 in 1,174,005–1,174,165 trials; at D = 768 in 31,840–91,268 (2.6–7.5%); at D = 1024 in 0–14; at D = 1536 in 0–22.
- Same-bin prediction for `pq`: 20,750 (12.9), 21,164 (13.0), 88,916 (13.2), 83,493 (13.3) and 67,928 (JIT), against 0 observed.
- Under 13.1 it is only 44. Most of 13.1's `pq` waits fell at 896–1,151 cycles, partly between the calibrated bins (D = 768 and 1024), so 13.1's plain row is not beyond delay by this rule.
- `test.cu` again (the `run-<build>.txt` files): `q` gave 0 in every build, with predictions 79,320–92,229.
- Under the other job's load a few hundred trials per row fell outside the main bins, some under 64 cycles: there the issuer was delayed before its clock read.

The SASS of `test-b.cu` (`outputs/run2/audit.txt`, `audit-sm90a-testb.txt`) is `test.cu`'s with `UBLKCP` for `UTMASTG`: `DEPBAR.LE SB0, 0x1` before warp 0's `BAR.SYNC` in every build for sm_103a and sm_90a.

**SASS** (`outputs/audit.txt` for sm_103a with the JIT, `outputs/audit-sm90a.txt`; `sass-excerpts.txt`). Every build and mode, both machines, is `ok`:
- warp 0, `c70`: `UTMASTG.3D` ×36, `UTMACMDFLUSH`. In `q` and `ref`: ×36, `UTMACMDFLUSH`, ×4, `UTMACMDFLUSH`. In `cal`: ×40, `UTMACMDFLUSH`, the spin. Then `CS2R` clock, `DEPBAR.LE SB0, 0x1` (`ref`: `0x0`), `CS2R`, `BAR.SYNC.DEFER_BLOCKING 0x1, 0x80`;
- the writers: the `STS` loop at the top of the next iteration, after that `BAR.SYNC`, before `MEMBAR.ALL.CTA; FENCE.VIEW.ASYNC.S` (c70's fence before the copies, not between the wait and the overwrite).

`.read 1` lowers to the same `DEPBAR.LE SB0, 0x1` as the full wait (T358, T912). **Who decides:**
- ptxas places the wait before warp 0's barrier.
- The machine decides that the `DEPBAR`'s count covers the waited group's source reads, and that the barrier's release then carries them to the siblings' later stores.

**What it shows and what it cannot.**
- On the B300, in c70's epilogue order with a slow group, a sibling's unfenced overwrite after `.read 1` and a named barrier never reached the copy. This held beyond the wait's delay, in six builds. It is the order `Cross` grants, in its one central shape.
- It cannot separate `.read` from the full wait: both are the same `DEPBAR`. The question's wait (768–1,343 cycles) ended well before `ref`'s `.read 0` (1,280–2,239, which also covers group B). So the `DEPBAR` waited at least for group A's source reads; whether it also waits for A's writes (full completion) is not shown.
- The `c70` row's zero is uncalibrated. In the double-buffered shape the older group had finished reading before the wait in every trial (wait under 64 cycles), so the wait decided nothing there.

**Simplifications.**
- Against c70: only warps 1–3 write (c70: all four, the issuing warp included, which T912 covers for the issuing thread); `st.shared.u32` for `st.shared.f32` (both `STS`); 32 × 32 `u32` boxes for c70's f32 boxes; no `tcgen05.ld` or arithmetic between.
- The question adds a second group (T) after the measured one, and a flood, so that `.read 1` has a pending group to wait for.

**Earlier versions** (`outputs/earlier/`, 8 launches, 13.3):
- `smoke-a-double-buffer.txt`: the first version, double buffering only. Its `.read 2` calibration never fired, because a whole iteration passed before the overwrite. This led to the S/T design.
- `smoke-b-per-warp-count.txt`: the S/T design, its `trials_fresh` counted once per warp (overcounted).
- `smoke-c-lag-bins.txt`: the final program at 8 launches.

**Files.**
- Run 2: `outputs/run2/`, the same files for both programs (`run-<build>.txt` for `test.cu`, `runb-<build>.txt` for `test-b.cu`, `jitsass-test.txt`, `jitsass-testb.txt`, `audit.txt` for both programs, `audit-sm90a-testb.txt`).
- Run 1: `outputs/run-<build>.txt`, `samebin.txt`, `gpu-135519.txt`, `bus.txt`, `jitsass.txt`, `audit.txt`, `audit-sm90a.txt`, `build.txt`, `build-sm90a.txt`.
- `outputs/earlier/`.
- `sass-excerpts.txt` and `sha256.txt`.

Raw outputs are in `<hw-outputs>/t1489/` (`SHA256SUMS`). To rerun: `hardware/tests/read-cross/run.sh build OUT`, then `run.sh run OUT GPU 256`; on the H200 `ARCH=90a`, as `hardware/tests/h200-owed/run.sh` does.
