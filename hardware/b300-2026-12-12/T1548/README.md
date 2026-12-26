# T1548 (commit-release-af, B300) — `tcgen05.fence::after_thread_sync` before an empty `tcgen05.commit` changes nothing: the commit's arrival still does not carry its issuer's earlier weak or `.relaxed.gpu` stores, nor order its earlier `.relaxed.gpu` loads before the waiter's later stores (HW+); the fence is a lone `NOP`; an acquire load holds the commit and a bulk copy behind it in the compiled code, and its load buffering never showed (HW0 cal.)

**Question.** PTX orders an asynchronous `tcgen05` operation after a `tcgen05.fence::after_thread_sync` "after all the prior tcgen05 and the execution ordering operations" ([S:41264–41265](../../../reference/ptx-isa-9.4.txt#L41264)), morally strong `ld`, `st` and `atom` among those ([S:41255–41258](../../../reference/ptx-isa-9.4.txt#L41255)). Read with the commit's arrive-on as a release (D-CR, `Model/Model.lean`, `rel`) and composed, that order would carry the issuer's stores before the fence to an acquiring observer of the commit's barrier. ours asked whether the B300 keeps that order, on T1463's `n_store` row ([T1463](../../b300-2026-12-06/T1463/README.md): without the fence the stores were stale in 35.5–48.3% of words), and whether it keeps the load direction, on T236's load-buffering shape ([T236](../../../litmus/tcgen05/commit-to-peer-does-not-carry-issuer-load.litmus): without the fence the issuer's relaxed load read the waiter's later store).

**Result.** With the fence, the peer read the words stale in 35.58% (ptxas 13.3) and 48.90% (12.9) of 5.92M per build for weak stores, and 35.61% and 48.90% for `.relaxed.gpu` stores (`STG.E.STRONG.GPU`); `n_store` in the same process 36.32% and 48.98%; the release-arrive control 0. The fence compiles to one `NOP` between the last `STG` and the `UTCBAR`, nothing waiting on the stores. After `ld.acquire.gpu`, a `CCTL.IVALL` waiting on the load's scoreboard comes before the `UTCBAR` (with or without the fence, and lane-predicated) and before a bulk copy's `UBLKCP`; after `ld.relaxed.gpu` and the fence the `UTCBAR` waits for nothing from the load. Load direction: the issuer's `.relaxed.gpu` loads read the waiter's later store in 60.09% (13.3) and 35.27% (12.9) of 5.92M loads with the fence, 61.26% and 34.25% without; `.acquire.gpu` loads with the fence, 0 in the same run.

## Probe

[Source](../../tests/commit-release-af/test.cu) (T1463's [harness](../../tests/commit-release/test.cu) with four rows appended at the end of the row enum, the old rows' template indices and SASS, control words included, identical to T1463's final build) · [build](../../tests/commit-release-af/build.sh) · [run](../../tests/commit-release-af/run.sh) · [SASS audit](../../tests/commit-release-af/audit.py) · [table](../../tests/commit-release-af/report.py). Roles, launch and placement are T1463's: two-CTA clusters, one CTA per SM, A is rank 0's warp 0 lane 0, V rank 1's warp 0 lane 0, P a count-one barrier in rank 1, the store burst from rank 0's warps 4–7.

| row | A's sequence (everything else as `n_store`) |
| --- | --- |
| `n_store` (T1463) | 8 × `st.global.u32` of t + 1 to fresh lines, then `tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [mapa(P, 1)]` |
| `c_store` (T1463, control) | the stores, then `mbarrier.arrive.release.cluster.shared::cluster.b64 _, [mapa(P, 1)]` |
| `n_store_af` | the stores, `tcgen05.fence::after_thread_sync`, the commit |
| `s_store_af` | as `n_store_af` with `st.relaxed.gpu.global.u32` |
| `l_acq_af`, `l_rlx_af` (SASS only) | `ld.acquire.gpu` / `ld.relaxed.gpu` of a global word, the fence, the commit, then a store of the loaded value |
| `lb_rlx` | 8 × `ld.relaxed.gpu.global.u32` of word 0 of fresh lines, the commit (no fence), then 8 `st.global.u32` of the loaded values to word 16 of the lines; V, after its wait, 8 × `st.relaxed.gpu.global.u32` of t + 1 to word 0 |
| `lb_rlx_af` | as `lb_rlx` with the fence between the loads and the commit |
| `lb_acq_af` | as `lb_rlx_af` with `ld.acquire.gpu.global.u32` |

V waits on P (`try_wait.parity.acquire.cluster` loop) and reads the eight words (`ld.global.cg`), counting those not t + 1. A follow-up build (SASS only, `followup/` in the outputs) adds `l_acq_pred_af` (the acquire load lane-predicated), `l_acq_bulk` (an acquire load, then a 16-byte `cp.async.bulk…mbarrier::complete_tx::bytes`, no fence) and `l_acq_pred_bulk`. The `lb_` rows (a second build, `loaddir/` in the outputs; the source is this harness's final form, the earlier rows' templates unchanged) count A's loaded values equal to t + 1, V's store of the same trial; the payload is zeroed before each launch.

## Run

December 12, 2026, GPU 4 of our B300 node (B300 SXM6 AC, cc 10.3, driver 620.70.10), through the agent-bus v2 board (backfill, `benchmark-timing`, ended rc=0): the 13.3 build at 10:30:42 and the 12.9 build at 10:30:55 EST, about 1.5 s of GPU time each. No booking or exclusive holder on any GPU; GPU 4 carried other users' unregistered processes (195.6 GiB in use), so the run may have shared it. 5,000 trials × 2 launches × 74 clusters × 8 words = 5,920,000 words per row and build; placement `same_sm 0`, `rank0_ctas 148`. One run per row and build. The `lb_` rows: a second board entry on GPU 4, backfill, ended rc=0, 10:46:32–10:46:50 EST, the same placement and counts (5,920,000 loads per row and build); GPU 4 again carried other users' processes (about 195.5 GiB).

## SASS

ptxas 13.3 (V13.3.73) and 12.9 (V12.9.86), sm_103a, T1463's flags (`-DNPADS=8 -DFLOOD=0`); `audit.py` passes every row in both builds. `n_store_af` differs from `n_store` between the last `STG.E` and the `UTCBAR` only by one `NOP`; `s_store_af` is the same with `STG.E.STRONG.GPU`. The stores set only a read scoreboard and nothing waits on it before the `UTCBAR`; no `DEPBAR`, `CCTL`, `MEMBAR`, `WARPSYNC`, `FENCE` or `ERRBAR` stands between. `l_acq_af` (13.3): `LDG.E.STRONG.GPU wr=SB2`, `CCTL.IVALL wait=SB2`, `NOP`, `ELECT`, `UTCBAR`; the same `CCTL` wait without the fence. `l_rlx_af`: `LDG.E.STRONG.GPU wr=SB5`, `NOP`, `ELECT`, `UTCBAR`, the commit waiting on nothing from the load. Follow-up: in `l_acq_pred_af` and `l_acq_pred_bulk` the predicate becomes a branch around `LDG.E.STRONG.GPU` and `CCTL.IVALL`, the `CCTL` waiting on the load's write scoreboard before the `UTCBAR` or `UBLKCP` on lane 0's path; `l_acq_bulk` has `LDG.E.STRONG.GPU`, `CCTL.IVALL` waiting on it, then the copy's setup and `UBLKCP.S.G`. `lb_rlx` and `lb_rlx_af`, both ptxas: eight `LDG.E.STRONG.GPU wr=SB5`, nothing waiting on SB5 before the `UTCBAR` (its own wait SB1 under 13.3, which the loads do not set, none under 12.9), the first wait on SB5 the first value `STG` after the commit's `ELECT` loop; `lb_rlx_af` differs only by one `NOP` before the `ELECT` (and a `PLOP3` moved among the loads). `lb_acq_af`: each `LDG … wr=SB2` followed by `CCTL.IVALL wait=SB2` before the next load, the `UTCBAR` after the eighth. Scoreboard bits were decoded with the published Volta–Hopper control layout, checked on this binary by producer/consumer pairs. Excerpts: `excerpts/` in the outputs.

## Results

| row | ptxas 13.3: stale / words | ptxas 12.9: stale / words |
| --- | ---: | ---: |
| `n_store` | 2,150,154 / 5,920,000 (36.32%) | 2,899,492 / 5,920,000 (48.98%) |
| `n_store_af` | 2,106,126 / 5,920,000 (35.58%) | 2,894,817 / 5,920,000 (48.90%) |
| `s_store_af` | 2,108,239 / 5,920,000 (35.61%) | 2,895,067 / 5,920,000 (48.90%) |
| `c_store` | 0 / 5,920,000 | 0 / 5,920,000 |

| row | ptxas 13.3: loads reading V's store / loads | ptxas 12.9 |
| --- | ---: | ---: |
| `lb_rlx` | 3,626,506 / 5,920,000 (61.26%) | 2,027,558 / 5,920,000 (34.25%) |
| `lb_rlx_af` | 3,557,227 / 5,920,000 (60.09%) | 2,087,742 / 5,920,000 (35.27%) |
| `lb_acq_af` | 0 / 5,920,000 | 0 / 5,920,000 |

Every other load returned 0.

## What it shows

- **Status.** HW+: with `tcgen05.fence::after_thread_sync` between them, an empty `cta_group::1` commit routed to a peer's barrier does not publish its issuer's earlier weak or `.relaxed.gpu` global stores to the peer's acquiring observer; the control fires (0) in the same process. The fence compiles to a `NOP`, so the program runs `n_store`'s code. HW+ too: with the fence, the issuer's `.relaxed.gpu` loads read the waiter's later store (load buffering through the commit's barrier), as T236 showed without it. HW0 cal.: the `.acquire.gpu` form never did, `lb_rlx_af` firing in the same run; CO: an acquire load holds a later commit and a later bulk copy behind its data (`CCTL.IVALL`), lane-predicated too; a relaxed load does not hold the commit.
- **For the model.** PTX's after-fence order (S:41264–41265) composed with D-CR's release would forbid this outcome; the machine shows it, so the arrive-on carries only the commit's tracked work (D-CR) and the order the fence gives an asynchronous `tcgen05` operation stays a causality path's last step (`Exec.BaseCause`). candidate C1 forbids the three `allowed` outcomes below, calling the programs clean. The acquire load's order is the compiled code's execution precedence, which PTX's text does not give a load; the model admits that outcome (`unseen`).
- **Not measured.** No MMA (an MMA tracked by the commit is not tested here); one run per row; one machine (B300), ptxas 13.3 and 12.9 only.

## Bulk-copy rows (calibration silent)

A third build (`bulkdir/` in the outputs; its test.cu, sha256 `974f6027904084767e…`, adds two rows to this harness's final form) asks the load direction through a bulk copy's complete-tx instead of the commit: `lb_rlx_bulk` is `lb_rlx` with A's commit replaced by `cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [mapa(operand area, 1)], [line 0 + 32 bytes], 16, [mapa(P, 1)]` and V's arrival on P by `mbarrier.arrive.expect_tx.relaxed.cta.shared::cta.b64 _, [P], 16` before its wait; `lb_acq_bulk` is the same with `ld.acquire.gpu.global.u32`. Run on GPU 4 through the board (backfill, `benchmark-timing`, ended rc=0), 11:50:42–11:51:01 EST, the same placement and counts; the build's `audit.py` passes rows 0–29 and stops with an error on the first bulk row (the audit has no check for them), whose SASS was read by hand: `lb_rlx_bulk` eight `LDG.E.STRONG.GPU`, `wr=SB5`, then the copy's `UBLKCP.S.G` waiting on none of them (on SB1 under 13.3, which the loads do not set, on nothing under 12.9); `lb_acq_bulk` each `LDG … wr=SB2` followed by `CCTL.IVALL wait=SB2` before the next load and the copy, both ptxas.

| row | ptxas 13.3: loads reading V's store / loads | ptxas 12.9 |
| --- | ---: | ---: |
| `lb_rlx` (rerun) | 3,611,625 / 5,920,000 | 1,992,664 / 5,920,000 |
| `lb_rlx_af` (rerun) | 3,544,983 / 5,920,000 | 2,054,807 / 5,920,000 |
| `lb_acq_af` (rerun) | 0 / 5,920,000 | 0 / 5,920,000 |
| `lb_rlx_bulk` | 8 / 5,920,000 | 0 / 5,920,000 |
| `lb_acq_bulk` | 0 / 5,920,000 | 0 / 5,920,000 |

The relaxed calibration fires 8 times under 13.3 and never under 12.9 (presumably the copy, its completion on P and V's wake outlast A's loads; no timing was recorded), so `lb_acq_bulk`'s 0 says nothing about an acquire load's order before a bulk copy (HW0, uncalibrated); that order stays the SASS's (CO). The reruns of the `lb_` rows agree with the second build within one percentage point.

## Litmus

`litmus/tcgen05/commit-to-peer-after-fence-does-not-carry-issuer-store` (`n_store_af`), `litmus/tcgen05/commit-to-peer-after-fence-does-not-carry-issuer-strong-store` (`s_store_af`), `litmus/tcgen05/commit-to-peer-after-fence-does-not-carry-issuer-load` (`lb_rlx_af`), all `allowed`; `litmus/tcgen05/commit-after-fence-acquire-load-cycle` (`lb_acq_af`, HW0 cal., `unseen`) and `litmus/async/bulk-copy-complete-tx-acquire-load-cycle` (the SASS, CO, `unseen`).

## Files

Sources: `hardware/tests/commit-release-af/` (test.cu sha256 `e8c0bcf60d328696…`, audit.py `9bc34c8139b029c2…`). Outputs: `<hw-outputs>/b300-2026-12-12/T1548/` (`run1/<v>-p8-f0/run.out`, `audit.txt`, `test.sass`; `excerpts/`; `followup/`; `loaddir/` (the `lb_` rows' build, `run1/`, `board-run1.log`); `bulkdir/` (the bulk-copy rows' build, the same layout); the helper's `REPORT.md` with every excerpt and command).
