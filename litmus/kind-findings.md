# Fault-kind findings

Files whose `bad` line names the faults PTX gives (README, Expectations) but whose decided verdict shows other ones, as of `evtchk` at head: each is a place where the model, or its search, and PTX's text differ. Undecided files are not listed. The citations are the files' own.

| File | PTX gives | The model shows | Where they part |
|---|---|---|---|
| `async/exit-issuer-pending-bulk-store-read-before-sibling-overwrite` | [race] (S:20644-20647, S:23074-23100) | [hang] | D-EX: the exited thread never arrives, so the barrier hangs |
| `async/exit-issuer-pending-cpasync-write-before-sibling-overwrite` | [race] (S:20910-20912, S:7116-7119) | [hang] | D-EX: the exited thread never arrives, so the barrier hangs |
| `collectives/aligned-bar-sync-diverged-predicate-guard-bad` | [undefined] (S:26734-26737, S:26755) | [hang] | an aligned barrier part of a warp skips: the others wait |
| `collectives/aligned-bar-sync-skipped-by-one-warp-undefined` | [undefined] (S:26734-26737, S:26755) | [hang] | an aligned barrier part of a warp skips: the others wait |
| `collectives/bar-arrive-split-warp-different-barriers-hangs` | [hang] (S:26702-26703) | [undefined] | D-WARP: lanes at two lines fault at the meeting |
| `collectives/barrier-cluster-exited-peer-cta-unblocks-without-order` | [race] (S:26587-26588, S:26910-26911, S:7116-7119) | [hang] | D-EX: the exited thread never arrives, so the barrier hangs |
| `collectives/barrier-cluster-wait-without-arrive-hangs-bad` | [hang] (S:26910-26911) | [undefined] | no step for a wait with no arrival before it (stuck at `cluWait`) |
| `collectives/barrier-sync-split-warp-different-barriers-hangs` | [hang] (S:26702-26703) | [undefined] | D-WARP: lanes at two lines fault at the meeting |
| `collectives/bar-sync-two-phases-then-race-before-hang-bad` | [race, hang] (S:7116-7119) | [hang] | a race on a run that never completes is not reported |
| `collectives/dsmem-store-fence-release-cta-as-last-instruction-bar-sync-load-races` | [race] (S:26586-26588, S:26702-26706, S:7157-7160, S:7116-7119) | [hang] | D-EX: the exited thread never arrives, so the barrier hangs |
| `collectives/exited-thread-store-not-ordered-by-bar-sync` | [race] (S:26712-26714, S:7116-7119) | [hang] | D-EX: the exited thread never arrives, so the barrier hangs |
| `collectives/fence-acq-rel-then-exit-barrier-cluster-wait-load-races` | [race] (S:26910-26911, S:26921-26924, S:7116-7119) | [hang] | D-EX: the exited thread never arrives, so the barrier hangs |
| `collectives/fence-acq-rel-then-exit-bar-sync-load-races` | [race] (S:26586-26588, S:26702-26706, S:7157-7160) | [hang] | D-EX: the exited thread never arrives, so the barrier hangs |
| `collectives/fence-mbarrier-init-then-exit-bar-sync-arrive-races-init` | [race, invalid] (S:28747-28748, S:7116-7119) | [hang] | D-EX: the exited thread never arrives, so the barrier hangs |
| `collectives/fence-release-as-last-instruction-bar-sync-load-races` | [race] (S:26586-26588, S:7157-7160) | [hang] | D-EX: the exited thread never arrives, so the barrier hangs |
| `collectives/fence-release-then-exit-bar-sync-load-races` | [race] (S:26586-26588, S:7157-7160, S:7273-7274) | [hang] | D-EX: the exited thread never arrives, so the barrier hangs |
| `collectives/fence-sc-then-exit-same-warp-bar-sync-load-races` | [race] (S:26702-26706, S:7157-7160) | [hang] | D-EX: the exited thread never arrives, so the barrier hangs |
| `collectives/ldmatrix-exited-lane-hangs-2lane` | [undefined] (S:34862-34863) | [hang] | D-EX: the exited lane never arrives, so the collective hangs |
| `collectives/race-on-stalling-branch-beside-bar-sync` | [race, hang] (S:7116-7119, S:26700-26705) | [hang] | a race on a run that never completes is not reported |
| `inherent/I16b-init-no-fence-peer-remote-arrive-bad` | [race, invalid] (S:28747-28748) | [race, hang] | no fault for an operation on an mbarrier its init does not precede |
| `mbarrier/fence-mbarrier-init-other-warps-init-peer-arrive-bad` | [race, invalid] (S:27046-27049) | [race, hang] | no fault for an operation on an mbarrier its init does not precede |
| `mbarrier/init-cluster-none-relaxed-peer-bulk-copy-complete-tx` | [race, invalid] (S:26929-26931, S:28747-28748) | [race, hang] | no fault for an operation on an mbarrier its init does not precede |
| `mbarrier/init-cluster-none-relaxed-peer-remote-arrive` | [race, invalid] (S:28747-28748) | [race, hang] | no fault for an operation on an mbarrier its init does not precede |
| `memory/relay-cta-handoff-relaxed-arrive-dsmem-stale` | [race] (S:7278-7280, S:7116-7119) | [undefined] | the search finds undefined runs and no race |
| `memory/relay-cta-handoff-relaxed-arrive-dsmem-stale-twin-fence-acq-rel` | [race] (S:7278-7280, S:7116-7119) | [undefined] | the search finds undefined runs and no race |
| `queries/gate-relaxed-loop-none-then-load` | [race] (S:29946-29947, S:7174-7194, S:7116-7119) | [undefined] | the search finds undefined runs and no race |
| `queries/poll-late-line-undefined-on-polled-value-bad` | [undefined] (S:10406, S:26343-26353) | [invalid] | a folded loop's attempt on which its body has no result is an access outside its definition (`Op.defined`), not a thread without a step |
| `tcgen05/exited-lane31-before-alloc-bad` | [undefined] (S:41568-41569) | [hang] | D-EX: the exited lane never arrives, so the collective hangs |
