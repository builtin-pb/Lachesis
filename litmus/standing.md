# Standing contradictions

The 116 litmus files whose expectation `evtchk` contradicts on this model, by what is wrong, then by cause. Each file's own lines give PTX's text for its expectation; the D-names are [SURFACE.md](../Lachesis/SURFACE.md)'s.

Run on December 26, 90 s a file (`evtchk --time 90`), 2,481 files. 2,073 pass, 116 are contradicted, 176 are undecided (153 of them out of time), 116 are refused or not covered, 22 of these though expected clean or forbidden. In 241 files a fault was found and not replayed in Lean, most often because a grant's or a free's cells are left out of the check.

| What is wrong | Files |
|---|---:|
| 1. Faulty, but judged clean | 3 |
| 2. An outcome that a GPU shows, forbidden in a program judged clean | 4 |
| 3. Faulty, and judged faulty by another fault | 37 |
| 4. Judged faulty, though the file names no fault | 54 |
| 5. A forbidden outcome admitted | 18 |

## 1. Faulty, but judged clean

The unsound direction: PTX, or a record, gives the program a fault, and the model finds none in the whole search.

- An unmarked multiply and add stay two operations (D-UNF) (1): `numerics/unmarked-packed-mul-sub-bar-count`
- Two lanes of a warp meet at one aligned line on different passes of a loop (D-PASS, `aligned_skewed_open`) (1): `open-faults/aligned-bar-sync-within-warp-loop-skew-bad`
- What a restricted acquire hears is carried on by a wider release (D-RACQ) (1): `fences/restricted-acquire-relayed-by-global-release-shared-store-races`

## 2. An outcome that a GPU shows, forbidden in a program judged clean

Unsound for what a program may compute, not for whether it is safe.

- An unmarked multiply and add stay two operations (D-UNF) (4): `numerics/unmarked-mul-into-add-f32-fused-by-ptxas`, `numerics/unmarked-mul-pack-unpack-b64-into-sub-f32-fused`, `numerics/unmarked-mul-through-identity-into-sub-f32-fused`, `numerics/unmarked-mul-through-rn-or-ftz-step-into-sub-f32`

## 3. Faulty, and judged faulty by another fault

PTX's kinds → the model's. No such program is judged clean.

- An exited thread never arrives (D-EX) (14): [race] → [hang]: `async/exit-issuer-pending-bulk-store-read-before-sibling-overwrite`, `async/exit-issuer-pending-cpasync-write-before-sibling-overwrite`, `collectives/barrier-cluster-exited-peer-cta-unblocks-without-order`, `collectives/dsmem-store-fence-release-cta-as-last-instruction-bar-sync-load-races`, `collectives/exited-thread-store-not-ordered-by-bar-sync`, `collectives/fence-acq-rel-then-exit-bar-sync-load-races`, `collectives/fence-acq-rel-then-exit-barrier-cluster-wait-load-races`, `collectives/fence-release-as-last-instruction-bar-sync-load-races`, `collectives/fence-release-then-exit-bar-sync-load-races`, `collectives/fence-sc-then-exit-same-warp-bar-sync-load-races`; [invalid, race] → [hang]: `collectives/fence-mbarrier-init-then-exit-bar-sync-arrive-races-init`; [undefined] → [hang]: `collectives/ldmatrix-exited-lane-hangs-2lane`, `collectives/mma-sync-exited-lane-hangs`, `tcgen05/exited-lane31-before-alloc-bad`
- The lanes of a warp must meet at one line (D-WARP) (11): [hang] → [undefined]: `collectives/bar-arrive-split-warp-different-barriers-hangs`, `collectives/barrier-sync-split-warp-different-barriers-hangs`, `collectives/redux-sync-add-u32-vs-s32-hangs`, `collectives/shfl-idx-against-shfl-bfly-mode-mismatch-hangs`, `collectives/vote-ballot-against-shfl-idx-family-mismatch-hangs`, `collectives/warp-credit-cannot-straddle-light-signal`, `collectives/warp-credit-cannot-straddle-reset`, `collectives/warp-family-mismatch-no-progress`; [race] → [undefined]: `memory/relay-cta-handoff-relaxed-arrive-dsmem-stale`, `memory/relay-cta-handoff-relaxed-arrive-dsmem-stale-twin-fence-acq-rel`, `queries/gate-relaxed-loop-none-then-load`
- No fault for an operation on an mbarrier its init does not precede (4): [invalid, race] → [hang, race]: `inherent/I16b-init-no-fence-peer-remote-arrive-bad`, `mbarrier/fence-mbarrier-init-other-warps-init-peer-arrive-bad`, `mbarrier/init-cluster-none-relaxed-peer-bulk-copy-complete-tx`, `mbarrier/init-cluster-none-relaxed-peer-remote-arrive`
- A race on a run that never completes is not reported: the checker hands over the hang alone, though the model has the race (`Tests/LaunchPrefix.lean`, `racing_prefix`) (3): [hang, race] → [hang]: `collectives/bar-sync-two-phases-then-race-before-hang-bad`, `collectives/race-on-stalling-branch-beside-bar-sync`, `launches/handoff-race-stalled`
- An aligned barrier part of a warp skips: the others wait (2): [undefined] → [hang]: `collectives/aligned-bar-sync-diverged-predicate-guard-bad`, `collectives/aligned-bar-sync-skipped-by-one-warp-undefined`
- D-SH: a source lane outside the mask faults (1): [race] → [undefined]: `collectives/shfl-idx-source-outside-mask-guards-racing-store`
- A folded loop's attempt on which its body has no result is an access outside its definition (`Op.defined`), not a thread without a step (1): [undefined] → [invalid]: `queries/poll-late-line-undefined-on-polled-value-bad`
- No step for a wait with no arrival before it (stuck at `cluWait`) (1): [hang] → [undefined]: `collectives/barrier-cluster-wait-without-arrive-hangs-bad`

## 4. Judged faulty, though the file names no fault

Stricter than PTX: the file says `clean`, or gives only an outcome. The model's fault in brackets.

- A warp's own grant or free against its own lanes' accesses (D-TL, D-ORD) (15): [race]: `async/peer-copy-cta-wait-mma-reads-tile`, `proxies/cpasync-mma-consumer-proxy-fence-cp-mbarrier-arrive-fills`, `proxies/cpasync-mma-consumer-proxy-fence-st-shared-fills`, `tcgen05/commit-empty-stage-acquire-wait-bulk-refill-not-read-by-mma`, `tcgen05/dealloc-after-mate-wait-st-warp-sync-no-before-fence`, `tcgen05/dealloc-after-wait-loop-not-before-answer`, `tcgen05/ld-after-commit-of-two-mmas-reads-first-mma`, `tcgen05/ld-wait-ld-fences-mbarrier-handback-later-st-not-read`, `tcgen05/mma-after-acquire-wait-loop-on-bulk-fill-after-fence-reads-fresh-operand`, `tcgen05/mma-composed-relaxed-arrive-ld`, `tcgen05/mma-composed-release-arrive-ld`, `tcgen05/st-wait-st-fences-mbarrier-other-warp-ld-reads-newer`, `tcgen05/st-wait-st-fences-named-barrier-ld-reads-newer`, `tcgen05/trisyn4-mma-after-bulk-fill-wait-after-fence-operand-clean`; [invalid, leftover, race]: `inherent/I12a-pipelined-st-then-ld-sees-store`
- Undefined behaviour reaches back to every outcome (D-UB) (7): [undefined]: `collectives/flag-behind-bar-warp-sync-chooses-next-barrier`, `collectives/load-buffering-into-barrier-sync-unset-count`, `memory/lb-relaxed-gpu-copy-dep-misaligned-shared-store-two-ctas`, `memory/lb-relaxed-gpu-guarded-stores-past-two-faults`, `memory/lb-relaxed-gpu-load-feeds-misaligned-load-then-store-two-ctas`, `memory/lb-relaxed-gpu-load-guards-store-of-unset-register-that-feeds-it`, `memory/lb-relaxed-gpu-or-one-dep-misaligned-shared-store-two-ctas`
- The lanes of a warp must meet at one line (D-WARP) (6): [undefined]: `collectives/barrier-cta-arrive-waits-for-own-warp`, `fences/cta-hop-barrier-then-fence-acq-rel-gpu-flag`, `mbarrier/mp-arrive-release-wait-acquire-cta`, `mbarrier/mp-arrive-release-wait-acquire-cta-float-line-in-loop`, `mbarrier/same-phase-bulk-after-remote-arrival`, `mbarrier/same-phase-cp-async-after-remote-arrival`
- A grant against another warp's use or free: the allocator's blocking orders nothing (4): [race]: `inherent/I15d-allocator-handoff-orders-completed-tmem-load`, `tcgen05/alloc-256-after-other-warp-free-of-512`, `tcgen05/alloc-two-warps-one-uses-other-regrants-unsynchronized`; [invalid]: `tcgen05/alloc-512-after-other-warp-free-of-512-clean`
- Thin air: no register dependency is followed (D-NTA) (4): [race]: `memory/lb-load-index-unchecked-scatter`, `memory/lb-weak-load-one-shot-nonzero-branch-gate`; [undefined]: `memory/lb-relaxed-gpu-copy-cycle-thin-air-value-reaches-trap`; [hang]: `memory/ticket-orders-each-draw-needed-by-the-next`
- A launch let start early: any call of a CTA may be its first, an ended launch orders nothing, and the start does not wait for the call or the end that lets it happen (D-PDL) (4): [race]: `launches/pdl-first-before-barrier`, `launches/pdl-no-call-plain`; [hang]: `launches/pdl-conditional-hang`, `launches/pdl-silent-cta-hang`
- A register never written, read (D82) (2): [undefined]: `collectives/shuffle-discard-undefined-source`, `memory/register-never-written-compared-then-masked`
- `.shared::cta` naming a peer's mbarrier is undefined (S:29457-29459), where PTX's example does it (1): [undefined]: `ptx-examples/mbarrier-try-wait-example-4-cluster-arrivals-cta0-wait`
- A copy against the MMA's C read: PTX's text against itself (the test's doubt); and the free (D-TL) (1): [race]: `ptx-examples/tcgen05-fence-example-cp-before-fence-relaxed-flag-after-fence-mma-reads-copy`
- A lane's meetings are counted over all masks, not mask by mask (1): [hang]: `collectives/shfl-group-then-whole-warp-sync-hangs`
- A query outside a retry loop orders nothing (D-Q1) (1): [race]: `queries/loop-token-entry-back-edge-probes-branch-past-retry-then-load-held`
- A tensor map's release does not reach its acquire across a `griddepcontrol.wait`: what the wait completes it makes visible through every proxy but the tensor map's, and nothing composes with it (`Exec.MadeVisible`, `Exec.AloneBefore`); PTX does not say how the two combine (S:28645-28647, S:7313-7316). The search was cut short, and the race is not replayed (1): [race]: `launches/handoff-map-early`
- A restricted fence's release does not cover its own thread's copy (D-RREL) (1): [race]: `proxies/restricted-proxy-release-own-thread-bulk-read-not-stale`
- A wait loop whose retry condition depends on where CTA 1's window starts is not recognized (1): [undefined]: `mbarrier/waitloop-shared-addr-cta1-false-undefined`
- An allocation is freed whole (D-TD) (1): [invalid, leak]: `tcgen05/dealloc-halves-of-one-allocation`
- An exited thread never arrives (D-EX) (1): [hang]: `collectives/bar-sync-count-released-by-exited-warp`
- Open corner: atomics that overlap only in part (1): [race]: `memory/mixed-size-atomic-lost-update`
- Open corner: the grant's address store may precede the grant (1): [hang, invalid, race]: `tcgen05/alloc-address-store-before-grant-never-read`
- The after-fence asked before a thread's own first MMA (D-ORD) (1): [race]: `tcgen05/alloc-then-own-mma-no-after-fence`

## 5. A forbidden outcome admitted

The model allows a run that PTX forbids, and so certifies less. On faults it agrees with the file.

- A query outside a retry loop orders nothing (D-Q1) (8): `queries/effects-branch-distinct-source-own-bulk-copy`, `queries/effects-branch-over-other-barrier-wait-own-bulk-copy`, `queries/effects-dead-predicated-load-empty-wait-own-bulk-copy-compiler-bug`, `queries/effects-equal-arm-branch-own-bulk-copy`, `queries/effects-per-key-two-bulk-copies-predicated-split`, `queries/effects-predicated-other-arrive-before-own-bulk-copy`, `queries/holds-relaxed-query-empty-bulk-wait-group-own-bulk-copy-compiler-bug`, `queries/one-shot-query-proxy-fence-own-later-bulk-copy-compiler-bug`
- Thin air: no register dependency is followed (D-NTA) (3): `memory/lb-relaxed-gpu-copy-cycle-outcome-value-named-only-by-reads`, `memory/manual-lb-data-deps`, `ptx-examples/memory-lb-deps-no-thin-air`
- Contents nobody wrote differ at each read (D-LO) (2): `admission/initial-byte-constant`, `ptx-examples/memory-init-unwritten-byte-unknown-constant`
- A launch let start early does not wait for the call or the end that lets it happen (D-PDL) (2): `launches/pdl-no-call-looks-forward`, `launches/pdl-silent-cta`
- A one-shot `test_wait` orders nothing (D-Q1) (1): `ptx-examples/memory-release-acquire-mbarrier-arrive-release-test-wait-acquire`
- Open corner: the grant's address store may precede the grant (1): `tcgen05/alloc-blocked-later-weak-store-unblocks-deadlock`
- The weak stores of a line that waits may precede its wait (1): `collectives/stmatrix-weak-store-overtakes-own-warp-sync-deadlock`
