import Tests.Defects

/-!
# The restricted fences decided on programs

PTX restricts a fence's effect to a class of operations: `.sync_restrict::shared::cta` is a release for operations on
`.shared::cta` objects, `.sync_restrict::shared::cluster` an acquire for those on `.shared::cluster` objects
(S:27046–27054), and `fence.proxy.async::generic`'s release and acquire forms are such fences whose "release sequence
… synchronizes with an acquire sequence that contains a .acquire proxy fence" (S:27104–27106). The model reads the
release as carrying an operation of its class that reaches it to what it synchronizes with (`Exec.Carries`), the
pair of proxy fences as crossing from the generic to the async proxy (`Exec.ProxyFence`), and the
acquire as acquiring its class's operations from any release that synchronizes with it (D-RACQ; `Tests/StAsync.lean`).

Each theorem is the line `evtchk` prints for the file at its defaults (`Defects.report`: 400 steps a thread, 64
programs, the search stopping where the mark is decided), as `TcSync.lean`'s are. The first three files share PTX's
CLC hand-back with a bulk refill in a two-CTA cluster (T815's shape): rank 1 reads its tile, then releases and arrives
`.relaxed.cluster` on rank 0's mbarrier; rank 0 waits in a `.relaxed.cluster` retry loop, then refills the tile.

* **Clean**, the read never overtaken: with PTX's restricted proxy release and acquire (`pair_clean`, T815), and with
  the read in a second warp that meets the releasing warp at `bar.sync` (`cumulative_clean`, T816: the release is
  cumulative); and a `cp.async` write completed by `cp.async.wait_all` before the pair, which a bulk copy after the
  acquire reads (`completed_copy_clean`: the release releases an operation through its completion).
* **Bad**, each a wrong reading it separates: the restricted thread release `fence.release.sync_restrict::shared::cta`
  instead of the proxy release (`thread_release_races`: a restricted release crossing proxies), and the proxy release
  alone before an ordinary `barrier.sync` hand-back (`ring_reader_races`: a lone uni-directional proxy fence composing
  with any synchronization).
* **A chain asks at every link** (`Exec.Carries`): a store passes two restricted releases (`two_releases_clean`) or two
  restricted acquires (`two_acquires_clean`), and a restricted release after the proxy fence that crossed it
  (`fence_then_release_clean`); a store outside the second release's class does not, in another CTA's memory
  (`other_cta_races`) or in global memory past the proxy fence (`fence_then_release_global_races`). A ring of
  restricted fences around an operation of their class is admitted, as no step of it carries every operation
  (`Exec.BaseAcyclic`: `ring_admitted`), and so are two racing stores that only it guards (`ring_guards_race`).
* **The acquire alone** (`acquire_alone_stale`): after `fence.acquire.sync_restrict::shared::cluster.cluster` a global
  reload reads stale and races (T836), which a reading of it as a plain acquire would order.
-/

namespace Lachesis.Tests.SyncRestrict

open Lachesis.Defects (report)

def pair : String :=
  include_str "../../litmus/proxies/remote-restricted-proxy-release-relaxed-arrive-refill-held.litmus"
def cumulative : String :=
  include_str "../../litmus/proxies/restricted-proxy-release-cumulative-through-bar-sync-refill-held.litmus"
def threadRelease : String :=
  include_str "../../litmus/proxies/remote-restricted-thread-release-relaxed-arrive-refill-held.litmus"
def ringReader : String :=
  include_str "../../litmus/proxies/ring-reader-restricted-proxy-release-bar-sync-holds-reads.litmus"
def acquireAlone : String :=
  include_str "../../litmus/fences/restricted-acquire-cluster-anchor-then-global-reload-stale.litmus"

/-- A non-bulk `cp.async`'s write, completed by `cp.async.wait_all`, then the pair, then a bulk copy reading the
staged bytes: the release releases the completed write (`Exec.BaseCause`, through its completion). -/
def completedCopy : String :=
  "name cp-async-completed-then-restricted-pair\n" ++
  "expect forbidden\n" ++
  "program clean\n" ++
  "block 2\n" ++
  "decl .global .align 16 .u32 src[4] = {1, 1, 1, 1};\n" ++
  "decl .global .align 16 .u32 dst[4];\n" ++
  "decl .global .u32 f;\n" ++
  "local .shared .align 16 .b8 stage[16];\n" ++
  "thread 0 0\n" ++
  "  cp.async.cg.shared.global [stage], [src], 16;\n" ++
  "  cp.async.wait_all;\n" ++
  "  fence.proxy.async::generic.release.sync_restrict::shared::cta.cluster;\n" ++
  "  st.relaxed.cta.global.u32 [f], 1;\n" ++
  "thread 0 1\n" ++
  "  L:\n" ++
  "  ld.relaxed.cta.global.u32 %r0, [f];\n" ++
  "  setp.eq.u32 %p0, %r0, 0;\n" ++
  "  @%p0 bra L;\n" ++
  "  fence.proxy.async::generic.acquire.sync_restrict::shared::cluster.cluster;\n" ++
  "  cp.async.bulk.global.shared::cta.bulk_group [dst], [stage], 16;\n" ++
  "  cp.async.bulk.commit_group;\n" ++
  "  cp.async.bulk.wait_group 0;\n" ++
  "final dst = 0\n"

theorem pair_clean : report false 400 64 pair =
    some ("PASS", "clean, outcome forbidden") := by native_decide

theorem cumulative_clean : report false 400 64 cumulative =
    some ("PASS", "clean, outcome forbidden") := by native_decide

theorem thread_release_races : report false 400 64 threadRelease =
    some ("PASS", "bad [race], outcome not found, search stopped at the witness (a racy read's bytes from two writes not tried)") := by
  native_decide

theorem ring_reader_races : report false 400 64 ringReader =
    some ("PASS", "bad [race], outcome not found, search stopped at the witness (a racy read's bytes from two writes not tried)") := by
  native_decide

theorem acquire_alone_stale : report false 400 64 acquireAlone =
    some ("PASS", "bad [race], outcome admitted, search stopped at the witness") := by native_decide

theorem completed_copy_clean : report false 400 64 completedCopy =
    some ("PASS", "clean, outcome forbidden") := by native_decide

theorem two_releases_clean : report false 400 64
    (include_str "../../litmus/fences/two-restricted-releases-relay-shared-store-not-overwritten.litmus") =
    some ("PASS", "clean, outcome forbidden") := by native_decide

theorem two_acquires_clean : report false 400 64
    (include_str "../../litmus/fences/two-restricted-acquires-relay-shared-store-not-overwritten.litmus") =
    some ("PASS", "clean, outcome forbidden") := by native_decide

theorem other_cta_races : report false 400 64
    (include_str "../../litmus/fences/restricted-release-relay-of-other-cta-store-races.litmus") =
    some ("PASS", "bad [race], outcome admitted, search stopped at the witness") := by native_decide

theorem fence_then_release_clean : report false 400 64
    (include_str "../../litmus/proxies/fence-proxy-async-then-restricted-release-peer-bulk-read-not-stale.litmus") =
    some ("PASS", "clean, outcome forbidden") := by native_decide

theorem fence_then_release_global_races : report false 400 64
    (include_str "../../litmus/proxies/fence-proxy-async-then-restricted-release-global-store-peer-bulk-read-races.litmus") =
    some ("PASS", "bad [race], outcome not found, search stopped at the witness (a racy read's bytes from two writes not tried)") := by
  native_decide

theorem ring_admitted : report false 400 64
    (include_str "../../litmus/fences/restricted-fences-ring-around-shared-load.litmus") =
    some ("PASS", "no fault found, outcome admitted, search stopped at the witness") := by native_decide

theorem ring_guards_race : report false 400 64
    (include_str "../../litmus/fences/restricted-fences-ring-guards-racing-stores.litmus") =
    some ("PASS", "bad [race], outcome admitted, search stopped at the witness") := by native_decide

end Lachesis.Tests.SyncRestrict
