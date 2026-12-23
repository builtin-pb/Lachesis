import Tools.Runner
import Tools.Cert
import Tests.Rows

/-!
# pattern clauses and proxy-fence windows decided on the thread step and the checker on events

programs of `RelPat.lean` (the three pattern clauses `Exec.RelPattern` and `Exec.AcqPattern` gained, S:7147–7202;
why each verdict is the right one is there) and the rows of `RelWarp.lean`'s last theorem (the window a proxy fence
names, S:27100–27102), each decided with verdict (choice 7: no change of meaning). Never lands.

* **S:7153**, a release operation on M followed by a strong write on M in program order: newly ordered, the acquire
  poll that reads the relaxed store after the release store (`rel_ordered`); near misses, the release store on another
  word (`rel_other_location`), the relaxed store before the release store (`rel_reversed`), the release store at
  `.cta` with the poll in another CTA (`rel_cta_end`).
* **S:7180**, a strong read on M followed by an acquire operation on M in program order: newly ordered, a relaxed poll
  that reads the release, then an acquire load of the flag that reads the reader's own later store (`acq_ordered`),
  and with an `atom.acquire` exchange ending it (`acq_atom`); near misses, the acquire load of another word
  (`acq_other_location`), the acquire load before the poll (`acq_reversed`), the acquire load at `.cta` with the
  release in another CTA (`acq_cta_end`).
* **S:7188**, an asynchronous operation's strong read whose completion the thread observes, then an acquire fence:
  hand-built rows through a completion signal and an acquiring or relaxed wait (`obsRows`), and through a
  `wait_group` that reports the read (`groupRows`). Only their premises are decided here (`rows_premises`).
  `Rows.lean` explains why the bulk copy's weak read of `m` leaves the outcome admitted (`Exec.AcqPattern`).
* **The read an acquire pattern rests on** is a read operation (`Op.readOp`): a relaxed arrive, sink or token,
  heads none (`arrive_sink_races`, `arrive_token_races`), nor a counted barrier's arrival (`count_arrive_races`);
  `atom.relaxed` then `fence.acquire` heads one, `red` does not (`atom_heads`, `red_heads_not`); among
  mbarrier queries only a retry loop's wait heads one, not a one-shot query before `fence.acquire`
  (`oneshot_fence_races`, D-Q1).
* **The window a proxy fence names** (`triwarp1_decided`): `fence.proxy.async.shared::cta` leaves a peer CTA's store
  racing the peer's bulk copy (S:27100–27102, S:3283–3288) while covering the thread's own; `.shared::cluster` and no
  state space order the peer's; `.global` does not. A fence run in another cluster covers no byte of a CTA's shared
  memory, whatever window it names (`fence_place_decided`, S:3279–3288).
* **The Fence-SC order** (`sc_gpu_forbidden`, `sc_cta_admitted`, `sc_vs_acq_rel_admitted`): `fence.sc`s that are
  morally strong synchronize in its order (S:7261–7271), others and `fence.acq_rel` do not.
* **A bulk copy's completion fences its own accesses** (`bulk_fence_decided`, `Exec.Surfaces`, S:20841–20843): observed
  by `wait_group`, it orders the copy's write before a later `cp.async` reading it, through that operation's issue
  (S:7229–7230); without the wait, or for a generic store and an unrelated copy's completion, the accesses race.
* **A unit's access to shared memory is performed where its bytes lie** (`peer_copy_cta_wait` and nine more,
  `Exec.ctaOf`): a peer's bulk copy reaches a `.cta` waiter on its barrier; the issuer's earlier work, a bare
  remote arrive and the peer's lifetime stay as they were. **A wait observes an object's history back to each step
  morally strong with it** (`remote_cta_arrive_rel_fence`, `same_phase_release` and four more, `Exec.Obs`): a
  release fence lends no scope to a remote `.cta` arrive after it, an arrival in between hides no release whose scope
  covers the waiter, and ordinary memory keeps PTX's per-hop rule.
* **Base causality is an order** (`order_decided`, `Exec.BaseAcyclic`): `relay2`, a cycle through two bulk
  copies' completions closed by an acquire load that does not block, is forbidden; its other outcome is admitted.
* **Causality's observation arm passes through every read** (`oneshot_query_orders` and five more, `Exec.Cause`,
  S:7362–7366).
* **No fence makes a `cp.async.mbarrier.arrive`'s signal a release side** (`cp_arrive_fence_races` and three more,
  `Exec.RelPattern`, S:7237–7240).

The litmus programs are decided as `Defects.lean`'s are (`Runner.summary`: `Runner.verdictOf`, the search on the new
thread step, each execution judged by the checker on events under the premises `verdictOf` checks); the strings are
the litmus files' texts. The rows are decided by `Rows.Row.ok` on their numbered programs, whose premises (`Prog.wf`,
`srcOk`, `unitOk`, `blkOk`, the ones `verdictOf` checks, and no refusal) are decided too (`rows_premises`). `forbids`
and a missing fault mean none found by the bounded search.
-/

namespace Lachesis.Pat

open Lachesis.Runner Lachesis.Rows

/-! ## S:7153 and S:7180, through the front end -/

/-- `litmus/memory/pattern-release-then-relaxed-store-same-flag-carries.litmus`. -/
def relOrdered : String :=
  "name A release store followed by a relaxed store to the same flag is one release pattern: the acquire poll that reads the relaxed store synchronizes with the release, and the data load after it reads the data store\nrecords PTX S:7147-7155 (a release operation on M followed by a strong write on M in program order is a release pattern; its example st.release [M]; st.relaxed [M]), S:7171-7172 (it orders what precedes its first instruction), S:7176-7178 (an acquire operation is an acquire pattern), S:7265-7280 (synchronizes with: a write in the release pattern observed by a read in the acquire pattern), S:7116-7119 (data race), S:7576-7577 (Causality)\nstatus PTX (S:7153)\nnote a check, for the clause S:7153. The poll exits only on the relaxed store's 2, so the release pattern's write the acquire observes is the relaxed store, never the release store itself: without S:7153 nothing synchronizes and the data load races. Its near miss is memory/pattern-release-other-location-then-relaxed-store-races (the release on another word, no pattern).\nexpect forbidden\nprogram clean\nnote Program clean (PTX): every flag access is strong at .gpu in one GPU (S:7099-7108); in every finished run the poll reads 2, so thread 0's release pattern synchronizes with the poll's acquire and the weak data accesses are ordered (S:7265-7280, S:7327-7348).\ngrid 2\ndecl .global .u32 data;\ndecl .global .u32 flag;\nthread 0 0\n  st.global.u32 [data], 1;\n  st.release.gpu.global.u32 [flag], 1;\n  st.relaxed.gpu.global.u32 [flag], 2;\nthread 1 0\n  LP:\n  ld.acquire.gpu.global.u32 %r1, [flag];\n  setp.ne.u32 %p1, %r1, 2;\n  @%p1 bra LP;\n  ld.global.u32 %r2, [data];\nreads 1 2 0\n"

/-- `litmus/memory/pattern-release-other-location-then-relaxed-store-races.litmus`. -/
def relOtherLoc : String :=
  "name A release store to another word, then a relaxed store to the flag, is no release pattern on the flag: the acquire poll that reads the relaxed store synchronizes with nothing, and the data load races with the data store\nrecords PTX S:7147-7155 (a release operation on M followed by a strong write on M: both on M), S:7265-7280, S:7116-7119 (data race)\nstatus PTX (S:7153)\nnote a check, the near miss of memory/pattern-release-then-relaxed-store-same-flag-carries: the release store names another word. The wrong reading it separates: a release operation followed by a strong write on any location is a release pattern.\nexpect bad\nnote Program bad (PTX): the flag's relaxed store heads no release pattern (no release operation or fence before it on the flag), so nothing orders thread 0's weak data store before thread 1's weak data load; they conflict and are not morally strong (S:7116-7119).\ngrid 2\ndecl .global .u32 data;\ndecl .global .u32 other;\ndecl .global .u32 flag;\nthread 0 0\n  st.global.u32 [data], 1;\n  st.release.gpu.global.u32 [other], 1;\n  st.relaxed.gpu.global.u32 [flag], 2;\nthread 1 0\n  LP:\n  ld.acquire.gpu.global.u32 %r1, [flag];\n  setp.ne.u32 %p1, %r1, 2;\n  @%p1 bra LP;\n  ld.global.u32 %r2, [data];\nreads 1 2 0\n"

/-- `litmus/memory/pattern-relaxed-poll-then-acquire-load-same-flag-carries.litmus`. -/
def acqOrdered : String :=
  "name A relaxed poll of the flag followed by an acquire load of the same flag is one acquire pattern: the poll reads the release, so the data load after the acquire load reads the data store, though the acquire load itself reads the reader's own later store\nrecords PTX S:7174-7182 (a strong read on M followed by an acquire operation on M in program order is an acquire pattern; its example ld.relaxed [M]; ld.acquire [M]), S:7196-7197 (it orders what follows its last instruction), S:7149-7151 (a release operation is a release pattern), S:7265-7280 (synchronizes with), S:7116-7119 (data race), S:7576-7577 (Causality)\nstatus PTX (S:7180)\nnote a check, for the clause S:7180. Thread 1 overwrites the flag with 2 after its poll, so its acquire load reads its own 2 (coherence, S:7404-7408), a write no release pattern holds: without S:7180 nothing synchronizes and the data load races. Its near miss is memory/pattern-relaxed-poll-then-acquire-other-location-races (the acquire load of another word).\nexpect forbidden\nprogram clean\nnote Program clean (PTX): every flag access is strong at .gpu in one GPU (S:7099-7108); in every finished run the poll reads thread 0's release store, so thread 0's release pattern synchronizes with the acquire load ending thread 1's pattern, which orders the data load (S:7265-7280, S:7327-7348).\ngrid 2\ndecl .global .u32 data;\ndecl .global .u32 flag;\nthread 0 0\n  st.global.u32 [data], 1;\n  st.release.gpu.global.u32 [flag], 1;\nthread 1 0\n  LP:\n  ld.relaxed.gpu.global.u32 %r1, [flag];\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra LP;\n  st.relaxed.gpu.global.u32 [flag], 2;\n  ld.acquire.gpu.global.u32 %r2, [flag];\n  ld.global.u32 %r3, [data];\nreads 1 1 2 0\n"

/-- `litmus/memory/pattern-relaxed-poll-then-acquire-other-location-races.litmus`. -/
def acqOtherLoc : String :=
  "name A relaxed poll of the flag followed by an acquire load of another word is no acquire pattern on the flag: the data load races with the data store\nrecords PTX S:7174-7182 (a strong read on M followed by an acquire operation on M: both on M), S:7265-7280, S:7116-7119 (data race)\nstatus PTX (S:7180)\nnote a check, the near miss of memory/pattern-relaxed-poll-then-acquire-load-same-flag-carries: the acquire load names another word. The wrong reading it separates: a strong read followed by an acquire operation on any location is an acquire pattern.\nexpect bad\nnote Program bad (PTX): the relaxed poll ends no acquire pattern (no acquire operation on the flag or acquire fence after it), so nothing orders thread 0's weak data store before thread 1's weak data load; they conflict and are not morally strong (S:7116-7119).\ngrid 2\ndecl .global .u32 data;\ndecl .global .u32 other;\ndecl .global .u32 flag;\nthread 0 0\n  st.global.u32 [data], 1;\n  st.release.gpu.global.u32 [flag], 1;\nthread 1 0\n  LP:\n  ld.relaxed.gpu.global.u32 %r1, [flag];\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra LP;\n  ld.acquire.gpu.global.u32 %r2, [other];\n  ld.global.u32 %r3, [data];\nreads 1 1 0 0\n"

def relReversed : String :=
  "name The relaxed store to the flag precedes the release store: no release pattern holds the relaxed store, so the acquire poll that exits on it synchronizes with nothing\nstatus PTX (S:7153: the strong write follows the release operation)\nexpect bad\ngrid 2\ndecl .global .u32 data;\ndecl .global .u32 flag;\nthread 0 0\n  st.global.u32 [data], 1;\n  st.relaxed.gpu.global.u32 [flag], 2;\n  st.release.gpu.global.u32 [flag], 1;\nthread 1 0\n  LP:\n  ld.acquire.gpu.global.u32 %r1, [flag];\n  setp.eq.u32 %p1, %r1, 0;\n  @%p1 bra LP;\n  ld.global.u32 %r2, [data];\nreads 1 2 0\n"

def acqReversed : String :=
  "name The acquire load of the flag precedes the relaxed poll: where it reads 0, no acquire pattern follows the poll's read of the release, and the data load races\nstatus PTX (S:7180: the acquire operation follows the strong read)\nexpect bad\ngrid 2\ndecl .global .u32 data;\ndecl .global .u32 flag;\nthread 0 0\n  st.global.u32 [data], 1;\n  st.release.gpu.global.u32 [flag], 1;\nthread 1 0\n  ld.acquire.gpu.global.u32 %r1, [flag];\n  LP:\n  ld.relaxed.gpu.global.u32 %r2, [flag];\n  setp.ne.u32 %p1, %r2, 1;\n  @%p1 bra LP;\n  ld.global.u32 %r3, [data];\nreads 1 0 1 0\n"

/-- Fresh check's probes (helper): moral strength judged on the pattern's ends, and an `atom.acquire`
ending S:7180's pattern. -/
def relCtaEnd : String :=
  "name S:7153 probe: the release store is .cta, the later relaxed store .gpu, the acquire poll in another CTA: the first operation of the release pattern is not morally strong with the poll, so nothing synchronizes and the data load races\nstatus PTX (S:7153, S:7265-7280: the first operation in X and the last in Y morally strong)\nexpect bad\ngrid 2\ndecl .global .u32 data;\ndecl .global .u32 flag;\nthread 0 0\n  st.global.u32 [data], 1;\n  st.release.cta.global.u32 [flag], 1;\n  st.relaxed.gpu.global.u32 [flag], 2;\nthread 1 0\n  LP:\n  ld.acquire.gpu.global.u32 %r1, [flag];\n  setp.ne.u32 %p1, %r1, 2;\n  @%p1 bra LP;\n  ld.global.u32 %r2, [data];\nreads 1 2 0\n"

def acqCtaEnd : String :=
  "name S:7180 probe: the relaxed poll is .gpu, the acquire load of the flag .cta, the release store in another CTA: the last operation of the acquire pattern is not morally strong with the release, so nothing synchronizes and the data load races\nstatus PTX (S:7180, S:7265-7280)\nexpect bad\ngrid 2\ndecl .global .u32 data;\ndecl .global .u32 flag;\nthread 0 0\n  st.global.u32 [data], 1;\n  st.release.gpu.global.u32 [flag], 1;\nthread 1 0\n  LP:\n  ld.relaxed.gpu.global.u32 %r1, [flag];\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra LP;\n  st.relaxed.gpu.global.u32 [flag], 2;\n  ld.acquire.cta.global.u32 %r2, [flag];\n  ld.global.u32 %r3, [data];\nreads 1 1 2 0\n"

def acqAtom : String :=
  "name S:7180 probe: the acquire operation ending the pattern is an atom.acquire exchange on the flag (an acquire operation, not a load)\nstatus PTX (S:7180, S:7176: atom.acquire is an acquire operation)\nexpect forbidden\nprogram clean\ngrid 2\ndecl .global .u32 data;\ndecl .global .u32 flag;\nthread 0 0\n  st.global.u32 [data], 1;\n  st.release.gpu.global.u32 [flag], 1;\nthread 1 0\n  LP:\n  ld.relaxed.gpu.global.u32 %r1, [flag];\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra LP;\n  st.relaxed.gpu.global.u32 [flag], 2;\n  atom.acquire.gpu.global.exch.b32 %r2, [flag], 3;\n  ld.global.u32 %r3, [data];\nreads 1 1 2 0\n"

theorem rel_ordered : summary relOrdered = some ([], false) := by native_decide
theorem rel_other_location : summary relOtherLoc = some (["race"], true) := by native_decide
theorem rel_reversed : summary relReversed = some (["race"], true) := by native_decide
theorem acq_ordered : summary acqOrdered = some ([], false) := by native_decide
theorem acq_other_location : summary acqOtherLoc = some (["race"], true) := by native_decide
theorem acq_reversed : summary acqReversed = some (["race"], true) := by native_decide
theorem rel_cta_end : summary relCtaEnd = some (["race"], true) := by native_decide
theorem acq_cta_end : summary acqCtaEnd = some (["race"], true) := by native_decide
theorem acq_atom : summary acqAtom = some ([], false) := by native_decide

/-! ## The read an acquire pattern rests on is a read operation (`Op.readOp`, S:6905–6908)

Both sides of the rule: a relaxed `mbarrier.arrive`, with a sink or a token, heads no pattern, so the relayed data load
races (`arrive_sink_races`, `arrive_token_races`: the two litmus files' texts; their stall searches stay open, so the
race found in an admitted run is what is decided, `found`); `atom.relaxed` then `fence.acquire`, S:7186's own example,
heads one (`atom_heads`), and `red` in its place does not (`red_heads_not`, S:7199–7202). Each wrong reading fails one:
every read-modify-write a read operation (the arrives turn clean), one returning a value (the token arrive turns
clean), none (the stale load after the `atom` turns admitted), `red` among them (the stale load after `red` turns
forbidden). A CTA barrier's arrival, whose second must read the peer's, is a weak object step (`Step.barEvs`) and heads
no pattern under any of them (`count_arrive_races`). An mbarrier query heads one only as a retry loop's wait: a one-shot
relaxed `test_wait`, then `fence.acquire`, leaves the load after it racing on the run where it answers true
(`oneshot_fence_races`, D-Q1, T481, T513, T514). A relaxed retry loop in its place heads a pattern as a strong read
(S:7184–7186, T1578), and the stale load is forbidden (`loop_fence_orders`, also `reinit_pattern_orders`). With no
such gate the one-shot program turns clean. -/

def arriveSink : String :=
  "name A relaxed mbarrier arrive with sink destination, then fence.acquire, is no acquire pattern: the arriver learns of the released phase only through a relayed relaxed flag, so its weak data load races with the releaser's weak data store\nrecords PTX S:6905-6908 (read operations are ld and atom, not red; mbarrier.arrive is none), S:7174-7194 (acquire patterns rest on a strong read, or on an observed completion), S:29480-29494 (mbarrier.arrive returns an opaque state or nothing with `_`; .relaxed \"does not provide any memory ordering semantics\"), S:29935-29954 (only an .acquire query forms a pattern), S:7147-7170, S:7265-7280, S:7116-7119 (data race)\nstatus PTX\nnote a check, claim 1. Thread 0 stores the data and arrives with release on a count-1 barrier, completing phase 0. Thread 2 polls phase 0 with a relaxed try_wait loop, then stores a relaxed flag; it has no fence, so it heads no pattern under any reading of S:7184. Thread 1 polls the flag (relaxed), arrives with .relaxed and sink `_` in phase 1 (legal: a true wait of phase 0 precedes it, S:28897-28899), then runs fence.acquire.cta and loads the data. Thread 1's only acquire pattern is its flag poll then the fence (S:7184), which no release pattern on the flag meets: thread 2's store is relaxed with no release fence before it. The arrive is no read operation (S:6905-6908) and returns nothing here, so it heads no pattern.\nnote Program bad (PTX): nothing in causality order (S:7327-7366) orders thread 0's weak data store before thread 1's weak data load; they conflict and are not morally strong (S:7097-7108, S:7116-7119). Heads let the relaxed arrive head an acquire pattern: the arrive must read thread 0's arrive (thread 2's true wait reads it, and execution precedence puts thread 1's arrive after that wait), so thread 0's release synchronizes with thread 1's fence and the model certifies the program clean.\nnote Reading: PTX's text points both ways on whether an arrive is a strong read: S:7151 makes mbarrier.arrive.release [M] a release operation on M, S:7176 makes a query an acquire operation though Table 20 (S:6905-6908) omits it, and S:7186 lets atom.relaxed [M]; fence.acquire head a pattern. With sink `_` the arrive returns nothing, as a red returns nothing, and S:7199-7202 excludes red's read by name for that reason; as compiled for the B300 a sink arrive is a reduction too, SYNCS.ARRIVE.TRANS64.RED (a remote relaxed arrive, hardware/index/compiler.md:46; a local expect_tx, query-loops.md:17; this local relaxed arrive's SASS is not recorded). The expectation takes that reading; it is the stricter one (the model certifies the program clean only under the other).\nnote Lachesis/Tests/Pat.lean's copy: the three lanes share one body, its barrier.sync one line, branching on %tid.x after it (D-WARP: a warp meets at one line).\nexpect bad\nblock 3\ndecl .global .u32 data;\ndecl .global .u32 flag;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  B:\n  mov.u32 %r9, %tid.x;\n  setp.eq.u32 %p0, %r9, 0;\n  setp.eq.u32 %p3, %r9, 1;\n  setp.eq.u32 %p4, %r9, 2;\n  @%p0 mbarrier.init.shared::cta.b64 [bar], 1;\n  barrier.sync 0;\n  @%p3 bra T1;\n  @%p4 bra T2;\n  st.global.u32 [data], 1;\n  mbarrier.arrive.release.cta.shared::cta.b64 _, [bar];\n  exit;\n  T1:\n  LF:\n  ld.relaxed.cta.global.u32 %r1, [flag];\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra LF;\n  mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [bar];\n  fence.acquire.cta;\n  ld.global.u32 %r0, [data];\n  exit;\n  T2:\n  LW:\n  mbarrier.try_wait.parity.relaxed.cta.shared::cta.b64 %p2, [bar], 0;\n  @!%p2 bra LW;\n  st.relaxed.cta.global.u32 [flag], 1;\nthread 0 1\n  bra B;\nthread 0 2\n  bra B;\n"

def arriveToken : String :=
  "name A relaxed mbarrier arrive returning its state into a register, then fence.acquire, is no acquire pattern: the arriver learns of the released phase only through a relayed relaxed flag, so its weak data load races with the releaser's weak data store\nrecords PTX S:6905-6908 (read operations are ld and atom, not red; mbarrier.arrive is none), S:7174-7194 (acquire patterns rest on a strong read, or on an observed completion), S:29480-29494 (mbarrier.arrive returns an opaque state or nothing with `_`; .relaxed \"does not provide any memory ordering semantics\"), S:29935-29954 (only an .acquire query forms a pattern), S:7147-7170, S:7265-7280, S:7116-7119 (data race)\nstatus PTX (reading: a read operation is ld or atom, S:6905-6908, and a .relaxed arrive \"does not provide any memory ordering semantics\", S:29493-29494; the text points both ways on an arrive returning its state, see the Reading note)\nnote a check, claim 1. Thread 0 stores the data and arrives with release on a count-1 barrier, completing phase 0. Thread 2 polls phase 0 with a relaxed try_wait loop, then stores a relaxed flag; it has no fence, so it heads no pattern under any reading of S:7184. Thread 1 polls the flag (relaxed), arrives with .relaxed in phase 1, its opaque state into %rd0 (legal: a true wait of phase 0 precedes it, S:28897-28899), then runs fence.acquire.cta and loads the data. Thread 1's only acquire pattern is its flag poll then the fence (S:7184), which no release pattern on the flag meets: thread 2's store is relaxed with no release fence before it. The arrive is no read operation (S:6905-6908); its returned state is opaque (S:29480-29483) and nothing reads it. Twin of pattern-relaxed-arrive-sink-then-fence-acquire-relay-races, which discards the state.\nnote Program bad (PTX): nothing in causality order (S:7327-7366) orders thread 0's weak data store before thread 1's weak data load; they conflict and are not morally strong (S:7097-7108, S:7116-7119). Heads let the relaxed arrive head an acquire pattern: the arrive must read thread 0's arrive (thread 2's true wait reads it, and execution precedence puts thread 1's arrive after that wait), so thread 0's release synchronizes with thread 1's fence and the model certifies the program clean.\nnote Reading: PTX's text points both ways here: S:7151 makes mbarrier.arrive.release [M] a release operation on M, S:7176 makes a query an acquire operation though Table 20 (S:6905-6908) omits it, and S:7186 lets atom.relaxed [M]; fence.acquire head a pattern, which an arrive returning its state resembles. The expectation takes the stricter reading (a read operation is ld or atom, S:6905-6908; a relaxed arrive \"does not provide any memory ordering semantics\", S:29493-29494), chosen for soundness, not settled by the text; its sink twin rests on S:7199-7202 as well.\nnote Lachesis/Tests/Pat.lean's copy: the three lanes share one body, its barrier.sync one line, branching on %tid.x after it (D-WARP: a warp meets at one line).\nexpect bad\nblock 3\ndecl .global .u32 data;\ndecl .global .u32 flag;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  B:\n  mov.u32 %r9, %tid.x;\n  setp.eq.u32 %p0, %r9, 0;\n  setp.eq.u32 %p3, %r9, 1;\n  setp.eq.u32 %p4, %r9, 2;\n  @%p0 mbarrier.init.shared::cta.b64 [bar], 1;\n  barrier.sync 0;\n  @%p3 bra T1;\n  @%p4 bra T2;\n  st.global.u32 [data], 1;\n  mbarrier.arrive.release.cta.shared::cta.b64 _, [bar];\n  exit;\n  T1:\n  LF:\n  ld.relaxed.cta.global.u32 %r1, [flag];\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra LF;\n  mbarrier.arrive.relaxed.cta.shared::cta.b64 %rd0, [bar];\n  fence.acquire.cta;\n  ld.global.u32 %r0, [data];\n  exit;\n  T2:\n  LW:\n  mbarrier.try_wait.parity.relaxed.cta.shared::cta.b64 %p2, [bar], 0;\n  @!%p2 bra LW;\n  st.relaxed.cta.global.u32 [flag], 1;\nthread 0 1\n  bra B;\nthread 0 2\n  bra B;\n"

def atomHeads : String :=
  "name S:7186's own example: atom.relaxed on the flag, then fence.acquire.gpu, is an acquire pattern; where the atom reads the peer's release, the later load reads the data\nstatus PTX (S:7184-7186, S:6905-6908: atom is a read operation)\nexpect forbidden\nprogram clean\ngrid 2\ndecl .global .u32 data;\ndecl .global .u32 flag;\nthread 0 0\n  st.relaxed.gpu.global.u32 [data], 1;\n  st.release.gpu.global.u32 [flag], 1;\nthread 1 0\n  atom.relaxed.gpu.global.add.u32 %r1, [flag], 1;\n  fence.acquire.gpu;\n  ld.relaxed.gpu.global.u32 %r2, [data];\nreads 1 1 0\n"

def redHeadsNot : String :=
  "name red.relaxed on the flag, then fence.acquire.gpu, is no acquire pattern (S:7199-7202): the later load may read stale data\nstatus PTX (S:7184-7186, S:6905-6908: atom is a read operation)\nexpect allowed\nprogram clean\ngrid 2\ndecl .global .u32 data;\ndecl .global .u32 flag;\nthread 0 0\n  st.relaxed.gpu.global.u32 [data], 1;\n  st.release.gpu.global.u32 [flag], 1;\nthread 1 0\n  red.relaxed.gpu.global.add.u32 [flag], 1;\n  fence.acquire.gpu;\n  ld.relaxed.gpu.global.u32 %r2, [data];\nreads 1 1 0\n"

def countArrive : String :=
  "name A counted barrier arrival that must read the peer's arrival, then fence.acquire, is no acquire pattern: bar.arrive is only a source of barrier synchronization, so the weak load races with the peer's weak store\nrecords PTX S:7273-7276 (bar.arrive's arrival is a source of synchronization with a bar.sync or bar.red wait only), S:6905-6908 (read operations are ld and atom), S:7174-7194 (acquire patterns), S:7116-7119 (data race)\nstatus PTX\nnote a check (scrutiny of claim 1). Thread 0 arrives at phase 0 of barrier 1, warp 32 stores the data and arrives, warp 64 runs bar.sync, completing the phase, and then stores a relaxed flag. Thread 0 polls the flag (relaxed), arrives again (phase 1), runs fence.acquire.cta and loads the data. Its second arrival must read the barrier's word after warp 32's releasing arrival (Exec.Obs, Step.barEvs), but an arrival is no read operation (S:6905-6908) and heads no acquire pattern, so only a wait acquires from it. Nothing releases the flag, so nothing orders the store before the load.\nexpect bad\nblock 96\ndecl .global .u32 x;\ndecl .global .u32 flag;\nthread 0 0\n  barrier.arrive 1, 96;\n  LF:\n  ld.relaxed.cta.global.u32 %r1, [flag];\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra LF;\n  barrier.arrive 1, 96;\n  fence.acquire.cta;\n  ld.global.u32 %r0, [x];\nthread 0 32\n  mov.u32 %r2, 1;\n  st.global.u32 [x], %r2;\n  barrier.arrive 1, 96;\nthread 0 64\n  barrier.sync 1, 96;\n  st.relaxed.cta.global.u32 [flag], 1;\n"

def oneShotFence : String :=
  "name A one-shot relaxed mbarrier.test_wait, then fence.acquire, is no acquire pattern: on the run where the query answers true, the load after the fence races with the releaser's store\nrecords PTX S:7172-7194 (acquire patterns), S:29939-29947; T481, T513, T514 (D-Q1)\nstatus PTX (D-Q1: a query no retry loop consumes heads no acquire pattern)\nnote a check. Lane 0 stores x and arrives .release.cta on the count-one barrier. Lane 32 queries phase 0 once with a relaxed test_wait, skips the rest on a false answer, and otherwise runs fence.acquire.cta and loads x. PTX makes a strong read followed by an acquire fence an acquire pattern (S:7184-7186); the model's D-Q1 lets no one-shot query head one, so nothing orders the store before the load. Its near miss is the same program with a relaxed try_wait retry loop in place of the query, which heads a pattern: no fault found, the stale load forbidden.\nexpect bad\nblock 33\ndecl .global .u32 x = 0;\nlocal .shared .align 8 .b64 F;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [F], 1;\n  bar.sync 0;\n  st.global.u32 [x], 1;\n  mbarrier.arrive.release.cta.shared::cta.b64 %rd0, [F];\nthread 0 32\n  bar.sync 0;\n  mbarrier.test_wait.parity.relaxed.cta.shared::cta.b64 %p1, [F], 0;\n  @!%p1 bra END;\n  fence.acquire.cta;\n  ld.global.u32 %r1, [x];\n  END:\nreads 1 0\n"

def loopFence : String :=
  "name A relaxed mbarrier.try_wait retry loop, then fence.acquire, is an acquire pattern: the release it observes synchronizes with the fence, and the load after it reads the releaser's store\nrecords PTX S:7184-7194 (a strong read followed by an acquire fence; PTX's own example observes with a relaxed try_wait), S:29939-29947; T1578 (B300: after a relaxed query, then fence.acquire, 0 stale loads)\nstatus PTX; CO · B\nnote a check, the retry-loop twin of oneShotFence (Tests/Pat.lean). Lane 0 stores x and arrives .release.cta on the count-one barrier. Lane 32 polls phase 0 with a relaxed try_wait loop, then runs fence.acquire.cta and loads x. The loop's exiting wait is a strong read of the barrier, so it and the fence are one acquire pattern (S:7184-7186), with which lane 0's release synchronizes: the stale load is forbidden. A one-shot query in its place heads none (D-Q1).\nexpect forbidden\nprogram clean\nblock 33\ndecl .global .u32 x = 0;\nlocal .shared .align 8 .b64 F;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [F], 1;\n  bar.sync 0;\n  st.global.u32 [x], 1;\n  mbarrier.arrive.release.cta.shared::cta.b64 %rd0, [F];\nthread 0 32\n  bar.sync 0;\n  L:\n  mbarrier.try_wait.parity.relaxed.cta.shared::cta.b64 %p1, [F], 0;\n  @!%p1 bra L;\n  fence.acquire.cta;\n  ld.global.u32 %r1, [x];\nreads 1 0\n"

/-- A program's faults and whether its outcome is admitted, from the search whether or not its stall search ended. -/
def found (text : String) : Option (List String × Bool) :=
  match verdictOf text with
  | .ok (v, _) => some (v.faults, v.admits)
  | .error _ => none

theorem arrive_sink_races : found arriveSink = some (["race"], true) := by native_decide
theorem arrive_token_races : found arriveToken = some (["race"], true) := by native_decide
theorem atom_heads : summary atomHeads = some ([], false) := by native_decide
theorem red_heads_not : summary redHeadsNot = some ([], true) := by native_decide
theorem count_arrive_races : found countArrive = some (["race"], true) := by native_decide
theorem oneshot_fence_races : summary oneShotFence = some (["race"], true) := by native_decide
theorem loop_fence_orders : summary loopFence = some ([], false) := by native_decide

/-! ## The Fence-SC order (`Exec.sc`, S:7261–7271)

Store buffering across CTAs: with `fence.sc.gpu` on both sides both loads reading 0 is forbidden (`sc_gpu_forbidden`,
`litmus/fences/sb-fence-sc-gpu-cross-cta`, S:7651–7660); with `fence.sc.cta`, whose two fences are not morally strong,
it is admitted, as T290 saw (`sc_cta_admitted`, `litmus/fences/sb-fence-sc-cta-cross-cta`); with `fence.acq_rel.gpu`
on one side it is admitted (`sc_vs_acq_rel_admitted`). Each wrong reading fails one: no Fence-SC order, one not total,
or one outside causality (the first turns admitted); one relating fences that are not morally strong (the second
turns forbidden); one relating `fence.acq_rel` too (the third turns forbidden). -/

def scGpu : String :=
  "name Store buffering across CTAs with fence.sc.gpu between each store and load: both loads reading 0 is forbidden (S:7628-7662; T290 HW: fence.sc.gpu removed it where fence.sc.cta did not)\nrecords PTX S:7258-7271, S:7412-7414, S:7628-7662; T290; hardware/index/fences.md:11\nstatus PTX\nnote Kept as the witness of a finding against relchk: RelFront lowers fence.sc as Sem.acqRel, so relchk admits the outcome (MISS).\nexpect forbidden\nprogram clean\ngrid 2\ndecl .global .u32 x;\ndecl .global .u32 y;\nthread 0 0\n  st.relaxed.gpu.global.u32 [x], 1;\n  fence.sc.gpu;\n  ld.relaxed.gpu.global.u32 %r0, [y];\nthread 1 0\n  st.relaxed.gpu.global.u32 [y], 1;\n  fence.sc.gpu;\n  ld.relaxed.gpu.global.u32 %r1, [x];\nreads 0 0\nreads 1 0\n"

def scCta : String :=
  "name SB across SMs with fence.sc.cta: both read 0\nrecords T290; hardware/index/fences.md:11; L1188 L1190\nstatus HW+ · B A\nnote Each side is thread 0 of a one-thread CTA on its own SM.\nexpect allowed\ngrid 2\ndecl .global .u32 x;\ndecl .global .u32 y;\nthread 0 0\n  st.relaxed.gpu.global.u32 [x], 1;\n  fence.sc.cta;\n  ld.relaxed.gpu.global.u32 %r0, [y];\nthread 1 0\n  st.relaxed.gpu.global.u32 [y], 1;\n  fence.sc.cta;\n  ld.relaxed.gpu.global.u32 %r0, [x];\nreads 0 0\nreads 1 0\n"

def scVsAcqRel : String :=
  "name Store buffering across CTAs with fence.sc.gpu on one side and fence.acq_rel.gpu on the other: both loads reading 0 is admitted, as only fence.sc joins the Fence-SC order (S:7261-7262, S:7270-7271)\nrecords PTX S:7258-7271, S:7651-7660\nstatus PTX\nexpect allowed\ngrid 2\ndecl .global .u32 x;\ndecl .global .u32 y;\nthread 0 0\n  st.relaxed.gpu.global.u32 [x], 1;\n  fence.sc.gpu;\n  ld.relaxed.gpu.global.u32 %r0, [y];\nthread 1 0\n  st.relaxed.gpu.global.u32 [y], 1;\n  fence.acq_rel.gpu;\n  ld.relaxed.gpu.global.u32 %r1, [x];\nreads 0 0\nreads 1 0\n"

theorem sc_gpu_forbidden : summary scGpu = some ([], false) := by native_decide
theorem sc_cta_admitted : summary scCta = some ([], true) := by native_decide
theorem sc_vs_acq_rel_admitted : summary scVsAcqRel = some ([], true) := by native_decide

/-! ## A unit's access to shared memory is performed where its bytes lie (`Exec.ctaOf`)

A unit's access to shared memory, a `complete_tx` or arrive-on signal included, is performed in the CTA holding those
bytes (S:45132–45134, S:21326–21328, read with S:7101–7103 and S:7350–7351), so an acquiring wait of any scope on the
object covers the signal as a pattern's end (`Exec.Sync`). Newly clean: a
peer CTA's bulk copy into this CTA's tile, observed by an `.acquire.cta` `test_wait` loop, then a load of the tile
(`litmus/async/peer-bulk-copy-global-test-wait-acquire-cta-loads-copy`, T105, HW0 cal.); the same
with the issuer's remote relaxed arrive as the barrier's other arrival, which the wait may read after the copy's signal
in the object's history (`litmus/async/peer-bulk-copy-remote-relaxed-arrive-last-acquire-cta-wait-loads-copy`: the object's history, `Exec.Obs`, and the signal's place
together). Unchanged: the copy's completion does not carry the issuer's store before the issue to the `.cta`
waiter (`litmus/async/peer-bulk-copy-acquire-cta-wait-misses-issuer-store`, S:7240–7244), nor does the issuer's `fence.release.cluster` before the issue, whose
pattern ends at the issuer's thread, outside the wait's scope (`litmus/async/peer-bulk-copy-acquire-cta-wait-misses-issuer-store-before-release-fence`, S:7101–7103, S:29949–29952);
a bare remote `.release.cta` arrive publishes nothing (`remote_arrive_cta`:
`litmus/memory/remote-arrive-release-cta-weak-dsmem-store-stale`, T114, HW+), a thread's event at its thread's CTA; and
the signal still acts for its issuer's CTA in the peer's lifetime (`Exec.originCta`): an empty commit on a peer's barrier
after the peer exits is a lifetime fault (`commit_exited_peer`), and none when the peer waits for it
(`commit_waited_peer`). Each wrong reading fails one: the signal at its issuer's CTA (the base) fails the first two;
the signal's place without the object's history (each hop morally strong) fails the second; a completion
carrying its issuer's earlier work fails the third; a wait synchronizing with every release on its object, whatever
the release's scope and place, fails the fourth and fifth; the lifetime read off the signal's place fails the sixth.
The programs named by a litmus file alone search too long to be decided at every build. -/

def remoteArriveCta : String :=
  "name Two-CTA cluster: weak st.shared::cluster into the peer, then a remote mbarrier.arrive.release.cta; the peer's acquire.cta wait then weak ld.shared reads stale\nrecords T114 (T114b); hardware/index/release-acquire.md:7; L875 L876\nstatus HW+ · B H (151,920 and 155,942 of 29.6M)\nnote Rank 0 initializes its count-one barrier and publishes it with fence.mbarrier_init.release.cluster and a cluster barrier, as kernels do; T021's one-word harness repeats the handoff, here one round. The wait loop is shaped exiting at its first answer.\nnote The owning CTA initializes the shared data word to 0 and publishes it with a default (release) cluster arrive, as the records' harnesses initialize their words; a read of a never-written word would be a read of nothing (D82).\nexpect allowed\ngrid 2\ncluster 2\nlocal .shared .b64 bar;\nlocal .shared .u32 data;\nthread 0 0\n  st.shared.u32 [data], 0;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  fence.mbarrier_init.release.cluster;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  LW:\n  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [data];\nthread 1 0\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  mov.u32 %r4, data;\n  mapa.shared::cluster.u32 %r5, %r4, 0;\n  st.shared::cluster.u32 [%r5], 1;\n  mov.u32 %r6, bar;\n  mapa.shared::cluster.u32 %r7, %r6, 0;\n  mbarrier.arrive.release.cta.shared::cluster.b64 _, [%r7];\nreads 0 0\n"

def commitExitedPeer : String :=
  "name An empty tcgen05.commit arriving on a peer CTA's barrier after the peer exits is a lifetime fault: the signal is performed at the barrier, on behalf of the issuer's CTA\nstatus PTX (S:1666-1669)\nnote a check: the after-fence orders the init before the commit (D-ORD; CausalPo). The signal is the unit's only access, so only its own remoteness (Origin, the issue's CTA) makes the fault.\nexpect bad\ngrid 2\ncluster 2\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  mov.u32 %r5, bar;\n  mapa.shared::cluster.u32 %r6, %r5, 1;\n  tcgen05.fence::after_thread_sync;\n  tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%r6];\nthread 1 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  fence.mbarrier_init.release.cluster;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n"

def commitWaitedPeer : String :=
  "name An empty tcgen05.commit on a peer CTA's barrier that the peer waits for before exiting: no lifetime fault\nstatus PTX (S:1666-1669)\nnote a check: the after-fence orders the init before the commit (D-ORD; CausalPo). The signal is the unit's only access, so only its own remoteness (Origin, the issue's CTA) makes the fault.\nexpect allowed\nprogram clean\ngrid 2\ncluster 2\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  mov.u32 %r5, bar;\n  mapa.shared::cluster.u32 %r6, %r5, 1;\n  tcgen05.fence::after_thread_sync;\n  tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%r6];\nthread 1 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  fence.mbarrier_init.release.cluster;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n"

theorem remote_arrive_cta : found remoteArriveCta = some (["race", "lifetime"], true) := by native_decide
theorem commit_exited_peer : summary commitExitedPeer = some (["lifetime"], true) := by native_decide
theorem commit_waited_peer : summary commitWaitedPeer = some ([], true) := by native_decide

/-! ### The copy's write (`Exec.ctaOf`), and observation through an object's history (`Exec.Obs`)

The copy's write is one of the unit's accesses to shared memory, so it too is performed where it lands: a peer's copy
into a CTA's tile and that CTA's own asynchronous read of the tile are of one proxy and one thread block (`ProxyPreserved`,
S:7350–7351), so after the `.acquire.cta` wait the store's read is ordered after the copy's write
(`litmus/async/peer-bulk-copy-acquire-cta-wait-own-bulk-store-clean`; placing only the signal at the barrier fails it). Without the wait they still race (`litmus/async/peer-bulk-copy-no-wait-own-bulk-store-races`), and the copy still acts for its
issuer's CTA in the destination's lifetime: landing after the destination exits is a fault (`copy_exited_peer`), which
a lifetime read off the copy's place would miss. Through an object's word a wait observes each earlier step of the
word's history morally strong with it (S:29956–29969, S:29496–29497, S:29949–29950): a cluster release fence before a
remote relaxed `.cta` arrive publishes nothing to the peer's `.acquire.cluster` waiter (`remote_cta_arrive_rel_fence`,
`litmus/mbarrier/remote-cta-arrive-after-cluster-release-fence`, a check's; scope-free hops through the word
certify it), while a same-CTA releasing arrival is still seen when a remote relaxed arrive completes the phase after it
(`litmus/mbarrier/same-phase-release-before-relaxed-remote-arrive`; hops each morally strong miss
it). Stall searches stay open where `found` decides. -/

def remoteCtaArriveRelFence : String :=
  "name A cluster-scope release fence before a remote relaxed .cta arrive lends the arrive no scope: the peer's .acquire.cluster wait observes the phase, yet the store before the fence races with its later load\nrecords PTX S:7099-7108 (moral strength: each scope includes the other's thread), S:7157-7160 (a release fence followed by a strong write), S:7252-7254 (observation order: the write and the read morally strong), S:7278-7280 (synchronization), S:29493-29502 (an arrive's scope), S:29956-29965 (the phase rule: releasing arrivals only); check of change C (, final.md)\nstatus PTX. One phase, one arrival: the fence and the wait cover each other, but the relaxed .cta arrive (in rank 1) and the wait (in rank 0) do not, so no release pattern reaches the wait; the arrival is relaxed, so the phase rule for releasing arrivals gives nothing\nnote program unchanged. Rank 0 initializes its count-one barrier; after a cluster barrier rank 1 stores data, executes fence.release.cluster and arrives relaxed at .cta on rank 0's barrier through mapa; rank 0 waits with an .acquire.cluster try_wait loop and loads data. Outcome: rank 0 reads 0. The race is the judgment (bad); no record ran this shape (ptxas may drain the store at the fence, which would hide it).\nnote Decided by Exec.Obs: the arrive's hop to the wait is not morally strong (S:7252-7254), and through the barrier's history the wait observes only an arrival morally strong with it (the arrive's and the wait's scopes, S:29496-29497, S:29949-29950). Change C as first drafted (scope-free hops through the barrier's word, D-C1) certified the program.\nexpect bad\ngrid 2\ncluster 2\ndecl .global .u32 data;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  fence.mbarrier_init.release.cluster;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  WAIT:\n  mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra WAIT;\n  ld.global.u32 %r1, [data];\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\nthread 1 0\n  mov.u32 %r0, bar;\n  mapa.shared::cluster.u32 %r1, %r0, 0;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  st.global.u32 [data], 1;\n  fence.release.cluster;\n  mbarrier.arrive.relaxed.cta.shared::cluster.b64 _, [%r1];\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\nreads 0 0\n"

def copyExitedPeer : String :=
  "name A peer CTA's bulk copy into a CTA's tile, landing after that CTA exits, is a lifetime fault: its write and signal are performed in the destination CTA, on behalf of the issuer's\nstatus PTX (S:1666-1669)\nnote a check: the copy's write and its signal are performed where the shared memory they reach lies (Exec.ctaOf); each acts for its issue's CTA (Exec.originCta), so each is remote, and the destination's exit before them faults. The destination arms the barrier for the copy's 16 bytes, so the tx-count never goes below zero.\nexpect bad\ngrid 2\ncluster 2\ndecl .global .align 16 .u32 src[4] = {7, 7, 7, 7};\nlocal .shared .align 8 .b64 bar;\nlocal .shared .align 16 .b8 tile[16];\nthread 0 0\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  mov.u32 %r5, bar;\n  mapa.shared::cluster.u32 %r6, %r5, 1;\n  mov.u32 %r7, tile;\n  mapa.shared::cluster.u32 %r8, %r7, 1;\n  cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [%r8], [src], 16, [%r6];\nthread 1 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  fence.mbarrier_init.release.cluster;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n"

theorem remote_cta_arrive_rel_fence : summary remoteCtaArriveRelFence = some (["race"], true) := by native_decide
theorem copy_exited_peer : summary copyExitedPeer = some (["lifetime"], true) := by native_decide

/-! ### Ordinary observation, a word initialized again, phases, and the `tcgen05` fences

Off an object's word observation keeps PTX's per-hop rule (S:7249–7257): a `.cta` flag write relayed by a `.cluster`
atomic to a peer's acquire carries the producer's release fence, the observed write and read not morally strong
(`relay_cta_flag_clean`, `litmus/memory/rmw-relay-of-cta-flag-write-carries-release-fence-clean`; asking moral strength
of the observed write and read, draft D-ENDS, admits the stale value). A peer's `.release.cluster` arrive
relayed by a relaxed `.cluster` arrive of the waiter's CTA reaches an `.acquire.cta` wait by morally strong hops, but
the release and the wait are not morally strong, so they do not synchronize (S:7278–7280,
`litmus/mbarrier/peer-release-own-relaxed-cluster-relay-cta-wait-races`). A word initialized again starts a new history: `mbarrier.init` reads nothing, so a release on the first
incarnation, observed by a one-shot query that heads no pattern, reaches no acquiring wait on the second
(`reinit_not_observed`; a history by coherence order would join them). A relaxed wait loop on the first incarnation
still heads an acquire pattern that an acquire wait on the second ends, both reading the one word (S:7180–7182), so
the release it observes orders the waiter's later load; neither the `inval` nor the second `init` is done where the loop
waits (`Exec.HangAt`), so the program does not hang (`reinit_pattern_orders`). Across
phases the history goes on (D-OBJ): a phase-0 release relayed by a relaxed `.cta` phase-1 arrive reaches a phase-1
`.acquire.cluster` wait, so the model certifies a program PTX read per phase calls racy (`earlier_phase_certified`, the
departure's witness, `unseen` in the suite; keeping to the completed phase judges it racy). The `tcgen05` fences are synchronous (S:41142): one thread's `init`,
after-fence and empty commit on that barrier leave the init before the commit's signal (`init_fence_commit_clean`;
the fence's class before this change, passing nothing on to a commit, races), and without the after-fence they race
(`init_commit_races`, D-ORD), and the program may hang: the commit's arrival may land before the init, which resets the
count. -/

def relayCtaFlag : String :=
  "name A CTA-scoped flag write can head a race-free ordinary observation chain through a peer-covered atomic\nrecords PTX S:7099-7108, S:7157-7160, S:7247-7257, S:7278-7280, S:7343-7365, S:7576-7577\nstatus PTX\nnote The relay publishes go only after its atomic read the original flag write. The consumer reads flag only after acquiring go. The atomic is then causally before the flag read and is the last flag write. Hence the initial flag write is causally before that read through observation to the atomic and proxy-preserved base causality from it (S:7364-7365). All other conflicting pairs are morally strong. PTX also lets the flag's ordinary observation chain carry the producer's release fence to the final acquire, excluding x = 0.\nexpect forbidden\nprogram clean\ngrid 2\ncluster 2\nblock 33\ndecl .global .u32 x = 0;\ndecl .global .u32 flag = 0;\ndecl .global .u32 go = 0;\nthread 0 0\n  st.relaxed.gpu.global.u32 [x], 1;\n  fence.acq_rel.cluster;\n  st.relaxed.cta.global.u32 [flag], 1;\nthread 0 32\n  atom.relaxed.cluster.global.add.u32 %r0, [flag], 1;\n  setp.eq.u32 %p0, %r0, 1;\n  @%p0 st.release.cluster.global.u32 [go], 1;\nthread 1 0\n  ld.acquire.cluster.global.u32 %r0, [go];\n  setp.ne.u32 %p0, %r0, 1;\n  @%p0 bra DONE;\n  ld.acquire.cluster.global.u32 %r1, [flag];\n  ld.relaxed.gpu.global.u32 %r2, [x];\n  DONE:\n  ret;\nreads 1 1\nreads 2 1 2 0\n"

def reinitHistory : String :=
  "name A releasing arrival on a barrier's first incarnation reaches the acquiring wait on the word initialized again: the waiter's relaxed wait loop and that wait are one acquire pattern on the word, so its later load reads the releaser's store\nrecords PTX S:7116-7119, S:7180-7182 (a strong read on M followed by an acquire operation on M), S:7362-7366 (causality's observation arm), S:29120-29121 (mbarrier.init initializes the object), S:29956-29961 (the completed phase of the object the wait reads)\nstatus PTX\nnote a check (what becomes of a word initialized again). Lane 0 stores x and arrives .release.cta on the count-one barrier (phase 0 of the first incarnation completes). Lane 32 waits relaxed for that phase, invalidates the barrier, initializes it again (count one), arrives relaxed and waits .acquire.cta on the new phase 0, then loads x. The first arrival is coherence-before the new incarnation's steps, but mbarrier.init reads nothing, so no chain of the word's reads joins them; PTX's phase rule names the completed phase of the object the wait reads.\nnote a check: LW, a strong read of F, and LV, an acquire operation on F, are one acquire pattern (S:7180-7182) with which lane 0's release, which LW observes, synchronizes, so the load reads 1; LW's observation orders the arrival before the inval (S:7362-7366). LW holds the inval and the second init, which write the word it reads (S:7569-7574), so nothing hangs. The one-shot twin (Tests/Pat.lean's reinitOneShot) keeps the history's witness.\nexpect forbidden\nprogram clean\nblock 33\ndecl .global .u32 x = 0;\nlocal .shared .align 8 .b64 F;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [F], 1;\n  bar.sync 0;\n  st.global.u32 [x], 1;\n  mbarrier.arrive.release.cta.shared::cta.b64 %rd0, [F];\nthread 0 32\n  bar.sync 0;\n  LW:\n  mbarrier.try_wait.parity.relaxed.cta.shared::cta.b64 %p1, [F], 0;\n  @!%p1 bra LW;\n  mbarrier.inval.shared::cta.b64 [F];\n  mbarrier.init.shared::cta.b64 [F], 1;\n  mbarrier.arrive.relaxed.cta.shared::cta.b64 %rd1, [F];\n  LV:\n  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p2, [F], 0;\n  @!%p2 bra LV;\n  ld.global.u32 %r1, [x];\nreads 1 0\n"

def reinitOneShot : String :=
  "name A releasing arrival on a barrier's first incarnation, observed by a one-shot relaxed test_wait, reaches no acquiring wait on the word initialized again: the waiter's later load races with the releaser's store\nrecords PTX S:7116-7119, S:29120-29121 (mbarrier.init initializes the object), S:29956-29961 (the completed phase of the object the wait reads)\nstatus PTX (D-Q1: a query no retry loop consumes heads no acquire pattern)\nnote a check, the twin of reinitHistory (Tests/Pat.lean) whose first wait is a one-shot relaxed test_wait, which heads no acquire pattern; its false answer skips the rest. On the true run only the word's history could join lane 0's release to the acquiring wait on the second incarnation, and mbarrier.init reads nothing, so nothing orders the store before the load. A history by coherence order would join them and certify the program clean.\nexpect bad\nblock 33\ndecl .global .u32 x = 0;\nlocal .shared .align 8 .b64 F;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [F], 1;\n  bar.sync 0;\n  st.global.u32 [x], 1;\n  mbarrier.arrive.release.cta.shared::cta.b64 %rd0, [F];\nthread 0 32\n  bar.sync 0;\n  mbarrier.test_wait.parity.relaxed.cta.shared::cta.b64 %p1, [F], 0;\n  @!%p1 bra END;\n  mbarrier.inval.shared::cta.b64 [F];\n  mbarrier.init.shared::cta.b64 [F], 1;\n  mbarrier.arrive.relaxed.cta.shared::cta.b64 %rd1, [F];\n  LV:\n  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p2, [F], 0;\n  @!%p2 bra LV;\n  ld.global.u32 %r1, [x];\n  END:\nreads 1 0\n"

def earlierPhase : String :=
  "name A release arrive of phase 0 against an acquiring wait on phase 1, joined only by the waiter's own relaxed .cta wait and arrive, two CTAs\nrecords PTX S:7099-7108, S:7116-7119, S:7247-7257, S:29956-29961, S:29971-29974; T1485 (the sq_cl rows), T1460\nstatus PTX, open both ways; HW0 cal., CO (T1485, T1460, B300)\nnote The peer stores x and completes phase 0 by a .release.cluster arrive. The waiter sees phase 0 by a .relaxed.cta wait, completes phase 1 by its own .relaxed.cta arrive, acquires phase 1 at .cluster and loads x.\nnote Two of PTX's rules do not order the store before the load: an acquiring wait shows what was requested before a release arrive \"during the completed phase\" (S:29956-29961), and the peer's was in the phase before; a chain of atomic operations needs every hop morally strong (S:7099-7108, S:7247-7257), and the waiter's .cta steps leave the peer out. Read so, the program races (S:7116-7119). A third names no phase: accesses after the wait \"are not performed and not visible to memory accesses performed prior to mbarrier.arrive having release semantics\" by the other participants (S:29971-29974), which a stale load would contradict. The model orders them (D-OBJ, Exec.Obs) and finds no fault.\nnote No machine decides. T1485 ran this shape and T1460 one with a third thread as the relay, 0 stale of 19,398,656 a row and of 74M, a calibration firing, but ptxas fences the store before the .release.cluster arrive, so the zeros are the compiler's. Expected bad until December 11 (the maintainers, that day: unseen).\nexpect unseen\ngrid 2\ncluster 2\ndecl .global .u32 x = 0;\nlocal .shared .align 8 .b64 gate;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [gate], 1;\n  fence.mbarrier_init.release.cluster;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  L0:\n  mbarrier.try_wait.parity.relaxed.cta.shared::cta.b64 %p0, [gate], 0;\n  @!%p0 bra L0;\n  mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [gate];\n  L1:\n  mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 %p1, [gate], 1;\n  @!%p1 bra L1;\n  ld.global.u32 %r0, [x];\nthread 1 0\n  mov.u32 %r0, gate;\n  mapa.shared::cluster.u32 %r1, %r0, 0;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  st.global.u32 [x], 1;\n  mbarrier.arrive.release.cluster.shared::cluster.b64 _, [%r1];\nreads 0 0\n"

def initFenceCommit : String :=
  "name One thread's mbarrier.init, tcgen05.fence::after_thread_sync, an empty tcgen05.commit on that barrier, then its acquire wait loop: the init precedes the commit's signal, no race\nnote model check (run/check2/e1c-program-clean.litmus). The after-fence is a synchronous tcgen05 instruction (S:41142) and passes program order on to the commit (CausalPo), so the init precedes the commit's signal (D-INIT, Exec.MbarInitSignal).\nexpect allowed\nprogram clean\nblock 32\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  tcgen05.fence::after_thread_sync;\n  tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [bar];\n  LX:\n  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p7, [bar], 0;\n  @!%p7 bra LX;\n  st.global.u32 [out], 1;\nfinal out = 1\n"

def initCommitNoFence : String :=
  "name The same without the after-fence: the init and the commit's signal race\nnote model check (run/check2/e1b-init-empty-commit-no-fence.litmus). An ordinary instruction passes nothing to a tcgen05.commit but through the after-fence (D-ORD, CausalPo), so nothing orders the init before the commit's signal.\nexpect allowed\nblock 32\ndecl .global .u32 out;\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [bar];\n  LX:\n  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p7, [bar], 0;\n  @!%p7 bra LX;\n  st.global.u32 [out], 1;\nfinal out = 1\n"

theorem relay_cta_flag_clean : summary relayCtaFlag = some ([], false) := by native_decide
/-- The relaxed wait loop `LW` heads an acquire pattern that the acquire wait `LV` on the same word ends (S:7180–7182),
so lane 0's release synchronizes with `LV` and the load reads the store; `LW`'s observation orders lane 0's arrival
before lane 32's `mbarrier.inval` (S:7362–7366), and `LW` holds that `inval` and the second `init`. -/
theorem reinit_pattern_orders : summary reinitHistory = some ([], false) := by native_decide
/-- The one-shot query heads no pattern (D-Q1) and `mbarrier.init` reads nothing, so lane 0's release reaches no wait on
the second incarnation: the load races with the store. -/
theorem reinit_not_observed : summary reinitOneShot = some (["race"], true) := by native_decide
theorem earlier_phase_certified : summary earlierPhase = some ([], false) := by native_decide
theorem init_fence_commit_clean : summary initFenceCommit = some ([], true) := by native_decide
theorem init_commit_races : found initCommitNoFence = some (["race", "hang"], true) := by native_decide

/-! ## Causality's observation arm passes through every read (S:7356–7366)

The litmus files' texts. A one-shot `test_wait` and a `.relaxed.cluster` wait loop each observe a peer's arrival, and
the arm orders it before the owner's later `mbarrier.inval` (`oneshot_query_orders`, `relaxed_wait_orders`), as the
repaired twins' acquiring wait does (`oneshot_repaired_clean`, `acquire_wait_orders`); a relaxed load carries
(`wrc_relaxed_poll_forbidden`), and so does a reduction, on the run where it reads the store (`reduction_observation`:
observation and proxy-preserved order give causality there, through an observer that heads no acquire pattern, and
base causality alone does not). Each wrong reading fails one: a gate at every query that does not acquire (the two
inval programs turn racy), at every observer heading no acquire pattern (`HeadsAcquire z`: the one-shot
program turns racy and the reduction's run loses causality), at every observer that does not acquire (the WRC outcome
turns admitted). -/

def oneShotInval : String := include_str "../../litmus/open-faults/mbarrier-inval-after-oneshot-test-wait-races.litmus"
def oneShotRepaired : String :=
  include_str "../../litmus/open-faults/mbarrier-inval-after-oneshot-test-wait-races-repaired.litmus"
def relaxedWaitReuse : String := include_str "../../litmus/mbarrier/relaxed-wait-hides-inval-reuse-race-bad.litmus"
def acquireWaitReuse : String := include_str "../../litmus/mbarrier/acquire-wait-orders-inval-reuse-clean.litmus"
def wrcRelaxedPoll : String := include_str "../../litmus/memory/wrc-relaxed-poll-release-acquire-poll-weak-read.litmus"
def redObservation : String := include_str "../../litmus/memory/red-observation-orders-later-store.litmus"

/-- The one-shot `test_wait` acquires nothing (D-Q1), but its observation orders the peer's arrival before the
`mbarrier.inval` (S:7362–7366). -/
theorem oneshot_query_orders : summary oneShotInval = some ([], true) := by native_decide
theorem oneshot_repaired_clean : summary oneShotRepaired = some ([], true) := by native_decide
/-- The `.relaxed.cluster` wait loop observes the remote arrive, which the arm orders before the `mbarrier.inval` and
the later store (S:7362–7366). -/
theorem relaxed_wait_orders : summary relaxedWaitReuse = some ([], true) := by native_decide
theorem acquire_wait_orders : summary acquireWaitReuse = some ([], true) := by native_decide
theorem wrc_relaxed_poll_forbidden : summary wrcRelaxedPoll = some ([], false) := by native_decide

/-- On the run the search hands over for the outcome (the reduction reads thread 0's store), judged by the model's
definitions (`RedObserver.lean`): the run is admitted and complete; the store `x` precedes the
reduction `z` in observation order, `z` precedes the later store `y` in proxy-preserved base causality, `z` heads no
acquire pattern, `x` does not precede `y` in proxy-preserved base causality, and `x` precedes `y` in causality. -/
def reductionRun : Option (Bool × Bool × Bool × Bool × Bool × Bool) := do
  let test ← (Runner.testOf redObservation).toOption
  let fd := Id.run (Runner.runOf false test 30 64)
  let (_, run) ← fd.runs.find? fun (claims, _) => claims.any fun c => c.part == "outcome"
  let P := run.prog test.R.d
  let w := run.witness
  let j := w.judge P
  let rs := Cert.runsIn (w.tab P)
  let xs := w.xs rs
  let ps := Cert.positions xs rs
  let asEvent := fun t r => Cert.toEv ps (Cert.positions_pos xs rs) (run.name (.own t r 0 0))
  let x := asEvent 0 0
  let z := asEvent 1 0
  let y := asEvent 1 1
  let G := w.G P
  return Audit.withTables G
    (j.base && j.complete && j.verdict.1, decide (G.Obs x z), decide (G.ProxyPreserved z y),
      decide (G.HeadsAcquire z), decide (G.ProxyPreserved x y), decide (G.Cause x y))

theorem reduction_observation : (reductionRun == some (true, true, true, false, false, true)) = true := by
  native_decide

/-! ## No fence makes a `cp.async.mbarrier.arrive`'s signal a release side (S:7237–7240, D-CR)

The litmus files' texts. A release fence before `cp.async.mbarrier.arrive`, `.noinc` or incrementing, publishes nothing
(`cp_arrive_fence_races`, `cp_arrive_inc_fence_races`); an `mbarrier.arrive.release` in its place does
(`arrive_release_publishes`), and the arrive-on still publishes the copies it completes (`cp_arrive_publishes_copy`).
Each wrong reading fails one: the fence arm kept for either spelling (a race turns clean), the signal no release side at
all (the copy's stale read turns admitted). -/

def cpArriveFence : String :=
  include_str "../../litmus/mbarrier/empty-cp-async-mbarrier-arrive-after-release-fence-hides-race-bad.litmus"
def cpArriveIncFence : String :=
  include_str "../../litmus/mbarrier/empty-cp-async-mbarrier-arrive-inc-after-release-fence-hides-race-bad.litmus"
def arriveRelease : String := include_str "../../litmus/mbarrier/mbarrier-arrive-release-publishes-store-clean.litmus"
def cpArriveCopy : String := include_str "../../litmus/inherent/I17a-cp-async-arrive-on-covers-earlier-copy.litmus"

theorem cp_arrive_fence_races : found cpArriveFence = some (["race"], true) := by native_decide
theorem cp_arrive_inc_fence_races : found cpArriveIncFence = some (["race"], true) := by native_decide
theorem arrive_release_publishes : summary arriveRelease = some ([], false) := by native_decide
theorem cp_arrive_publishes_copy : summary cpArriveCopy = some ([], false) := by native_decide

/-! ## S:7188, hand-built, and the window a proxy fence names (`Rows.lean`) -/

/-- The checker's premises of every row's program (`verdictOf`'s). -/
theorem rows_premises : (obsRows ++ groupRows).all (fun r => let P := r.P.prog
    P.wf && P.srcOk && P.unitOk && P.blkOk && !P.refused) = true := by native_decide

/-- Every row of `triwarp1Rows` meets its expectation. -/
theorem triwarp1_decided : triwarp1Rows.all Row.ok = true := by native_decide

/-- Every row of `fencePlaceRows` meets its expectation, its programs within the checker's premises. -/
theorem fence_place_decided : fencePlaceRows.all (fun r => let P := r.P.prog
    P.wf && P.srcOk && P.unitOk && P.blkOk && r.ok) = true := by native_decide

/-- Every row of `orderRows` meets its expectation, its program within the checker's premises: with `Exec.BaseAcyclic` on
base causality alone, `relay2`'s cycle through two completions is admitted (clean). -/
theorem order_decided : orderRows.all (fun r => let P := r.P.prog
    P.wf && P.srcOk && P.unitOk && P.blkOk && r.ok) = true := by native_decide

/-- Every row of `bulkFenceRows` meets its expectation, its programs within the checker's premises: a bulk copy's
observed completion fences its own accesses, reaching a later `cp.async` through its issue (`Exec.Surfaces`,
S:20841–20843, S:7229–7230). -/
theorem bulk_fence_decided : bulkFenceRows.all (fun r => let P := r.P.prog
    P.wf && P.srcOk && P.unitOk && P.blkOk && r.ok) = true := by native_decide

#print axioms rel_ordered
#print axioms rel_other_location
#print axioms rel_reversed
#print axioms acq_ordered
#print axioms acq_other_location
#print axioms acq_reversed
#print axioms rel_cta_end
#print axioms acq_cta_end
#print axioms acq_atom
#print axioms arrive_sink_races
#print axioms arrive_token_races
#print axioms atom_heads
#print axioms red_heads_not
#print axioms rows_premises
#print axioms triwarp1_decided
#print axioms fence_place_decided
#print axioms order_decided
#print axioms bulk_fence_decided
#print axioms count_arrive_races
#print axioms oneshot_fence_races
#print axioms loop_fence_orders
#print axioms sc_gpu_forbidden
#print axioms sc_cta_admitted
#print axioms sc_vs_acq_rel_admitted
#print axioms remote_arrive_cta
#print axioms commit_exited_peer
#print axioms commit_waited_peer
#print axioms remote_cta_arrive_rel_fence
#print axioms copy_exited_peer
#print axioms relay_cta_flag_clean
#print axioms reinit_pattern_orders
#print axioms reinit_not_observed
#print axioms earlier_phase_certified
#print axioms init_fence_commit_clean
#print axioms init_commit_races
#print axioms oneshot_query_orders
#print axioms oneshot_repaired_clean
#print axioms relaxed_wait_orders
#print axioms acquire_wait_orders
#print axioms wrc_relaxed_poll_forbidden
#print axioms cp_arrive_fence_races
#print axioms cp_arrive_inc_fence_races
#print axioms arrive_release_publishes
#print axioms cp_arrive_publishes_copy
#print axioms reduction_observation

end Lachesis.Pat
