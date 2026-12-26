import Tools.Runner

/-!
# A rendezvous and a thread's end, decided on programs

Each rule of the rendezvous layer (`Step.lean`'s `syncEvs`, `meetStep`, `barEvs`) decided through the
checker (`Runner.summary`: the faults found and whether the outcome is admitted, the search exhaustive within its
bounds) on a program on each side; each theorem's doc names the wrong reading its pair separates, and the verdict of
the layer this one replaced (`reset` at 1b7409935) where it differs. The rules:

* a rendezvous is a word: a lane's arrival adds to its warp's instance, the cluster's round or its CTA barrier's word,
  and its return is a blocking read waiting until the word counts every participant the launch gives (`Cond.reached`;
  `Env.peers`, `Env.cluSize`) or, at a CTA barrier, until the phase its arrival joined completes, at the phase's count
  (`Cond.past`, `Env.barCount`: the CTA's threads in whole warps where the count is omitted or 0, a count of its own
  beside a given one, `BarState.arrive`), so a wait that
  answered follows every arrival of its phase, on every run prefix too; an arrival releases and a wait acquires, so an
  arrival synchronizes with every wait reading the word after it, a later phase's included (D-OBJ, `barEvs`);
* an exit arrives nowhere (D-EX, `syncEvs`): a rendezvous needing an exited participant hangs, at a warp collective, a
  CTA or cluster barrier, counted or not;
* a lane's `n`-th warp meeting joins its warp's `n`-th instance (`TState.meets`, `Env.meet`), under one
  membermask that names them, at one line (`MeetOk`, `Instr.mask`): lanes at two lines
  are undefined, and a lane its mask does not name has no step; a CTA barrier's phases match across warps by
  name, its lines never compared across warps (the open corner); a lane whose guard fails joins nothing;
* a warp collective orders no memory: its word's accesses are weak but for `bar.warp.sync` (S:26861–26863); a barrier
  orders by its own steps (a CTA barrier's and the cluster barrier's arrive and wait);
* `elect.sync` keeps its warp's leader (`Env.leader`, S:28688–28689);
* a CTA's shared memory lives until an exit of the CTA (`Exec.InLifetime`).

The texts are probes, and E's, inline
because the build refuses a reader of files the lakefile does not list, each membermask the full `0xffffffff` but where
said.
In a litmus file the threads run one code, each entering at its own body, so lanes of a warp meet at one line only by
branching into one body (`bra JOIN`); in two bodies they are at two lines, undefined.
-/

namespace Lachesis.Ends

open Runner

/-! ## A wait counts the launch's participants -/

def addrTwoSites : String :=
  "name Warp 1 publishes a shared address through global p, bar.sync, warp 0 loads p and dereferences it\nrecords PTX S:26702-26706, S:26693-26694; toy for a check (no hardware record)\nnote p starts at 65535, which names no shared byte; only a round that completes before warp 1's store lets warp 0 dereference it.\nexpect allowed\nprogram clean\nblock 64\ndecl .global .u32 p = 65535;\ndecl .global .u32 out;\nlocal .shared .u32 q;\nthread 0 0\n  bar.sync 0;\n  ld.global.u32 %r1, [p];\n  ld.shared.u32 %r2, [%r1];\n  st.global.u32 [out], %r2;\nthread 0 32\n  st.shared.u32 [q], 7;\n  mov.u32 %r0, q;\n  st.global.u32 [p], %r0;\n  bar.sync 0;\nfinal out = 7\n"

/-- Warp 1 stores a shared address to `p` and arrives at `bar.sync 0`, each warp at a line of its own; the phase
completes at the CTA's 64 (`Env.barCount`), so warp 0's wait answers only after warp 1's arrival, which follows its
stores: clean, the outcome admitted. Wrong reading separated: a phase completing with the participants present on a run
prefix
(`reset`: `bad [undefined]`). -/
theorem addr_two_sites : summary addrTwoSites = some ([], true) := by native_decide

def addrSharedSite : String :=
  "name Warp 1 publishes a shared address through global p; both warps run one bar.sync line; warp 0 loads p and dereferences it\nrecords PTX S:26702-26706, S:26734-26737; toy for a check (no hardware record)\nnote One aligned site, reached by both warps (warp 0 branches into warp 1's lines), as barrier-prefix-missing-live-warp does.\nexpect allowed\nprogram clean\nblock 64\ndecl .global .u32 p = 65535;\ndecl .global .u32 out;\nlocal .shared .u32 q;\nthread 0 0\n  bra JOIN;\nthread 0 32\n  st.shared.u32 [q], 7;\n  mov.u32 %r0, q;\n  st.global.u32 [p], %r0;\n  JOIN:\n  bar.sync 0;\n  mov.u32 %r4, %tid.x;\n  setp.ne.u32 %p0, %r4, 0;\n  @%p0 exit;\n  ld.global.u32 %r1, [p];\n  ld.shared.u32 %r2, [%r1];\n  st.global.u32 [out], %r2;\nfinal out = 7\n"

/-- The same through one `bar.sync 0` line both warps reach: clean, the outcome admitted (`reset`: `bad [undefined]`).
-/
theorem addr_shared_site : summary addrSharedSite = some ([], true) := by native_decide

def addrNonAligned : String :=
  "name (non-aligned barrier.sync) Warp 1 publishes a shared address through global p, bar.sync, warp 0 loads p and dereferences it\nrecords PTX S:26702-26706, S:26693-26694; toy for a check (no hardware record)\nnote p starts at 65535, which names no shared byte; only a round that completes before warp 1's store lets warp 0 dereference it.\nexpect allowed\nprogram clean\nblock 64\ndecl .global .u32 p = 65535;\ndecl .global .u32 out;\nlocal .shared .u32 q;\nthread 0 0\n  barrier.sync 0;\n  ld.global.u32 %r1, [p];\n  ld.shared.u32 %r2, [%r1];\n  st.global.u32 [out], %r2;\nthread 0 32\n  st.shared.u32 [q], 7;\n  mov.u32 %r0, q;\n  st.global.u32 [p], %r0;\n  barrier.sync 0;\nfinal out = 7\n"

/-- The same with `barrier.sync 0`, not aligned, at two lines: clean, the outcome admitted (`reset`: `bad [undefined]`).
-/
theorem addr_non_aligned : summary addrNonAligned = some ([], true) := by native_decide

def storeBar : String :=
  "name warp 0 stores x and arrives at bar.sync; warp 1's load after bar.sync reads 1\nexpect forbidden\nprogram clean\nblock 64\ndecl .global .u32 x;\nthread 0 0\n  st.global.u32 [x], 1;\n  bar.sync 0;\nthread 0 32\n  bar.sync 0;\n  ld.global.u32 %r1, [x];\nreads 1 0\n"

/-- Warp 0 stores `x` and arrives at `bar.sync 0`; warp 1's wait reads the barrier's word once the phase both arrivals
joined completes (`Cond.past`), so warp 0's arrival synchronizes with it (`barEvs`, S:7273–7274, S:26712–26716) and the
load reads 1, never 0. Wrong reading separated: a wait that need not read after the phase's last arrival (the load may
read 0). -/
theorem store_bar_orders : summary storeBar = some ([], false) := by native_decide

def prefixLive : String :=
  "name A returning CTA barrier must see a live peer's publication even in prefixes used to find undefined execution\nrecords PTX S:26702-26722, S:7116-7119; T1471 and T1472 publication rows\nnote Both warps reach one aligned barrier site after warp 1 writes data. Warp 1 exits immediately after the barrier. Warp 0 can encounter an uninitialized-register read only if the barrier releases without warp 1's write and arrival. The test uses one lane per warp and one byte to isolate the prefix search.\nexpect allowed\nprogram clean\nblock 64\ndecl .global .u8 data;\nthread 0 0\n  bra JOIN;\nthread 0 32\n  st.global.u8 [data], 1;\n  JOIN:\n  bar.sync 0;\n  mov.u32 %r0, %tid.x;\n  setp.ne.u32 %p0, %r0, 0;\n  @%p0 exit;\n  ld.global.u8 %r1, [data];\n  setp.eq.u32 %p1, %r1, 0;\n  @%p1 add.u32 %r2, %r3, 1;\nreads 0 1\n"

/-- Warp 0's undefined branch needs `data = 0` after `bar.sync 0`; no run prefix lets warp 0's wait answer before warp
1's arrival, which follows its store of 1: clean. Wrong reading separated: completion with the participants present on a
prefix (`reset`: `bad [undefined]`). -/
theorem prefix_live : summary prefixLive = some ([], true) := by native_decide

def prefixReal : String :=
  "name A CTA barrier still exposes an undefined read reachable after a real arrival\nrecords PTX S:26702-26722; D82\nnote Control for barrier-prefix-missing-live-warp. The only change is which load value reaches the uninitialized source. Both warps agree at the same aligned barrier site.\nexpect bad\nblock 64\ndecl .global .u8 data;\nthread 0 0\n  bra JOIN;\nthread 0 32\n  st.global.u8 [data], 1;\n  JOIN:\n  bar.sync 0;\n  mov.u32 %r0, %tid.x;\n  setp.ne.u32 %p0, %r0, 0;\n  @%p0 exit;\n  ld.global.u8 %r1, [data];\n  setp.eq.u32 %p1, %r1, 1;\n  @%p1 add.u32 %r2, %r3, 1;\n"

/-- Its control: the undefined branch needs `data = 1`, which every run reaches: `bad [undefined]`. -/
theorem prefix_real : summary prefixReal = some (["undefined"], true) := by native_decide

def votePrefix : String :=
  "name A cut cannot drop a live lane from vote.sync\nrecords PTX S:28382-28384, S:4179-4181; EVT D82\nstatus PTX\nnote Both lanes reach the same ballot with a true predicate. Lane 1's exit is unreachable because selector starts at zero and nobody writes it. The store to scratch puts 1 in the proposed values, but a read of selector cannot take it. A ballot of less than 3 reads an unwritten register.\nexpect allowed\nprogram clean\nblock 2\ndecl .global .u8 selector;\ndecl .global .u8 scratch;\ndecl .global .u8 out;\nthread 0 0\n  st.global.u8 [scratch], 1;\n  bra JOIN;\nthread 0 1\n  ld.global.u8 %r4, [selector];\n  setp.eq.u32 %p3, %r4, 1;\n  @%p3 exit;\n  JOIN:\n  setp.eq.u32 %p0, 0, 0;\n  vote.sync.ballot.b32 %r0, %p0, 0xffffffff;\n  setp.lt.u32 %p1, %r0, 3;\n  @%p1 add.u32 %r1, %r2, 1;\n  mov.u32 %r3, %tid.x;\n  setp.eq.u32 %p2, %r3, 0;\n  @%p2 st.global.u8 [out], %r0;\nvalues 0 1 3\nfinal out:1 = 3\n"

/-- The same at a warp collective: lane 1's exit needs `selector = 1`, which no write gives, and a stall counts only
with values that let each run take its path (`Exec.RestrictsTo` keeps the run's values): clean, the outcome admitted. Wrong
readings separated: a cut dropping the live lane (`reset`: `bad [undefined]`), a stalled run choosing its values afresh
(`bad [hang]`). -/
theorem vote_prefix : summary votePrefix = some ([], true) := by native_decide

def votePrefixNoExit : String :=
  "name variant: vote-prefix-missing-live-lane without the exit path\nrecords PTX S:28382-28384, S:4179-4181; EVT D82\nstatus PTX\nnote Both lanes reach the same ballot with a true predicate. Lane 1's exit is unreachable because selector starts at zero and nobody writes it. The store to scratch puts 1 in the proposed values, but a read of selector cannot take it. A ballot of less than 3 reads an unwritten register.\nexpect allowed\nprogram clean\nblock 2\ndecl .global .u8 selector;\ndecl .global .u8 scratch;\ndecl .global .u8 out;\nthread 0 0\n  st.global.u8 [scratch], 1;\n  bra JOIN;\nthread 0 1\n  ld.global.u8 %r4, [selector];\n  setp.eq.u32 %p3, %r4, 1;\n  @%p3 add.u32 %r5, %r4, 1;\n  JOIN:\n  setp.eq.u32 %p0, 0, 0;\n  vote.sync.ballot.b32 %r0, %p0, 0xffffffff;\n  setp.lt.u32 %p1, %r0, 3;\n  @%p1 add.u32 %r1, %r2, 1;\n  mov.u32 %r3, %tid.x;\n  setp.eq.u32 %p2, %r3, 0;\n  @%p2 st.global.u8 [out], %r0;\nvalues 0 1 3\nfinal out:1 = 3\n"

/-- Its control: the same program without the exit path: clean, the outcome admitted. -/
theorem vote_prefix_no_exit : summary votePrefixNoExit = some ([], true) := by native_decide

/-! ## An exit arrives nowhere (D-EX) -/

def peerExits : String :=
  "name Warp 1 exits without the barrier; warp 0 passes bar.sync and dereferences the stale pointer\nrecords PTX S:26586-26588; control for store-bar-load-addr (no hardware record)\nnote Warp 1 never reaches bar.sync 0 and exits, arriving nowhere, so warp 0's bar.sync 0 waits for it for good (D-EX): a hang. Under the old exit rule the round released and the stale 65535 reached no byte: undefined.\nexpect bad\nblock 64\ndecl .global .u32 p = 65535;\ndecl .global .u32 out;\nlocal .shared .u32 q;\nthread 0 0\n  bar.sync 0;\n  ld.global.u32 %r1, [p];\n  ld.shared.u32 %r2, [%r1];\n  st.global.u32 [out], %r2;\nthread 0 32\n  st.shared.u32 [q], 7;\n"

/-- Warp 1 stores and exits without the barrier; warp 0's `bar.sync 0` waits for both of the CTA's threads for good: a
hang, the stale pointer never dereferenced. Wrong reading separated: the exit completing the phase (S:26586–26588;
`reset`: `bad [undefined]`). -/
theorem peer_exits_hangs : summary peerExits = some (["hang"], false) := by native_decide

def fenceExit : String :=
  "name warp 0 stores x and ends with a release fence and exit; warp 1's load after bar.sync races with the store\nexpect bad\nblock 64\ndecl .global .u32 x;\nthread 0 0\n  st.global.u32 [x], 1;\n  fence.acq_rel.cta;\n  exit;\nthread 0 32\n  bar.sync 0;\n  ld.global.u32 %r1, [x];\nreads 1 0\n"

/-- Warp 0 stores, fences and exits; warp 1's `bar.sync 0` waits for it for good: a hang where PTX releases the barrier
and the load races (a fence with no strong write after it releases nothing, S:7157–7160). Wrong readings separated: the
exit releasing the round (`reset`: `bad [race]`), the exit arriving as a strong write the fence releases through
(clean). -/
theorem fence_exit_hangs : summary fenceExit = some (["hang"], false) := by native_decide

def cluExit : String :=
  "name cluster of 2: CTA 1's thread exits at once; CTA 0's two threads pass barrier.cluster and the load reads the store\nexpect allowed\nprogram clean\ngrid 2\ncluster 2\nblock 32\ndecl .global .u32 data;\nthread 0 0\n  JOIN:\n  mov.u32 %r2, %tid.x;\n  setp.eq.u32 %p2, %r2, 0;\n  @%p2 st.global.u32 [data], 1;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  @!%p2 ld.global.u32 %r1, [data];\nthread 0 1\n  bra JOIN;\nthread 1 0\n  exit;\nreads 1 1\n"

/-- CTA 1's thread exits at once; CTA 0's threads, one warp at one body's lines, wait at `barrier.cluster` for it for good: a hang where PTX releases
(S:26910–26911) and the H200 does (T1051); the file's `allowed` holds by the hang. Wrong reading separated: an exit
releasing the cluster round (`reset`: clean, the outcome admitted). -/
theorem clu_exit_hangs : summary cluExit = some (["hang"], false) := by native_decide

def cluHolds : String :=
  "name cluster of 2: CTA 1's thread never arrives and spins on a flag CTA 0 sets after barrier.cluster: a hang\nexpect bad\ngrid 2\ncluster 2\nblock 32\ndecl .global .u32 flag;\nthread 0 0\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  st.relaxed.gpu.global.u32 [flag], 1;\nthread 1 0\n  L:\n  ld.relaxed.gpu.global.u32 %r1, [flag];\n  setp.eq.u32 %p1, %r1, 0;\n  @%p1 bra L;\n"

/-- CTA 1's thread neither arrives nor exits until a flag CTA 0 sets after the barrier: a hang. Wrong reading separated:
a round waiting only for the threads that arrive at it. -/
theorem clu_nonexited_holds : summary cluHolds = some (["hang"], false) := by native_decide

def countExited : String :=
  "name warp 0 exits; warp 1 runs bar.sync 1, 64, a count needing the exited warp: a hang on the machine\nexpect bad\nblock 64\nthread 0 0\n  exit;\nthread 0 32\n  bar.sync 1, 64;\n"

/-- Warp 0 exits; warp 1's `bar.sync 1, 64` needs it: a hang, as the machines show
(`hardware/index/collectives-exit.md:5`, T054, T095, T1051). Wrong reading separated: S:26588's release applied to a
counted barrier. -/
theorem count_exited_hangs : summary countExited = some (["hang"], false) := by native_decide

def countLive : String :=
  "name warp 0 exits; warp 1 runs bar.sync 1, 32, a count its own warp meets: it completes\nexpect allowed\nprogram clean\nblock 64\ndecl .global .u32 x;\nthread 0 0\n  exit;\nthread 0 32\n  bar.sync 1, 32;\n  st.global.u32 [x], 1;\nfinal x = 1\n"

/-- Its control: a count of 32 that warp 1 meets alone completes though warp 0 exited. Wrong reading separated: an
exited warp holding every counted barrier of its CTA. -/
theorem count_live_completes : summary countLive = some ([], true) := by native_decide

def shflExited : String :=
  "name lane 1 exits at once; lane 0's shfl.sync.idx of mask 0xffffffff completes, reading its own value\nexpect allowed\nprogram clean\nblock 2\ndecl .global .u32 y;\nthread 0 0\n  mov.u32 %r1, 5;\n  shfl.sync.idx.b32 %r2|%p1, %r1, 0, 0x1f, 0xffffffff;\n  st.global.u32 [y], %r2;\nthread 0 1\n  exit;\nfinal y = 5\n"

/-- Lane 1 exits at once; lane 0's `shfl.sync` of the full mask waits for it for good: a hang where PTX releases
(S:17324–17326) and the machines do (T1163, T1166); the file's `allowed` holds by the hang. Wrong reading separated: an
exited lane counted as arrived (`reset`: clean, lane 0 reading its own value). -/
theorem shfl_exited_hangs : summary shflExited = some (["hang"], false) := by native_decide

def shflHolds : String :=
  "name lane 1 spins on a flag lane 0 sets after its shfl.sync of mask 0xffffffff: lane 0 waits for lane 1's meeting or exit, a hang\nexpect bad\nblock 2\ndecl .global .u32 flag;\nthread 0 0\n  mov.u32 %r1, 5;\n  shfl.sync.idx.b32 %r2|%p1, %r1, 0, 0x1f, 0xffffffff;\n  st.relaxed.gpu.global.u32 [flag], 1;\nthread 0 1\n  L:\n  ld.relaxed.gpu.global.u32 %r3, [flag];\n  setp.eq.u32 %p2, %r3, 0;\n  @%p2 bra L;\n"

/-- Lane 1 neither meets nor exits until lane 0 sets a flag after its `shfl.sync`: a hang. Wrong reading separated: an
instance waiting only for the lanes that meet it. -/
theorem shfl_nonexited_holds : summary shflHolds = some (["hang"], false) := by native_decide

def electReelect : String :=
  "name Two elect.sync encounters with the same full membermask 0xffffffff in one run, with first leader lane 0 exiting between them: encounter 1 elects 0 and encounter 2 elects 1\nrecords T037; hardware/index/collectives-warp.md:5; F-collectives-3; PTX S:28672-28692\nstatus HW+ · B (T037: changed_live_leader = 20/20 launches when the first elected leader exited between two full-mask elect.sync encounters in one run)\nnote Unlike reset's single-election elect-sync-after-lane-0-exits-elects-lane-1, T037 runs two elect.sync instructions with the same literal 0xffffffff mask in one run and exits the first leader between them, refuting a single run-wide leader per literal mask. Here the second encounter hangs, its mask holding the exited lane 0, which arrives nowhere (D-EX): bad [hang], which keeps the allowed expectation. The two lanes share one body, so each elect.sync is one line for both (D-WARP).\nexpect allowed\nblock 2\ndecl .global .u32 first_leader;\ndecl .global .u32 second_leader;\ndecl .global .u32 second_pred;\nthread 0 0\n  JOIN:\n  elect.sync %r1|%p1, 0xffffffff;\n  @%p1 exit;\n  elect.sync %r2|%p2, 0xffffffff;\n  selp.u32 %r3, 1, 0, %p2;\n  st.global.u32 [first_leader], %r1;\n  st.global.u32 [second_leader], %r2;\n  st.global.u32 [second_pred], %r3;\nthread 0 1\n  bra JOIN;\nfinal first_leader = 0\nfinal second_leader = 1\nfinal second_pred = 1\n"

/-- T037 (B300): the first leader exits between two full-mask `elect.sync`; the second waits for the exited lane for
good: a hang, so the machine's re-election is not admitted, and the file's `allowed` holds by the hang. Wrong reading
separated: an exit counted as an arrival (a re-election admitted). -/
theorem elect_reelect_hangs : summary electReelect 512 = some (["hang"], false) := by native_decide

/-! ## A lane's `n`-th meeting meets its mates' `n`-th, at one line (D-WARP) -/

def twoInstructions : String :=
  "name Mismatched full-mask vote and shuffle at the lanes' first meetings\nrecords PTX S:17324-17326, S:28382-28384; T885/T886, hardware/index/collectives.md:8.\nnote Reduction of litmus/collectives/vote-ballot-against-shfl-idx-family-mismatch-hangs.litmus with a final store marking completion, on the full membermask (D-WARP). Each lane's first meeting is at another instruction.\nexpect forbidden\nprogram bad\nblock 2\ndecl .global .u8 done;\nthread 0 0\n  setp.eq.u32 %p0, 0, 0;\n  vote.sync.ballot.b32 %r0, %p0, 0xffffffff;\n  st.global.u8 [done], 1;\nthread 0 1\n  mov.u32 %r0, 2;\n  shfl.sync.idx.b32 %r1, %r0, 1, 31, 0xffffffff;\nfinal done:1 = 1\n"

/-- T885/T886: lane 0's first meeting is a `vote.sync.ballot`, lane 1's a `shfl.sync.idx`, at two lines: the meeting
faults (`MeetOk`), bad [undefined], which admits every outcome, the file's forbidden one too. Wrong readings separated:
lanes meeting by count alone (clean), a meeting that holds nothing after it (`reset`: the outcome admitted, clean). -/
theorem two_instructions_undefined : summary twoInstructions = some (["undefined"], true) := by native_decide

def oneLine : String :=
  "name Full-mask vote at one line, two lanes sharing its body\nrecords PTX S:28382-28384; control for two-instructions\nexpect allowed\nprogram clean\nblock 2\ndecl .global .u8 done;\nthread 0 0\n  JOIN:\n  setp.eq.u32 %p0, 0, 0;\n  vote.sync.ballot.b32 %r0, %p0, 0xffffffff;\n  mov.u32 %r1, %tid.x;\n  setp.eq.u32 %p1, %r1, 0;\n  @%p1 st.global.u8 [done], %r0;\nthread 0 1\n  bra JOIN;\nfinal done:1 = 3\n"

/-- Its control: both lanes at one `vote.sync.ballot` line: clean, the ballot holding both lanes' bits. -/
theorem one_line_meets : summary oneLine = some ([], true) := by native_decide

def branches : String :=
  "name Lane 0 branches to a vote.sync, lane 1 falls through to a shfl.sync, both full-mask, in one body\nrecords PTX S:17324-17326, S:28382-28384.\nexpect bad\nblock 2\ndecl .global .u32 y;\nthread 0 0\n  B:\n  mov.u32 %r1, %tid.x;\n  setp.eq.u32 %p0, %r1, 0;\n  @%p0 bra V;\n  shfl.sync.idx.b32 %r2, %r1, 0, 0x1f, 0xffffffff;\n  bra E;\n  V:\n  vote.sync.ballot.b32 %r2, %p0, 0xffffffff;\n  E:\n  st.global.u32 [y], %r2;\nthread 0 1\n  bra B;\n"

/-- The same within one body: the lanes' first meetings are a `vote.sync` and a `shfl.sync` on two branches, two lines:
bad [undefined]. Wrong reading separated: lanes of one body meeting at whatever line each reaches. -/
theorem branches_undefined : (summary branches).map (·.1) = some ["undefined"] := by native_decide

def loopThree : String :=
  "name One shfl.sync line run three times by two lanes in a loop; lane 0 sums lane 1's values\nrecords PTX S:17324-17326.\nexpect allowed\nprogram clean\nblock 2\ndecl .global .u32 y;\nthread 0 0\n  B:\n  mov.u32 %r1, %tid.x;\n  mov.u32 %r3, 0;\n  mov.u32 %r4, 0;\n  L:\n  add.u32 %r1, %r1, 10;\n  shfl.sync.idx.b32 %r2, %r1, 1, 0x1f, 0xffffffff;\n  add.u32 %r4, %r4, %r2;\n  add.u32 %r3, %r3, 1;\n  setp.lt.u32 %p0, %r3, 3;\n  @%p0 bra L;\n  setp.eq.u32 %p1, %r1, 30;\n  @%p1 st.global.u32 [y], %r4;\nthread 0 1\n  bra B;\nfinal y = 63\n"

/-- Lanes 0 and 1 run one `shfl.sync.idx` line three times; each lane's `n`-th run meets the other's `n`-th, so lane 0
reads lane 1's 11, 21 and 31: clean, `y = 63` admitted. -/
theorem loop_three : summary loopThree = some ([], true) := by native_decide

/-- Its twin: `y = 60`, lane 0's own values, or any other sum, is not admitted. Wrong reading separated: a lane's runs
meeting its mate's out of order (one instance per line). -/
theorem loop_three_values : summary (loopThree.replace "final y = 63" "final y = 60") = some ([], false) := by native_decide

def barrierIds : String :=
  "name A warp's lanes name two CTA barriers at one bar.sync line through a register id\nrecords PTX S:26702-26703 (the instruction marks its warp's arrival at the barrier)\nnote Lanes 0 and 33 compute barrier 1, lanes 1 and 32 barrier 2, each with count 32, so each barrier's phase could fill with one lane of each warp.\nexpect bad\nblock 64\ndecl .global .u32 x;\nthread 0 0\n  B:\n  mov.u32 %r1, %tid.x;\n  shr.u32 %r2, %r1, 5;\n  xor.b32 %r3, %r1, %r2;\n  and.b32 %r4, %r3, 1;\n  add.u32 %r5, %r4, 1;\n  bar.sync %r5, 32;\n  setp.eq.u32 %p0, %r1, 0;\n  @%p0 st.global.u32 [x], 1;\nthread 0 1\n  bra B;\nthread 0 32\n  bra B;\nthread 0 33\n  bra B;\nfinal x = 1\n"

/-- Each warp's two lanes name barriers 1 and 2 at one line: one warp meeting, two barriers, so the meeting faults
(`ArgOk`): bad [undefined], the warp's one arrival (S:26702–26703) having no one barrier. Wrong reading separated: a
barrier's warp meeting that ignores the barrier its lanes name (each phase filled by one lane of each warp: clean). -/
theorem barrier_ids_undefined : (summary barrierIds).map (·.1) = some ["undefined"] := by native_decide

def countedMixed : String :=
  "name A warp split across arrive and sync of the same counted barrier stalls\nrecords T089 variant 1, hardware/index/collectives-aligned.md:5; PTX S:26702-26707, S:26739-26749\nstatus HW+ B300, T089 variant 1 hung with last_progress_mark=0 while variants 0 and 3 completed\nnote Keep the non-aligned spellings, barrier number 0, count 64, the two halves of warp 0 and a syncing warp 1. Reduce to their first round with one lane per half and one lane in warp 1. The marker stands for warp 1's progress, and the calibrated delay and payload are omitted.\nexpect forbidden\nprogram bad\nblock 64\ndecl .global .u8 passed;\nthread 0 0\n  barrier.arrive 0, 64;\nthread 0 16\n  barrier.sync 0, 64;\nthread 0 32\n  barrier.sync 0, 64;\n  st.global.u8 [passed], 1;\nfinal passed:1 = 1\n"

/-- T089 variant 1 (a B300 hang): warp 0's lanes split across `barrier.arrive 0, 64` and `barrier.sync 0, 64`, two
lines: bad [undefined], which admits the file's forbidden outcome too. Wrong reading separated: one warp meeting for
both lines (`reset`: clean, the outcome admitted). -/
theorem counted_mixed_undefined : summary countedMixed = some (["undefined"], true) := by native_decide

def countedSame : String :=
  "name A warp split across two counted sync sites completes as one arrival\nrecords T089 variant 0, hardware/index/collectives-aligned.md:5; PTX S:26702-26707, S:26739-26749\nstatus HW+ B300, T089 variant 0 completed 378,880,000 checks with zero data errors\nnote Keep the non-aligned spellings, barrier number 0, count 64, the two halves of warp 0 and a syncing warp 1. Reduce to their first round with one lane per half and one lane in warp 1. The marker stands for warp 1's progress, and the calibrated delay and payload are omitted.\nexpect allowed\nprogram clean\nblock 64\ndecl .global .u8 passed;\nthread 0 0\n  barrier.sync 0, 64;\nthread 0 16\n  barrier.sync 0, 64;\nthread 0 32\n  barrier.sync 0, 64;\n  st.global.u8 [passed], 1;\nfinal passed:1 = 1\n"

/-- T089 variant 0 (completed on the B300): warp 0's lanes at two `barrier.sync 0, 64` lines, not aligned, which PTX
allows (S:26739–26746): bad [undefined], D-WARP's price; the file's `allowed`
holds, an undefined program admitting every outcome. -/
theorem counted_two_sites_undefined : summary countedSame = some (["undefined"], true) := by native_decide

def alignedTwo : String :=
  "name Two live warps join the same omitted-count bar.sync at different unguarded sites\nrecords PTX S:26734-26737, S:26755; compare collectives/aligned-bar-sync-two-warps-two-sites-undefined.litmus\nnote The per-warp dispatch selects two different instructions in one CTA. Each barrier instruction itself is unguarded, so a failed guard on the instruction cannot report the alignment fault. Only one lane per warp is present in this litmus placement.\nexpect allowed\nblock 64\nthread 0 0\n  bar.sync 0;\nthread 0 32\n  bar.sync 0;\n"

/-- Two warps at two unguarded `bar.sync 0` lines meet at one phase, lines being compared within the warp alone
(`MeetOk`): clean, the outcome admitted, where S:26734–26737 read across the CTA calls the program undefined. The B300
completes such a barrier every time (T1506). -/
theorem aligned_two_sites_open : summary alignedTwo = some ([], true) := by native_decide

def alignedOne : String :=
  "name Two live warps join the same omitted-count bar.sync at one unguarded site\nrecords PTX S:26734-26737, S:26755\nnote Control for aligned-two-unguarded-sites. Both warps execute the same instruction.\nexpect allowed\nprogram clean\nblock 64\nthread 0 0\n  JOIN:\n  bar.sync 0;\n  exit;\nthread 0 32\n  bra JOIN;\n"

/-- Its control: both warps at one line: clean, the outcome admitted. -/
theorem aligned_one_site : summary alignedOne = some ([], true) := by native_decide

def guardUniform : String :=
  "name both warps skip a guarded bar.sync 0 whose guard is false for every thread; warp 0's thread then stores\nrecords PTX S:26734-26737 (a guard evaluated identically by every thread of the CTA)\nexpect allowed\nprogram clean\nblock 64\ndecl .global .u32 x;\nthread 0 0\n  setp.eq.u32 %p0, 0, 1;\n  @%p0 bar.sync 0;\n  st.global.u32 [x], 1;\nthread 0 32\n  setp.eq.u32 %p0, 0, 1;\n  @%p0 bar.sync 0;\nfinal x = 1\n"

/-- A guarded `bar.sync 0` whose guard fails for every thread: no thread joins and both go on (S:26734–26737: a
condition all threads evaluate identically): clean, the outcome admitted. Wrong reading separated: a guarded `.aligned`
instruction whose guard fails undefined (the layer before's D-AG: `bad [undefined]`). -/
theorem guard_false_uniform : summary guardUniform = some ([], true) := by native_decide

def guardSplit : String :=
  "name warp 0 skips a guarded bar.sync 0, warp 1 executes it: warp 1 waits for warp 0 for good\nrecords PTX S:26734-26737 (the guard differs between the CTA's threads: undefined)\nexpect bad\nblock 64\ndecl .global .u32 x;\nthread 0 0\n  setp.eq.u32 %p0, 0, 1;\n  @%p0 bar.sync 0;\nthread 0 32\n  setp.eq.u32 %p0, 0, 0;\n  @%p0 bar.sync 0;\n  st.global.u32 [x], 1;\nfinal x = 1\n"

/-- The guard fails for warp 0 alone: warp 1 waits for it for good, a hang where PTX calls the program undefined
(S:26734–26737). Wrong reading separated: a lane whose guard fails counted as arrived (clean). -/
theorem guard_false_split_hangs : summary guardSplit = some (["hang"], false) := by native_decide

/-! ## The leader -/

def electStable : String :=
  "name variant: two elect.sync lines in sequence with mask 0xffffffff, two lanes sharing one body\nrecords PTX S:28680-28692 (a check variant)\nexpect allowed\nprogram clean\nblock 2\ndecl .global .u8 first;\ndecl .global .u8 second;\nthread 0 0\n  JOIN:\n  mov.u32 %r2, %tid.x;\n  setp.eq.u32 %p2, %r2, 0;\n  elect.sync %r1|%p1, 0xffffffff;\n  @%p2 st.global.u8 [first], %r1;\n  elect.sync %r3|%p3, 0xffffffff;\n  @%p2 st.global.u8 [second], %r3;\nthread 0 1\n  bra JOIN;\nfinal first:1 = 0\nfinal second:1 = 0\n"

/-- Lanes 0 and 1 run two `elect.sync` of the full mask at shared lines; the second elects the first's leader
(`Env.leader`, S:28688–28689): clean, the stable outcome admitted. -/
theorem elect_stable : summary electStable 512 = some ([], true) := by native_decide

def electSwitch : String :=
  "name variant: two elect.sync lines, the leader switches (forbidden by S:28688-28689)\nrecords PTX S:28680-28692 (a check variant)\nexpect forbidden\nprogram clean\nblock 2\ndecl .global .u8 first;\ndecl .global .u8 second;\nthread 0 0\n  JOIN:\n  mov.u32 %r2, %tid.x;\n  setp.eq.u32 %p2, %r2, 0;\n  elect.sync %r1|%p1, 0xffffffff;\n  @%p2 st.global.u8 [first], %r1;\n  elect.sync %r3|%p3, 0xffffffff;\n  @%p2 st.global.u8 [second], %r3;\nthread 0 1\n  bra JOIN;\nfinal first:1 = 0\nfinal second:1 = 1\n"

/-- Its twin: the second electing the other live lane is forbidden, the program clean. Wrong reading separated: a leader
chosen afresh per instance (the layer before's D-EL: the outcome admitted). -/
theorem elect_switch_forbidden : summary electSwitch 512 = some ([], false) := by native_decide

def electLane1 : String :=
  "name Lane 1, where it is the leader, stores what another CTA loads\nrecords PTX S:28680-28689\nstatus PTX\nnote either lane may be the leader\nexpect bad [race]\ngrid 2\nblock 2\ndecl .global .u32 d;\nthread 0 0\n  bra L;\n  L:\n  elect.sync %r0|%p0, 0xffffffff;\n  setp.eq.u32 %p1, %r0, 1;\n  @%p1 st.global.u32 [d], 1;\n  exit;\nthread 0 1\n  bra L;\nthread 1 0\n  ld.global.u32 %r1, [d];\n"

/-- A race only where lane 1 leads: the checker tries each lane as the leader (`Env.leader`). Wrong reading separated: the
lowest lane always leads (clean). -/
theorem elect_lane1_races : (summary electLane1 512).map (·.1) = some ["race"] := by native_decide

private def electComputed : String :=
  "name A trap only where lane 1 leads under a membermask that the program computes\nexpect bad [undefined]\nblock 2\n" ++
    "thread 0 0\n  JOIN:\n  mov.u32 %r1, 1;\n  add.u32 %r1, %r1, 2;\n  elect.sync %r2|%p2, %r1;\n  mov.u32 %r7, %tid.x;\n" ++
    "  setp.eq.u32 %p3, %r7, 1;\n  and.pred %p4, %p2, %p3;\n  @%p4 trap;\nthread 0 1\n  bra JOIN;\n"

/-- The checker tries each leader under a mask read from a register too. Wrong reading separated: only masks that the text
writes out (clean). -/
theorem elect_computed_mask : (summary electComputed).map (·.1) = some ["undefined"] := by native_decide

private def electTwo (lane₁ lane₂ : Nat) : String :=
  "name A trap only where one lane leads under one computed membermask and another under a second\nexpect bad [undefined]\n" ++
    "block 2\nthread 0 0\n  JOIN:\n  mov.u32 %r1, 1;\n  add.u32 %r3, %r1, 2;\n  add.u32 %r4, %r1, 6;\n" ++
    s!"  elect.sync %r5|%p5, %r3;\n  elect.sync %r6|%p6, %r4;\n  setp.eq.u32 %p1, %r5, {lane₁};\n" ++
    s!"  setp.eq.u32 %p2, %r6, {lane₂};\n  and.pred %p3, %p1, %p2;\n  @%p3 trap;\nthread 0 1\n  bra JOIN;\n"

/-- Two masks that the program computes, 3 and 7, name the same two lanes and elect each its own leader (S:28680–28692):
the checker tries each pair. Wrong reading separated: one leader under every computed mask (the first two clean). The last
is clean, as no lane 2 leads. -/
theorem elect_two_masks : [(0, 1), (1, 0), (1, 1), (0, 2)].map (fun (i, j) => (summary (electTwo i j)).map (·.1)) =
    [some ["undefined"], some ["undefined"], some ["undefined"], some []] := by native_decide

/-! ## What a rendezvous orders -/

def voteFences : String :=
  "name Vote does not provide the observation that two CTA fences need\nrecords PTX S:7116-7119, S:7147-7202, S:7247-7257, S:7278-7280, S:28372-28419\nstatus PTX\nnote The two lanes rendezvous in vote.sync. Neither observes a memory access by the other. The non-atomic payload accesses race despite the fences.\nexpect bad\nblock 2\ndecl .global .u8 data;\nthread 0 0\n  JOIN:\n  mov.u32 %r2, %tid.x;\n  setp.eq.u32 %p2, %r2, 0;\n  @%p2 st.global.u8 [data], 1;\n  @%p2 fence.acq_rel.cta;\n  setp.eq.u32 %p0, 0, 0;\n  vote.sync.ballot.b32 %r1, %p0, 0xffffffff;\n  @!%p2 fence.acq_rel.cta;\n  @!%p2 ld.global.u8 %r0, [data];\nthread 0 1\n  bra JOIN;\nreads 1 0\n"

/-- probe, its lanes in one body: lane 0 stores, runs `fence.acq_rel.cta` and `vote.sync`; lane 1 runs
`vote.sync`, the fence and the load. A warp collective's word accesses are weak (`syncEvs`), so neither fence meets a strong access of the other
lane (S:7174–7202) and the accesses race. Wrong reading separated: a strong arrival and wait at the instance's word
(P: clean). -/
theorem vote_fences_race : summary voteFences = some (["race"], true) := by native_decide

def electFences : String :=
  "name Election does not provide the observation that two CTA fences need\nrecords PTX S:7116-7119, S:7147-7202, S:7247-7257, S:7278-7280, S:28672-28692\nstatus PTX\nnote The two lanes rendezvous in elect.sync. Neither observes a memory access by the other. The non-atomic payload accesses race despite the fences.\nexpect bad\nblock 2\ndecl .global .u8 data;\nthread 0 0\n  JOIN:\n  mov.u32 %r2, %tid.x;\n  setp.eq.u32 %p2, %r2, 0;\n  @%p2 st.global.u8 [data], 1;\n  @%p2 fence.acq_rel.cta;\n  elect.sync %r1|%p0, 0xffffffff;\n  @!%p2 fence.acq_rel.cta;\n  @!%p2 ld.global.u8 %r0, [data];\nthread 0 1\n  bra JOIN;\nreads 1 0\n"

/-- The same through `elect.sync` (P: clean). -/
theorem elect_fences_race : summary electFences = some (["race"], true) := by native_decide

def countedArriveFences : String :=
  "name Counted arrival's own-warp gate supplies no memory handoff to CTA fences\nrecords PTX S:7116-7119, S:7174-7202, S:7273-7280, S:26702-26722; T095 for the counted exited-warp rule\nstatus PTX, with the counted missing credit documented by T095\nnote Warp 0 has two represented lanes. Neither executes a barrier sync or a memory read that can head an acquire pattern with its fence. Warp 1 exits and the explicit count of 64 stays short.\nexpect bad\nblock 33\ndecl .global .u8 data;\nthread 0 0\n  JOIN:\n  mov.u32 %r2, %tid.x;\n  setp.eq.u32 %p2, %r2, 0;\n  @%p2 st.global.u8 [data], 1;\n  @%p2 fence.acq_rel.cta;\n  barrier.arrive 0, 64;\n  @!%p2 fence.acq_rel.cta;\n  @!%p2 ld.global.u8 %r0, [data];\nthread 0 1\n  bra JOIN;\nthread 0 32\n  exit;\nreads 1 0\n"

/-- probe: warp 0's two lanes meet at one `barrier.arrive 0, 64` line with fences around it; warp 1 exits, so the
count stays short, and the warp's rendezvous, weak, gives the fences no observation: a race. Wrong reading separated: a
counted arrival's warp rendezvous ordering memory (P: clean). -/
theorem counted_arrive_fences_race : summary countedArriveFences = some (["race"], true) := by native_decide

def warpBarPublishes : String :=
  "name A warp barrier publishes a payload\nrecords PTX S:26852-26863; publication control for vote-fences-race\nstatus PTX\nnote Replace vote and the fences with the warp barrier that orders participating lanes' memory.\nexpect forbidden\nprogram clean\nblock 2\ndecl .global .u8 data;\nthread 0 0\n  JOIN:\n  mov.u32 %r2, %tid.x;\n  setp.eq.u32 %p2, %r2, 0;\n  @%p2 st.global.u8 [data], 1;\n  bar.warp.sync 0xffffffff;\n  @!%p2 ld.global.u8 %r0, [data];\nthread 0 1\n  bra JOIN;\nreads 1 0\n"

/-- Control: `bar.warp.sync` in place of the vote and the fences releases and acquires at its word (S:26861–26863):
the load reads 1, never 0. Wrong reading separated: every warp rendezvous weak. -/
theorem warp_bar_publishes : summary warpBarPublishes = some ([], false) := by native_decide

def countedArrivePublishes : String :=
  "name warp 0's thread stores, then barrier.arrive 0, 64; warp 1's thread barrier.sync 0, 64, then loads: the barrier orders\nrecords PTX S:26702-26722 (arrive releases, sync acquires); control for counted-arrive-fences-race\nexpect forbidden\nprogram clean\nblock 33\ndecl .global .u8 data;\nthread 0 0\n  st.global.u8 [data], 1;\n  barrier.arrive 0, 64;\nthread 0 32\n  barrier.sync 0, 64;\n  ld.global.u8 %r0, [data];\nreads 1 0\n"

/-- Control: warp 0's `barrier.arrive 0, 64` joins the phase warp 1's `barrier.sync 0, 64` waits for, so it
synchronizes with the wait (`barEvs`, S:7273–7274, S:26712–26716): the load reads 1, never 0. -/
theorem counted_arrive_publishes : summary countedArrivePublishes = some ([], false) := by native_decide

/-! ## A CTA barrier's phases (`Upd.bar`, D-OBJ) and its operands in registers -/

def phaseRepeat : String :=
  "name An ID reused by a disjoint warp does not publish from the earlier phase\nrecords PTX S:26709-26716 S:7273-7276\nnote One listed lane per warp. Each warp fills a 64-count phase with a nonblocking arrival and a synchronizing arrival (duplicate warp credits per T895). A relaxed flag delays the second phase without publishing x. Plain accesses to x are a race.\nexpect bad\nblock 33\ndecl .global .u32 x;\ndecl .global .u32 flag;\nthread 0 0\n  st.global.u32 [x], 9;\n  barrier.arrive 1, 64;\n  barrier.sync 1, 64;\n  st.relaxed.cta.global.u32 [flag], 1;\nthread 0 32\n  WAIT:\n  ld.relaxed.cta.global.u32 %r0, [flag];\n  setp.ne.u32 %p0, %r0, 0;\n  @!%p0 bra WAIT;\n  barrier.arrive 1, 64;\n  barrier.sync 1, 64;\n  ld.global.u32 %r1, [x];\n"

/-- Each warp fills a 64-count phase of barrier 1 by itself, with an arrive and a sync (two warp credits, T895); warp 1
arrives only after warp 0's relaxed flag, so warp 0's arrivals join one phase and warp 1's the next, at one word. The
word's history runs across the reset (D-OBJ, `barEvs`): warp 1's arrivals read after warp 0's, so warp 0's releasing
arrival synchronizes with warp 1's acquiring wait and the plain accesses to `x` do not race: clean, where PTX's
S:26709–26716 read per phase calls them a race (the open corner D-OBJ names; its litmus file
`litmus/collectives/counted-barrier-later-phase-does-not-publish`, unseen). Other reading separated: an arrival that
synchronizes with the waits of its own phase alone (bad [race]). -/
theorem phase_repeat_publishes : summary phaseRepeat = some ([], true) := by native_decide

def samePhase : String :=
  "name A CTA barrier publishes to another warp in the same phase\nrecords PTX S:26712-26716\nexpect forbidden\nprogram clean\nblock 33\ndecl .global .u32 x;\nthread 0 0\n  st.global.u32 [x], 9;\n  barrier.arrive 1, 64;\nthread 0 32\n  barrier.sync 1, 64;\n  ld.global.u32 %r1, [x];\nreads 1 0\n"

/-- The other side: warp 0 arrives in the phase warp 1's sync completes, so its store is published: clean, reading 0
forbidden. Wrong reading separated: a barrier that orders nothing (the outcome admitted). -/
theorem same_phase_publishes : summary samePhase = some ([], false) := by native_decide

def phaseOnce : String :=
  "name An ID reused by a disjoint warp does not publish from the earlier phase\nrecords PTX S:26709-26716 S:7273-7276\nnote One listed lane per warp. Each warp independently fills a 32-count phase. A relaxed flag delays the second phase without publishing x. Plain accesses to x are a race.\nexpect bad\nblock 33\ndecl .global .u32 x;\ndecl .global .u32 flag;\nthread 0 0\n  st.global.u32 [x], 9;\n  barrier.sync 1, 32;\n  st.relaxed.cta.global.u32 [flag], 1;\nthread 0 32\n  WAIT:\n  ld.relaxed.cta.global.u32 %r0, [flag];\n  setp.ne.u32 %p0, %r0, 0;\n  @!%p0 bra WAIT;\n  barrier.sync 1, 32;\n  ld.global.u32 %r1, [x];\n"

/-- The same with one `barrier.sync 1, 32` per warp, each warp completing a phase alone: clean, as `phase_repeat_publishes`
(D-OBJ's open corner; read per phase, bad [race]). -/
theorem phase_once_publishes : summary phaseOnce = some ([], true) := by native_decide

def laterPhase : String :=
  "name A later phase's arrival does not publish to an earlier phase's wait\nrecords PTX S:26709-26716 S:7273-7276\nnote One listed lane per warp. Each warp completes a 32-count phase alone, warp 1 storing x before its sync, warp 0 loading x after its own. Where warp 0's phase is first, its wait reads its own arrival's state and nothing orders the store before the load.\nexpect bad\nblock 33\ndecl .global .u32 x;\nthread 0 0\n  barrier.sync 1, 32;\n  ld.global.u32 %r1, [x];\nthread 0 32\n  st.global.u32 [x], 9;\n  barrier.sync 1, 32;\n"

/-- The other side of D-OBJ: an arrival synchronizes only with a wait reading the word after it. Where warp 0's phase
comes first its wait reads its own arrival's state, before warp 1's arrival, so warp 1's store and warp 0's load race:
bad [race]. Wrong reading separated: every arrival at a barrier synchronizing with every wait at it, in either order
(S:7273–7274 without the word's order: clean). -/
theorem later_phase_races : summary laterPhase = some (["race"], true) := by native_decide

def warPhase : String :=
  "name WAR: an earlier phase's load is not ordered before a later phase's store by a non-participant\nrecords PTX S:26709-26716 S:7273-7276\nnote Warp 0 loads x, then completes a 32-count phase alone and publishes a relaxed flag; warp 1 polls the flag, completes the next phase alone, then stores x. Nothing releases the flag, so the load and the store race.\nexpect bad\nblock 33\ndecl .global .u32 x;\ndecl .global .u32 flag;\nthread 0 0\n  ld.global.u32 %r1, [x];\n  barrier.sync 1, 32;\n  st.relaxed.cta.global.u32 [flag], 1;\nthread 0 32\n  WAIT:\n  ld.relaxed.cta.global.u32 %r0, [flag];\n  setp.ne.u32 %p0, %r0, 0;\n  @!%p0 bra WAIT;\n  barrier.sync 1, 32;\n  st.global.u32 [x], 9;\n"

/-- `phase_once_publishes` with the accesses reversed: warp 0 loads `x` before its phase, warp 1 stores it after the next
phase. Warp 0's releasing arrival synchronizes with warp 1's acquiring wait (D-OBJ), so the load is ordered before the
store: clean, where PTX's S:26709–26716 read per phase calls them a race. D-OBJ's
open corner in the load-to-store direction, which T1468 (a store before round A, a load after round B) does not test. -/
theorem war_phase_publishes : summary warPhase = some ([], true) := by native_decide

def lifetimePhase : String :=
  "name Cross-phase CTA barrier hides a peer-lifetime fault\nrecords PTX S:1666-1669 S:26709-26716 S:7273-7276\nnote Rank 1's warp 0 stores into rank 0's shared memory, completes a 32-count phase of barrier 1 alone and publishes a relaxed flag; rank 1's warp 1 polls it, completes the next phase alone and releases flag2 at cluster scope; rank 0 acquires flag2 and exits. Nothing orders the remote store before rank 0's exit by PTX (warp 1 is no participant of warp 0's phase).\nexpect bad\ngrid 2\ncluster 2\nblock 33\ndecl .global .u32 go;\ndecl .global .u32 flag;\ndecl .global .u32 flag2;\nlocal .shared .u32 s;\nthread 0 0\n  st.release.cluster.global.u32 [go], 1;\n  W2:\n  ld.acquire.cluster.global.u32 %r0, [flag2];\n  setp.ne.u32 %p0, %r0, 0;\n  @!%p0 bra W2;\nthread 1 0\n  W0:\n  ld.acquire.cluster.global.u32 %r0, [go];\n  setp.ne.u32 %p0, %r0, 0;\n  @!%p0 bra W0;\n  mov.u32 %r4, s;\n  mapa.shared::cluster.u32 %r5, %r4, 0;\n  mov.u32 %r1, 7;\n  st.shared::cluster.u32 [%r5], %r1;\n  barrier.sync 1, 32;\n  st.relaxed.cta.global.u32 [flag], 1;\nthread 1 32\n  W1:\n  ld.relaxed.cta.global.u32 %r0, [flag];\n  setp.ne.u32 %p0, %r0, 0;\n  @!%p0 bra W1;\n  barrier.sync 1, 32;\n  st.release.cluster.global.u32 [flag2], 1;\n"

/-- The corner hides a fault, not only a race: rank 1's remote store into rank 0's shared memory is ordered before rank 0's
exit only through warp 0's arrival reaching warp 1's later phase (D-OBJ) and warp 1's cluster-scope release of `flag2`,
so the model finds no peer-lifetime fault: clean, where PTX (S:1666–1669, the store may land after rank 0 exited; T734
shows the hardware fault) read per phase calls it bad. D-OBJ's open corner. -/
theorem lifetime_phase_hidden : summary lifetimePhase = some ([], true) := by native_decide

def distinctId : String :=
  "name Distinct IDs retain the race with repeated warp credits\nrecords PTX S:26709-26716 S:7273-7276\nnote One listed lane per warp. Each warp fills a 64-count phase with a nonblocking arrival and a synchronizing arrival (duplicate warp credits per T895). A relaxed flag delays the second phase without publishing x. Plain accesses to x are a race.\nexpect bad\nblock 33\ndecl .global .u32 x;\ndecl .global .u32 flag;\nthread 0 0\n  st.global.u32 [x], 9;\n  barrier.arrive 1, 64;\n  barrier.sync 1, 64;\n  st.relaxed.cta.global.u32 [flag], 1;\nthread 0 32\n  WAIT:\n  ld.relaxed.cta.global.u32 %r0, [flag];\n  setp.ne.u32 %p0, %r0, 0;\n  @!%p0 bra WAIT;\n  barrier.arrive 2, 64;\n  barrier.sync 2, 64;\n  ld.global.u32 %r1, [x];\n"

/-- Two ids are two words (`Env.bar`), so the same program with warp 1 at barrier 2 races too (as at base). -/
theorem distinct_id_races : summary distinctId = some (["race"], true) := by native_decide

def regIdCount : String :=
  "name Register ID and count match equal immediate operands at execution\nrecords PTX S:26691-26707\nexpect forbidden\nprogram clean\nblock 33\ndecl .global .u32 x;\nthread 0 0\n  mov.u32 %r0, 2;\n  mov.u32 %r1, 64;\n  st.global.u32 [x], 9;\n  barrier.arrive %r0, %r1;\nthread 0 32\n  barrier.sync 2, 64;\n  ld.global.u32 %r1, [x];\nreads 1 0\n"

/-- An id and a count in registers are read at the step (S:26692, S:26694): `barrier.arrive %r0, %r1` holding 2 and 64
joins the phase `barrier.sync 2, 64` completes, so the store is published: clean, reading 0 forbidden. Wrong reading
separated: a barrier named by its register rather than its value (two words, a race) (base: refused). -/
theorem reg_id_count : summary regIdCount = some ([], false) := by native_decide

def zeroSync : String :=
  "name Runtime zero count on a CTA sync has the effect of the omitted count\nrecords T894; PTX S:26691-26707\nexpect forbidden\nprogram clean\nblock 33\ndecl .global .u32 x;\nthread 0 0\n  mov.u32 %r0, 0;\n  st.global.u32 [x], 9;\n  barrier.sync 2, %r0;\nthread 0 32\n  barrier.sync 2;\n  ld.global.u32 %r1, [x];\nreads 1 0\n"

/-- A count of 0 read at `barrier.sync` has the effect of the omitted count, the CTA's threads in whole warps
(`Env.barCount`: T894's reading, PTX giving 0 no meaning at `.sync`, S:26693–26696), and is the omitted count, so it
shares the omitted count's phase (`BarState.arrive`; T1509: ptxas encodes an omitted count as 0): clean, reading 0
forbidden. Wrong readings separated: 0 completing the phase at once (a race) (base: refused); the omission itself a
count of its own, apart from a runtime 0 (a hang). -/
theorem zero_sync : summary zeroSync = some ([], false) := by native_decide

def zeroBesideGiven : String :=
  "name A runtime count of 0 beside a given count in one phase\nrecords T894 T1509; PTX S:26693-26696 S:26739-26740\nexpect bad\nblock 33\ndecl .global .u32 out;\nthread 0 0\n  mov.u32 %r0, 0;\n  barrier.sync 1, %r0;\n  st.global.u32 [out], 9;\nthread 0 32\n  barrier.sync 1, 64;\nfinal out = 9\n"

/-- A count of 0 read at `barrier.sync` is the omitted count, so beside warp 1's given 64, the CTA's threads, it names
another count (`BarState.arrive`): bad [hang], as `omitted_beside_given`. Wrong reading separated: the count compared
by the threads it counts (clean, `out = 9` admitted; base). -/
theorem zero_beside_given : summary zeroBesideGiven = some (["hang"], false) := by native_decide

def zeroArrive : String :=
  "name Zero is invalid for a nonblocking CTA arrival\nrecords T894; PTX S:26691-26707\nexpect bad\nblock 33\ndecl .global .u32 x;\nthread 0 0\n  mov.u32 %r0, 0;\n  st.global.u32 [x], 9;\n  barrier.arrive 2, %r0;\nthread 0 32\n  barrier.sync 2;\n  ld.global.u32 %r1, [x];\nreads 1 0\n"

/-- 0 has no meaning at `barrier.arrive` (S:26695–26696): the arrival has no step, undefined, and warp 1 waits for it for
good (`Prog.Hangs`: a thread rests at a line without a step), a hang (base: refused). -/
theorem zero_arrive : summary zeroArrive = some (["hang", "undefined"], true) := by native_decide

def idOutside : String :=
  "name A runtime ID of 16 is outside the sixteen-resource range\nrecords PTX S:26691-26707\nexpect bad\nblock 33\ndecl .global .u32 n = 64;\ndecl .global .u32 y;\nthread 0 0\n  mov.u32 %r0, 16;\n  barrier.arrive %r0, 64;\nthread 0 32\n  barrier.sync 1, 64;\n  st.global.u32 [y], 9;\nfinal y = 9\n"

/-- An id of 16 names no barrier (S:26691–26693): no step, undefined, and warp 1 waits for
good, as in `zero_arrive` (base: refused). -/
theorem id_outside : summary idOutside = some (["hang", "undefined"], true) := by native_decide

def countInvalid : String :=
  "name An invalid evaluated count faults\nrecords PTX S:26691-26707\nexpect bad\nblock 33\ndecl .global .u32 x;\nthread 0 0\n  mov.u32 %r0, 2;\n  mov.u32 %r1, 48;\n  st.global.u32 [x], 9;\n  barrier.arrive %r0, %r1;\nthread 0 32\n  barrier.sync 2, 64;\n  ld.global.u32 %r1, [x];\nreads 1 0\n"

/-- A count of 48 is no multiple of the warp size (S:26695): no step, undefined, and warp 1 waits for good, as in
`zero_arrive`. Wrong reading separated: a count rounded to whole warps (clean) (base: refused). -/
theorem count_invalid : summary countInvalid = some (["hang", "undefined"], true) := by native_decide

def countsNext : String :=
  "name Two warp phases at one ID use different counts\nrecords T896 T900; PTX S:26709-26710\nexpect allowed\nprogram clean\nblock 33\ndecl .global .u32 x;\ndecl .global .u32 out;\nthread 0 0\n  barrier.sync 1, 64;\n  barrier.sync 1, 32;\n  st.global.u32 [out], 1;\nthread 0 32\n  barrier.sync 1, 64;\n  st.global.u32 [x], 1;\nfinal out = 1\n"

/-- Two phases of barrier 1 with counts 64 and 32 (T896, T900): each phase keeps its own count, so warp 0's second sync
completes alone: clean, `out = 1` admitted. Wrong reading separated: one count per barrier (base: refused by name). -/
theorem counts_next_phase : summary countsNext = some ([], true) := by native_decide

def countConflict : String :=
  "name A different count arrives before the active 64-count phase can finish\nrecords PTX S:26691-26707 S:26739-26750\nnote The release flag puts warp 1's arrival after warp 0's nonblocking arrive. There are only two participating warps, and their counts disagree within the active phase.\nexpect bad\nblock 33\ndecl .global .u32 flag;\ndecl .global .u32 out;\nthread 0 0\n  barrier.arrive 1, 64;\n  st.release.cta.global.u32 [flag], 1;\nthread 0 32\n  SPIN:\n  ld.acquire.cta.global.u32 %r0, [flag];\n  setp.ne.u32 %p0, %r0, 0;\n  @!%p0 bra SPIN;\n  barrier.sync 1, 32;\n  st.global.u32 [out], 9;\nfinal out = 9\n"

/-- Within one phase, warp 0 arrives with 64 and warp 1 then with 32 (S:26739–26740): an arrival naming a count other
than its phase's is invalid (`BarState.arrive` gives no state), so warp 1's sync never passes its wait: bad [hang]
(base: refused). -/
theorem count_conflict_hangs : summary countConflict = some (["hang"], false) := by native_decide

def omittedBesideGiven : String :=
  "name An omitted count and a given one of the same threads in one phase\nrecords T1509; PTX S:26693-26694 S:26739-26740\nexpect bad\nblock 33\ndecl .global .u32 out;\nthread 0 0\n  barrier.sync 1;\n  st.global.u32 [out], 9;\nthread 0 32\n  barrier.sync 1, 64;\nfinal out = 9\n"

/-- In a CTA of two warps, warp 0 syncs at barrier 1 with the count omitted and warp 1 with the count 64, the CTA's
threads (S:26739–26740): an omitted count is a count of its own (`BarState.arrive`, the value 0), so the later arrival
gives no state and neither wait passes: bad [hang], as T1509's illegal instruction. Wrong reading separated: the
omitted count read as the CTA's 64 (clean, `out = 9` admitted; base). -/
theorem omitted_beside_given : summary omittedBesideGiven = some (["hang"], false) := by native_decide

def omittedAfterGiven : String :=
  "name A given count, then the omitted one, in separate phases\nrecords T1509; PTX S:26709-26710 S:26739-26740\nexpect allowed\nprogram clean\nblock 33\ndecl .global .u32 out;\nthread 0 0\n  barrier.sync 1, 64;\n  barrier.sync 1;\n  st.global.u32 [out], 9;\nthread 0 32\n  barrier.sync 1, 64;\n  barrier.sync 1;\nfinal out = 9\n"

/-- Both warps sync at barrier 1 with the count 64, then with the count omitted (T1509 `seq_w2`): each phase's arrivals
name one count, and the reset lets the next name another (S:26709–26710): clean, `out = 9` admitted. Wrong reading
separated: a barrier keeping one form across its phases (a hang or a refusal). -/
theorem omitted_after_given : summary omittedAfterGiven = some ([], true) := by native_decide

def straddle : String :=
  "name A second nonblocking arrival completes the phase before a different warp can reach it\nrecords T895; PTX S:26702-26716 S:26739-26750\nnote Listed lanes 0 and 1 represent warp 0; lane 32 represents warp 1. T895 counts each call by warp 0 as one full warp. A store after its second arrival signals warp 1 to join. Warp 1 must join phase 2 by itself, so it cannot complete a 64-count phase.\nexpect forbidden\nprogram bad\nblock 33\ndecl .global .u32 flag;\ndecl .global .u32 y;\nthread 0 0\n  JOIN:\n  mov.u32 %r2, %tid.x;\n  setp.eq.u32 %p2, %r2, 0;\n  barrier.arrive 1, 64;\n  barrier.arrive 1, 64;\n  @%p2 st.release.cta.global.u32 [flag], 1;\nthread 0 1\n  bra JOIN;\nthread 0 32\n  SPIN:\n  ld.acquire.cta.global.u32 %r0, [flag];\n  setp.ne.u32 %p0, %r0, 0;\n  @!%p0 bra SPIN;\n  barrier.sync 1, 64;\n  st.global.u32 [y], 9;\nfinal y = 9\n"

/-- The open corner (SURFACE): warp 0's lanes 0 and 1, sharing one body, arrive twice each before lane 0's flag, warp 1 waits for the flag and
syncs. A warp's arrival is a read-modify-write per lane here, so with more warp credits in flight than a phase counts,
one call's lanes may join two phases (lane 0 completing phase 0, lane 1 opening phase 1, which warp 1 then completes):
`y = 9`, which T895's one credit per call forbids, is admitted, the program bad [hang] as the record says. Sound (each
machine run has a counterpart with a warp's lanes consecutive), imprecise; as at base (`split_warp_admits_late_continuation` and `one_warp_sync_emits_two_phase_thresholds`). -/
theorem straddle_open : summary straddle = some (["hang"], true) := by native_decide

def straddleControl : String :=
  "name A signal before the second arrival lets the other warp join phase 1\nrecords T895; PTX S:26702-26716 S:26739-26750\nexpect allowed\nblock 33\ndecl .global .u32 flag;\ndecl .global .u32 y;\nthread 0 0\n  JOIN:\n  mov.u32 %r2, %tid.x;\n  setp.eq.u32 %p2, %r2, 0;\n  barrier.arrive 1, 64;\n  @%p2 st.release.cta.global.u32 [flag], 1;\n  barrier.arrive 1, 64;\nthread 0 1\n  bra JOIN;\nthread 0 32\n  SPIN:\n  ld.acquire.cta.global.u32 %r0, [flag];\n  setp.ne.u32 %p0, %r0, 0;\n  @!%p0 bra SPIN;\n  barrier.sync 1, 64;\n  st.global.u32 [y], 9;\nfinal y = 9\n"

/-- The control: the flag before warp 0's second arrival lets warp 1 join phase 0 (`y = 9` admitted), and a run where it
joins the next phase alone hangs. -/
theorem straddle_control : summary straddleControl = some (["hang"], true) := by native_decide

/-! ## A CTA's shared memory lives until an exit of the CTA -/

def lifetimeLive : String :=
  "name CTA 0 stores into CTA 1's shared word while CTA 1's thread 0 is live (it waits for done); CTA 1's warp 1 exited at once\nstatus PTX S:1666-1669 (the peer CTA has not exited: its thread 0 waits for done, released after the store)\nexpect forbidden\nprogram clean\ngrid 2\ncluster 2\nblock 64\ndecl .global .u32 ready;\ndecl .global .u32 done;\nlocal .shared .u32 s;\nthread 0 0\n  LR:\n  ld.acquire.cluster.global.u32 %r5, [ready];\n  setp.eq.u32 %p0, %r5, 0;\n  @%p0 bra LR;\n  mov.u32 %r3, s;\n  mapa.shared::cluster.u32 %r4, %r3, 1;\n  st.shared::cluster.u32 [%r4], 1;\n  st.release.cluster.global.u32 [done], 1;\nthread 1 0\n  st.shared.u32 [s], 0;\n  st.release.cluster.global.u32 [ready], 1;\n  LD:\n  ld.acquire.cluster.global.u32 %r6, [done];\n  setp.eq.u32 %p1, %r6, 0;\n  @%p1 bra LD;\nthread 1 32\n  exit;\n"

/-- A CTA's shared memory lives until its last thread exits (S:1666–1669; `Exec.InLifetime`: before an exit of the CTA):
CTA 0's store into CTA 1's word comes before CTA 1's thread 0 exits, which waits for it, though CTA 1's warp 1 exited at
once. Wrong reading separated: before every exit of the CTA (a lifetime fault). -/
theorem lifetime_live : summary lifetimeLive = some ([], true) := by native_decide

def lifetimeGone : String :=
  "name CTA 0 stores into CTA 1's shared word after CTA 1 released ready; no thread of CTA 1 waits, so CTA 1 may have exited\nexpect bad\ngrid 2\ncluster 2\nblock 64\ndecl .global .u32 ready;\nlocal .shared .u32 s;\nthread 0 0\n  LR:\n  ld.acquire.cluster.global.u32 %r5, [ready];\n  setp.eq.u32 %p0, %r5, 0;\n  @%p0 bra LR;\n  mov.u32 %r3, s;\n  mapa.shared::cluster.u32 %r4, %r3, 1;\n  st.shared::cluster.u32 [%r4], 1;\nthread 1 0\n  st.shared.u32 [s], 0;\n  st.release.cluster.global.u32 [ready], 1;\nthread 1 32\n  exit;\n"

/-- The other side: no thread of CTA 1 waits for CTA 0's store, so it may follow every exit of CTA 1, a lifetime fault.
-/
theorem lifetime_gone : summary lifetimeGone = some (["lifetime"], true) := by native_decide

def alignedSkewed : String :=
  "name Two lanes choose opposite iterations of one predicated aligned barrier\nrecords PTX S:26734-26737 S:26755; a check\nexpect bad\nblock 2\ndecl .global .u32 y;\nthread 0 0\n  mov.u32 %r0, 0;\n  bra START;\nthread 0 1\n  mov.u32 %r0, 1;\n  START:\n  mov.u32 %r1, 0;\n  BODY:\n  setp.eq.u32 %p0, %r1, %r0;\n  @%p0 bar.sync 0;\n  add.u32 %r1, %r1, 1;\n  setp.lt.u32 %p1, %r1, 2;\n  @%p1 bra BODY;\n  setp.eq.u32 %p2, %r0, 0;\n  @%p2 st.global.u32 [y], 9;\nfinal y = 9\n"

/-- D-PASS (`MeetOk`): lanes 0 and 1 take the guarded aligned `bar.sync 0` on alternate
iterations; each lane's first meeting there is the other's, at one line, so they meet and the program is clean, where
PTX's is undefined (S:26734–26737: the guard is not evaluated identically). The departure's witness; its control is
`guard_false_uniform`, its hanging twin `guard_false_split_hangs`. -/
theorem aligned_skewed_open : summary alignedSkewed = some ([], true) := by native_decide

/-! ## A membermask in a register (read at the step, `Instr.mask`) -/

def maskReg : String :=
  "name two lanes shuffle on a membermask in a register holding -1: lane 0 reads lane 1's value\nexpect allowed\nprogram clean\nblock 2\ndecl .global .u32 y;\nthread 0 0\n  B:\n  mov.b32 %r9, -1;\n  mov.u32 %r1, %tid.x;\n  add.u32 %r1, %r1, 10;\n  shfl.sync.idx.b32 %r2|%p1, %r1, 1, 0x1f, %r9;\n  setp.eq.u32 %p2, %r1, 10;\n  @%p2 st.global.u32 [y], %r2;\nthread 0 1\n  bra B;\nfinal y = 11\n"

/-- A membermask in a register holding -1 meets as the immediate does: clean, lane 0 reads lane 1's 11. Wrong reading
separated: a register mask refused (`reset`'s front end). -/
theorem mask_reg : summary maskReg = some ([], true) := by native_decide

def maskImm : String :=
  "name its control: the same shuffle on the immediate 0xffffffff\nexpect allowed\nprogram clean\nblock 2\ndecl .global .u32 y;\nthread 0 0\n  B:\n  mov.u32 %r1, %tid.x;\n  add.u32 %r1, %r1, 10;\n  shfl.sync.idx.b32 %r2|%p1, %r1, 1, 0x1f, 0xffffffff;\n  setp.eq.u32 %p2, %r1, 10;\n  @%p2 st.global.u32 [y], %r2;\nthread 0 1\n  bra B;\nfinal y = 11\n"

/-- Its control, the immediate mask: the same verdict. -/
theorem mask_imm : summary maskImm = some ([], true) := by native_decide

def maskPartial : String :=
  "name two lanes sharing one body shuffle on a membermask in a register holding 3, every lane the launch holds\nrecords PTX S:17324-17326\nexpect allowed\nprogram clean\nblock 2\ndecl .global .u32 y;\nthread 0 0\n  B:\n  mov.b32 %r9, 3;\n  mov.u32 %r1, %tid.x;\n  add.u32 %r1, %r1, 10;\n  shfl.sync.idx.b32 %r2|%p1, %r1, 1, 0x1f, %r9;\n  setp.eq.u32 %p2, %r1, 10;\n  @%p2 st.global.u32 [y], %r2;\nthread 0 1\n  bra B;\nfinal y = 11\n"

/-- A register mask not full, here 3 for the launch's two lanes: clean, as `mask_reg` (S:17324–17330). Wrong reading
separated: only the full mask has a step (undefined, the layer before). -/
theorem mask_partial : summary maskPartial = some ([], true) := by native_decide

def maskHalves : String :=
  "name the two halves of a warp of four shuffle at one line, each on its own membermask\nrecords PTX S:17324-17330.\nexpect allowed\nprogram clean\nblock 4\ndecl .global .u32 y;\ndecl .global .u32 z;\nthread 0 0\n  B:\n  mov.u32 %r1, %tid.x;\n  setp.lt.u32 %p0, %r1, 2;\n  mov.b32 %r9, 12;\n  @%p0 mov.b32 %r9, 3;\n  add.u32 %r1, %r1, 10;\n  shfl.sync.bfly.b32 %r2|%p1, %r1, 1, 0x1f, %r9;\n  setp.eq.u32 %p2, %r1, 10;\n  @%p2 st.global.u32 [y], %r2;\n  setp.eq.u32 %p3, %r1, 12;\n  @%p3 st.global.u32 [z], %r2;\nthread 0 1\n  bra B;\nthread 0 2\n  bra B;\nthread 0 3\n  bra B;\nfinal y = 11\nfinal z = 13\n"

/-- **Two disjoint membermasks at one line**: each half meets within itself, clean, lane 0 reading lane 1's value and lane 2
lane 3's. Wrong reading separated: the line's lanes one instance (a hang, or undefined). -/
theorem mask_halves : summary maskHalves = some ([], true) := by native_decide

def maskOut : String :=
  "name lane 0 shuffles from lane 1, which its membermask 1 does not name\nrecords PTX S:17343-17344\nexpect bad\nblock 2\nthread 0 0\n  mov.u32 %r1, 5;\n  shfl.sync.idx.b32 %r2|%p1, %r1, 1, 0x1f, 1;\nthread 0 1\n  mov.u32 %r1, 6;\n"

/-- A source lane outside the membermask: the instance completes on lane 0 alone and the line fails, undefined (D-SH).
Wrong reading separated: the shuffle waits for lane 1 (a hang). -/
theorem mask_source_out : summary maskOut = some (["undefined"], true) := by native_decide

def maskUnwritten : String :=
  "name a membermask in a register never written\nexpect bad\nblock 2\nthread 0 0\n  B:\n  mov.u32 %r1, 5;\n  shfl.sync.idx.b32 %r2|%p1, %r1, 0, 0x1f, %r9;\nthread 0 1\n  bra B;\n"

/-- A membermask read from a register never written: no step, the program undefined (D82). Wrong reading separated: a
never-written mask read as 0 or as every lane. -/
theorem mask_unwritten : (summary maskUnwritten).map (·.1) = some ["undefined"] := by native_decide

def electReg : String :=
  "name two elect.sync lines on a membermask read from a register holding -1, two lanes sharing one body\nexpect allowed\nprogram clean\nblock 2\ndecl .global .u8 first;\ndecl .global .u8 second;\nthread 0 0\n  JOIN:\n  mov.b32 %r9, -1;\n  mov.u32 %r2, %tid.x;\n  setp.eq.u32 %p2, %r2, 0;\n  elect.sync %r1|%p1, %r9;\n  @%p2 st.global.u8 [first], %r1;\n  elect.sync %r3|%p3, %r9;\n  @%p2 st.global.u8 [second], %r3;\nthread 0 1\n  bra JOIN;\nfinal first:1 = 0\nfinal second:1 = 0\n"

/-- `elect.sync` on a register mask keeps its leader (`Env.leader`): clean, as `electStable`. -/
theorem elect_reg : summary electReg 512 = some ([], true) := by native_decide

/-! ## `redux.sync` (S:28559–28568), through the warp rendezvous as `vote.sync` -/

/-- The checker's error on a program the front end refuses, holding `s`. -/
def refusedWith (text s : String) : Bool :=
  match verdictOf text with
  | .error e => (e.splitOn s).length > 1
  | .ok _ => false

/-- `litmus/collectives/redux-sync-add-two-sites-full-mask.litmus` (T101 variant 3). -/
def reduxTwoSites : String :=
  "name Lanes 0 and 1 run redux.sync.add.u32 with full membermask 0xffffffff at two distinct sites: completes with sum 30 (refused)\nrecords T101; hardware/index/collectives.md:6; PTX S:28551-28580\nstatus HW+ · B H (T101 variant 3: 151,552 two-site redux.sync.add encounters, 0 of 4,849,664 lane results wrong, T101 out.txt:18)\nnote Companion to reset's match-sync-any-two-sites-both-bits for T101 variant 3 (redux.sync.add across two distinct sites in one warp). Simplification: two lanes in a block of 2 stand for T101's whole warps whose halves, chosen at run time, reach the two sites, one after a delay (test.cu:46-52). a check refuses redux.sync by name.\nexpect allowed\nblock 2\ndecl .global .u32 s0;\ndecl .global .u32 s1;\nthread 0 0\n  mov.u32 %r1, 10;\n  redux.sync.add.u32 %r2, %r1, 0xffffffff;\n  st.global.u32 [s0], %r2;\nthread 0 1\n  mov.u32 %r1, 20;\n  redux.sync.add.u32 %r2, %r1, 0xffffffff;\n  st.global.u32 [s1], %r2;\nfinal s0 = 30\nfinal s1 = 30\n"

/-- Two lanes at two `redux.sync.add.u32` lines on the full mask, where the B300 sums (T101 variant 3: 0 of 4,849,664
lane results wrong) and PTX allows it (S:28551–28580): bad [undefined], D-WARP's price; the file's `allowed` holds, an undefined program admitting every outcome. Wrong reading separated: lanes meeting by
count alone (clean). -/
theorem redux_two_sites_undefined : summary reduxTwoSites = some (["undefined"], true) := by native_decide

def reduxReg : String :=
  "name two lanes sum their values with redux.sync.add.u32 on a membermask in a register, as cuco-insert writes it (K:cuco-insert:893)\nexpect allowed\nprogram clean\nblock 2\ndecl .global .u32 s0;\ndecl .global .u32 s1;\nthread 0 0\n  B:\n  mov.b32 %r9, -1;\n  mov.u32 %r1, %tid.x;\n  add.u32 %r1, %r1, 10;\n  redux.sync.add.u32 %r2, %r1, %r9;\n  setp.eq.u32 %p1, %r1, 10;\n  @%p1 st.global.u32 [s0], %r2;\n  @!%p1 st.global.u32 [s1], %r2;\nthread 0 1\n  bra B;\nfinal s0 = 21\nfinal s1 = 21\n"

/-- A production kernel's form, a membermask in a register (B1): one instance, each lane reads 21. -/
theorem redux_reg : summary reduxReg = some ([], true) := by native_decide

def reduxOps : String :=
  "name lane 0 sums, lane 1 takes the minimum, both on the full mask: two lines\nexpect bad\nblock 2\ndecl .global .u32 s0;\nthread 0 0\n  mov.u32 %r1, 10;\n  redux.sync.add.u32 %r2, %r1, 0xffffffff;\n  st.global.u32 [s0], %r2;\nthread 0 1\n  mov.u32 %r1, 20;\n  redux.sync.min.u32 %r2, %r1, 0xffffffff;\nfinal s0 = 30\n"

/-- Lanes at two operations ("the same qualifiers", S:28559–28561; T885–T887: other families and modes hang) are at two
lines: bad [undefined]. Wrong reading separated: lanes meeting by count alone (clean). -/
theorem redux_ops_undefined : summary reduxOps = some (["undefined"], true) := by native_decide

def reduxExit : String :=
  "name lane 1 exits before lane 0's redux.sync on the full mask\nexpect bad\nblock 2\ndecl .global .u32 s0;\nthread 0 0\n  mov.u32 %r1, 10;\n  redux.sync.add.u32 %r2, %r1, 0xffffffff;\n  st.global.u32 [s0], %r2;\nthread 0 1\n  exit;\nfinal s0 = 10\n"

/-- An exited mask lane arrives nowhere (D-EX): lane 0's `redux.sync` hangs. Wrong reading separated: the reduction
over the non-exited lanes alone (S:28566–28567), which D-EX departs from. -/
theorem redux_exit_hangs : summary reduxExit = some (["hang"], false) := by native_decide

def reduxFences : String :=
  "name redux.sync does not provide the observation that two CTA fences need\nrecords PTX S:7116-7119, S:7147-7202, S:28559-28568\nstatus PTX\nnote As vote-fences-race: the lanes rendezvous in redux.sync, neither observes a memory access by the other, and the payload accesses race despite the fences.\nexpect bad\nblock 2\ndecl .global .u8 data;\nthread 0 0\n  JOIN:\n  mov.u32 %r2, %tid.x;\n  setp.eq.u32 %p2, %r2, 0;\n  @%p2 st.global.u8 [data], 1;\n  @%p2 fence.acq_rel.cta;\n  redux.sync.or.b32 %r1, %r2, 0xffffffff;\n  @!%p2 fence.acq_rel.cta;\n  @!%p2 ld.global.u8 %r0, [data];\nthread 0 1\n  bra JOIN;\nreads 1 0\n"

/-- `redux.sync` orders no memory (its word's accesses weak, as `vote.sync`'s): the fenced payload races, its lanes in one
body, as
`vote_fences_race`. Wrong reading separated: the rendezvous ordering its lanes' accesses as `bar.warp.sync` does. -/
theorem redux_fences_race : summary reduxFences = some (["race"], true) := by native_decide

def reduxS32 : String :=
  "name redux.sync.add.s32 on -1 and 2, its sum 1\nexpect allowed\nprogram clean\nblock 2\ndecl .global .u32 s0;\nthread 0 0\n  JOIN:\n  mov.u32 %r3, %tid.x;\n  setp.eq.u32 %p0, %r3, 0;\n  @%p0 mov.b32 %r1, -1;\n  @!%p0 mov.u32 %r1, 2;\n  redux.sync.add.s32 %r2, %r1, 0xffffffff;\n  @%p0 st.global.u32 [s0], %r2;\nthread 0 1\n  bra JOIN;\nfinal s0 = 1\n"

/-- `.add.s32` decodes and sums (`AluOp.add 32`; the sum of -1 and 2 is 1, truncated to 32 bits). -/
theorem redux_s32 : summary reduxS32 = some ([], true) := by native_decide

def reduxTypes : String :=
  "name lane 0 takes the minimum as .u32, lane 1 as .s32, both on the full mask: two lines\nexpect bad\nblock 2\ndecl .global .u32 s0;\nthread 0 0\n  mov.u32 %r1, 1;\n  redux.sync.min.u32 %r2, %r1, 0xffffffff;\n  st.global.u32 [s0], %r2;\nthread 0 1\n  mov.b32 %r1, -1;\n  redux.sync.min.s32 %r2, %r1, 0xffffffff;\nfinal s0 = 1\n"

/-- Lanes at one operation of two types ("the same qualifiers", S:28559–28561; `AluOp.min`'s `sg`) are at two lines: bad
[undefined]. -/
theorem redux_types_undefined : summary reduxTypes = some (["undefined"], true) := by native_decide

def reduxF32 : String :=
  "name redux.sync.min.f32 on membermask 3\nexpect allowed\nprogram clean\nblock 2\nthread 0 0\n  B:\n  mov.b32 %r1, 1;\n  redux.sync.min.f32 %r2, %r1, 3;\nthread 0 1\n  bra B;\n"

/-- A partial literal membermask that names both of the launch's lanes, at `.f32` too: clean. -/
theorem redux_partial : summary reduxF32 = some ([], true) := by native_decide

/-- `bar.warp.sync` takes the full membermask only: a partial literal is refused by name (D-WARP). -/
theorem barwarp_refused : refusedWith "name bar.warp.sync on lanes 0 and 1\nexpect allowed\nblock 2\nthread 0 0\n  bar.warp.sync 3;\nthread 0 1\n  bar.warp.sync 3;\n"
    "bar.warp.sync on a partial membermask" = true := by native_decide

#print axioms addr_two_sites
#print axioms addr_shared_site
#print axioms addr_non_aligned
#print axioms store_bar_orders
#print axioms prefix_live
#print axioms prefix_real
#print axioms vote_prefix
#print axioms vote_prefix_no_exit
#print axioms peer_exits_hangs
#print axioms fence_exit_hangs
#print axioms clu_exit_hangs
#print axioms clu_nonexited_holds
#print axioms count_exited_hangs
#print axioms count_live_completes
#print axioms shfl_exited_hangs
#print axioms shfl_nonexited_holds
#print axioms elect_reelect_hangs
#print axioms two_instructions_undefined
#print axioms one_line_meets
#print axioms branches_undefined
#print axioms loop_three
#print axioms loop_three_values
#print axioms barrier_ids_undefined
#print axioms counted_mixed_undefined
#print axioms counted_two_sites_undefined
#print axioms aligned_two_sites_open
#print axioms aligned_one_site
#print axioms guard_false_uniform
#print axioms guard_false_split_hangs
#print axioms elect_stable
#print axioms elect_switch_forbidden
#print axioms vote_fences_race
#print axioms elect_fences_race
#print axioms counted_arrive_fences_race
#print axioms warp_bar_publishes
#print axioms counted_arrive_publishes
#print axioms phase_repeat_publishes
#print axioms same_phase_publishes
#print axioms phase_once_publishes
#print axioms later_phase_races
#print axioms war_phase_publishes
#print axioms lifetime_phase_hidden
#print axioms distinct_id_races
#print axioms reg_id_count
#print axioms zero_sync
#print axioms zero_arrive
#print axioms id_outside
#print axioms count_invalid
#print axioms counts_next_phase
#print axioms count_conflict_hangs
#print axioms straddle_open
#print axioms straddle_control
#print axioms lifetime_live
#print axioms lifetime_gone

#print axioms aligned_skewed_open

#print axioms mask_reg
#print axioms mask_imm
#print axioms mask_partial
#print axioms mask_halves
#print axioms mask_source_out
#print axioms mask_unwritten
#print axioms elect_reg
#print axioms redux_two_sites_undefined
#print axioms redux_reg
#print axioms redux_ops_undefined
#print axioms redux_exit_hangs
#print axioms redux_fences_race
#print axioms redux_s32
#print axioms redux_types_undefined
#print axioms redux_partial
#print axioms barwarp_refused

end Lachesis.Ends
