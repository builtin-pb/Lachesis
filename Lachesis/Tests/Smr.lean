import Tools.Runner

/-!
# `setmaxnreg`: a warp meeting and its warpgroup's round, decided on steps and programs

PTX: "The same setmaxnreg instruction must be executed by all warps in a warpgroup. After executing a setmaxnreg
instruction, all warps in the warpgroup must synchronize explicitly before executing subsequent setmaxnreg
instructions. If a setmaxnreg instruction is not executed by all warps in the warpgroup, then the behavior is
undefined." (S:46453–46457; `.aligned`, S:46481–46484). The model (`Instr.setmaxnreg`): the lane meets its own warp
(`.sync`, S:46477–46479), then joins its warpgroup's round at the warpgroup's word (`Env.wg`, `Upd.wg`, `Val.wg`); a
round is one line, each thread of the warpgroup the launch holds joining it once; a join at another line or a second
join is undefined (`Upd.eval`, `Exec.Invalid`); a round open at the end is held (`Val.owed`, `Exec.Leak`). A program
PTX clearly calls undefined is bad, harm shown or not.

Each rule on one step of the word's update (`Upd.eval`, `Val.owed`, `decide`) and on small programs through the checker
(`Runner.summary`: the program's faults and whether its outcome is admitted, the search exhaustive within its bounds,
`native_decide`), each statement's doc naming the wrong reading it separates. Warps are cut to lane 0 (the other lanes
unlisted, so not launched), as the litmus tests are.
-/

namespace Lachesis.Smr

open Lachesis Runner

/-! ## The round's update -/

/-- A first join opens the round at its line. -/
theorem opens : Upd.eval (.wg 7 0 3) (.wg 0 0) = some (.wg 7 1) := by decide

/-- The last thread the launch holds closes it, leaving no thread and line 0. -/
theorem closes : Upd.eval (.wg 7 1 3) (.wg 7 1) = some (.wg 0 0) := by decide

/-- A join at another line while the round is open is undefined ("the same setmaxnreg instruction", S:46453–46454).
Wrong reading separated: agreement on the count or nothing. -/
theorem other_line : Upd.eval (.wg 8 1 3) (.wg 7 1) = none := by decide

/-- A second join of one thread in an open round is undefined (the synchronization between successive ones,
S:46454–46456). Wrong reading separated: a round counting joins. -/
theorem again : Upd.eval (.wg 7 0 3) (.wg 7 1) = none := by decide

/-- After a round closes, any line opens the next. -/
theorem next_round : Upd.eval (.wg 8 0 3) (.wg 0 0) = some (.wg 8 1) := by decide

/-- An open round is held at the end; a closed one, or none, is not (S:46456–46457). -/
theorem owed : (Val.wg 7 1).owed = true ∧ (Val.wg 0 0).owed = false := by decide

/-! ## Programs -/

/-- Two warps of one warpgroup, each at its own `setmaxnreg` line of one count (the role-local sites of
`litmus/collectives/setmaxnreg-warpgroup-role-local-sites-same-count`, fa4-1cta's shipped warpgroup 3): the second join
meets the round open at the other line, undefined, and the round stays open. Wrong readings separated: "the same
instruction" as the same count, or as one line per warp only (D-WARP's `MeetOk`), each of which calls it clean. -/
def split : String :=
  "name split: two warps of one warpgroup at two setmaxnreg lines of one count\nstatus PTX S:46453-46457\nexpect bad\nblock 64\ndirective .maxnreg 128\nthread 0 0\n  setmaxnreg.dec.sync.aligned.u32 64;\nthread 0 32\n  setmaxnreg.dec.sync.aligned.u32 64;\n"

/-- Four warps of one warpgroup at one line: one round, closed. Wrong readings separated: a thread's bit by its lane
(warps would collide), a warpgroup word per CTA or a round of whole warps the launch does not hold. -/
def same : String :=
  "name same: four warps of one warpgroup at one setmaxnreg line\nstatus PTX S:46453-46457\nexpect allowed\nprogram clean\nblock 128\ndirective .maxnreg 128\ndecl .global .u32 out;\nthread 0 0\n  S:\n  setmaxnreg.dec.sync.aligned.u32 64;\n  mov.u32 %r1, %tid.x;\n  setp.eq.u32 %p1, %r1, 0;\n  @%p1 st.global.u32 [out], 1;\nthread 0 32\n  bra S;\nthread 0 64\n  bra S;\nthread 0 96\n  bra S;\nfinal out = 1\n"

/-- T099's pattern (`litmus/collectives/setmaxnreg-dec-waits-only-own-warp-peers-held-on-flag-complete`): warp 0 passes
its `setmaxnreg` and releases a flag that warp 1 acquires before reaching the same line, so the round closes late and
warp 1 stores. Wrong reading separated: a `setmaxnreg` waiting for its warpgroup (the round's close), which hangs it. -/
def ownwarp : String :=
  "name ownwarp: warp 0 passes its setmaxnreg and releases a flag that warp 1 acquires before reaching the same line\nstatus T099\nexpect allowed\nprogram clean\nblock 64\ndirective .maxnreg 128\ndecl .global .u32 f;\ndecl .global .u32 out;\nthread 0 0\n  B:\n  mov.u32 %r0, %tid.x;\n  setp.ne.u32 %p0, %r0, 0;\n  @%p0 bra W;\n  bra S;\n  W:\n  ld.acquire.gpu.global.u32 %r1, [f];\n  setp.eq.u32 %p1, %r1, 0;\n  @%p1 bra W;\n  S:\n  setmaxnreg.dec.sync.aligned.u32 64;\n  @%p0 st.global.u32 [out], 1;\n  @!%p0 st.release.gpu.global.u32 [f], 1;\nthread 0 32\n  bra B;\nfinal out = 1\n"

/-- Two warps run two `setmaxnreg` lines with no synchronization between
(`litmus/collectives/setmaxnreg-consecutive-without-warpgroup-barrier-undefined`): in some execution warp 0's second
joins the first round, open at the other line. Wrong reading separated: a check of the first sentence alone (each round
one line) with rounds numbered per thread, which calls it clean. -/
def twice : String :=
  "name twice: two warps of one warpgroup run two setmaxnreg lines with no synchronization between\nstatus PTX S:46454-46456\nexpect bad\nblock 64\ndirective .maxnreg 128\nthread 0 0\n  B:\n  setmaxnreg.dec.sync.aligned.u32 64;\n  setmaxnreg.dec.sync.aligned.u32 32;\nthread 0 32\n  bra B;\n"

/-- The same with `bar.sync 1, 64` between: the barrier orders each first join before each second (`Exec.CohCause`), so
the first round closes before the second opens. Wrong reading separated: rounds interleaving whatever causality orders.
-/
def barrier : String :=
  "name barrier: two warps of one warpgroup run two setmaxnreg lines with a barrier of both between\nstatus PTX S:46454-46456\nexpect allowed\nprogram clean\nblock 64\ndirective .maxnreg 128\nthread 0 0\n  B:\n  setmaxnreg.dec.sync.aligned.u32 64;\n  bar.sync 1, 64;\n  setmaxnreg.dec.sync.aligned.u32 32;\nthread 0 32\n  bra B;\n"

/-- One `setmaxnreg` line run twice in a loop by both warps, no synchronization between: in some execution warp 0 joins
the open round again. Wrong reading separated: a round counting joins rather than threads, which closes it on warp 0's
two. -/
def loop : String :=
  "name loop: two warps of one warpgroup run one setmaxnreg line twice, in a loop, with no synchronization between\nstatus PTX S:46454-46456\nexpect bad\nblock 64\ndirective .maxnreg 128\nthread 0 0\n  B:\n  mov.u32 %r1, 0;\n  L:\n  setmaxnreg.dec.sync.aligned.u32 64;\n  add.u32 %r1, %r1, 1;\n  setp.lt.u32 %p1, %r1, 2;\n  @%p1 bra L;\nthread 0 32\n  bra B;\n"

/-- Warp 1 branches around the `setmaxnreg` warp 0 runs (S:46456–46457): the round is open at the end (`Exec.Leak`).
Wrong reading separated: the rounds checked only where a thread joins. -/
def skip : String :=
  "name skip: warp 1 of the warpgroup branches around the setmaxnreg warp 0 runs\nstatus PTX S:46456-46457\nexpect bad\nblock 64\ndirective .maxnreg 128\nthread 0 0\n  B:\n  mov.u32 %r0, %tid.x;\n  setp.ne.u32 %p0, %r0, 0;\n  @%p0 bra E;\n  setmaxnreg.dec.sync.aligned.u32 64;\n  E:\nthread 0 32\n  bra B;\n"

/-- Warps of two warpgroups at two lines, each warpgroup's alone at one (S:36520–36521): clean. Wrong reading separated:
one word per CTA. -/
def groups : String :=
  "name groups: warps of two warpgroups at two setmaxnreg lines, each warpgroup at one\nstatus PTX S:46453-46457, S:36520-36521\nexpect allowed\nprogram clean\nblock 256\ndirective .maxnreg 128\nthread 0 0\n  setmaxnreg.dec.sync.aligned.u32 64;\nthread 0 128\n  setmaxnreg.dec.sync.aligned.u32 64;\n"

/-- Two warps synchronize through release and acquire flags between two `setmaxnreg` lines: causality orders each first
join before each second, so it is clean. Wrong reading separated: "synchronize explicitly" as a barrier only, which
calls it bad. -/
def flag : String :=
  "name flag: two warps of one warpgroup synchronize through release and acquire flags between two setmaxnreg lines\nstatus PTX S:46454-46456\nexpect allowed\nprogram clean\nblock 64\ndirective .maxnreg 128\ndecl .global .u32 f[2];\nthread 0 0\n  B:\n  mov.u32 %r0, %tid.x;\n  shr.u32 %r0, %r0, 5;\n  mul.wide.u32 %rd1, %r0, 4;\n  mov.u64 %rd2, f;\n  add.u64 %rd3, %rd2, %rd1;\n  xor.b32 %r2, %r0, 1;\n  mul.wide.u32 %rd4, %r2, 4;\n  add.u64 %rd5, %rd2, %rd4;\n  setmaxnreg.dec.sync.aligned.u32 64;\n  st.release.gpu.global.u32 [%rd3], 1;\n  W:\n  ld.acquire.gpu.global.u32 %r1, [%rd5];\n  setp.eq.u32 %p1, %r1, 0;\n  @%p1 bra W;\n  setmaxnreg.dec.sync.aligned.u32 32;\nthread 0 32\n  bra B;\n"


theorem split_summary : summary split = some (["invalid", "leak"], true) := by native_decide

theorem same_summary : summary same = some ([], true) := by native_decide

theorem ownwarp_summary : summary ownwarp = some ([], true) := by native_decide

theorem twice_summary : summary twice = some (["invalid", "leak"], true) := by native_decide

theorem barrier_summary : summary barrier = some ([], true) := by native_decide

theorem loop_summary : summary loop = some (["invalid", "leak"], true) := by native_decide

theorem skip_summary : summary skip = some (["leak"], true) := by native_decide

theorem groups_summary : summary groups = some ([], true) := by native_decide

theorem flag_summary : summary flag = some ([], true) := by native_decide

end Lachesis.Smr

#print axioms Lachesis.Smr.opens
#print axioms Lachesis.Smr.closes
#print axioms Lachesis.Smr.other_line
#print axioms Lachesis.Smr.again
#print axioms Lachesis.Smr.next_round
#print axioms Lachesis.Smr.owed
#print axioms Lachesis.Smr.split_summary
#print axioms Lachesis.Smr.same_summary
#print axioms Lachesis.Smr.ownwarp_summary
#print axioms Lachesis.Smr.twice_summary
#print axioms Lachesis.Smr.barrier_summary
#print axioms Lachesis.Smr.loop_summary
#print axioms Lachesis.Smr.skip_summary
#print axioms Lachesis.Smr.groups_summary
#print axioms Lachesis.Smr.flag_summary
