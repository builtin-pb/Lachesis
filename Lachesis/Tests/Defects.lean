import Tools.Runner
import Tools.Exact
import Tools.Cert
import Tests.Rows

/-!
# Soundness items on the thread step and the checker

Each item checked against its source and decided in Lean through the checker (`Check.lean`'s counterparts of
`Model.lean`'s `HangAt` and `NoThinAir`, which no proof links to them; we, December 7):

* **Exits at `bar.sync`** (S:26587–26588: "Barriers exclusively waiting on arrivals from exited threads are always
  released"; S:26700–26705: a barrier waits for the non-exited threads). An exit arrives nowhere (D-EX, `Step.lean`'s
  `syncEvs`): a `bar.sync` waits until its phase completes, which an uncounted barrier's does once every thread of its
  CTA the launch gives has arrived (`Env.barCount`, `Step.barEvs`), so a barrier needing an exited thread hangs, as one a non-exited thread never reaches does. Programs: `exit_holds` (a hang where
  PTX releases, and the H200 does, T1051), `nonexited_holds` (a hang); the rest of the rule on both sides in
  `Ends.lean`.
* **The time order from a barrier arrival to its wait**: the wait reads the barrier's word its arrivals write
  (`Model.lean`'s `Dep`), so the three-thread deadlock (t0: `bar.sync 0; st x`; t1: spins on y, then `bar.sync 0`;
  t2 in another CTA: spins on x, then stores y; S:26712–26716) hangs and never completes, with the store after the
  barrier plain or relaxed: `deadlock_plain`, `deadlock_relaxed`.
* **The mutual relaxed spin** (each thread spins with relaxed loads until the other's later store): with relaxed
  stores a hang that never completes (`spin_relaxed`); with plain stores both may complete, racing (`spin_plain`):
  of the later writes to other memory a relaxed spin holds only the strong ones (`Enables`), as ptxas issues a plain
  store before such a loop's exit (T1201, `hardware/ledger/orders.md` qy10).
* **A relaxed spin and its thread's later plain store to the word it reads** (S:7569–7574): the spin holds it, as it
  overlaps what the spin reads, so three threads cannot relay the store back to the spin it follows
  (`spin_own_relay`, No Thin Air, S:7472–7477; unheld, the relay is admitted, racing). Nor does the store keep the spin
  from ending: nothing past a wait is done where a thread stops for good (`Exec.HangAt`), so clearing one byte of the
  word once it is set does not hang (`spin_clears_byte`).
* **What a non-acquiring wait loop orders** (T1201): a relaxed `try_wait` loop does not order a later plain store (the
  other thread reads it before its arrival completes the phase: `relaxed_wait_plain`); an acquiring loop does
  (`acquire_wait_plain`, the outcome not found). A later relaxed store is not ordered either through the arrival's
  release alone (`relaxed_wait_relaxed`: no acquire pattern meets it).
* **A polling loop's test** (`Cond.exits`; S:15697–15784, S:26343–26353): the predicate after the loop is the test's
  result on the value that left. With `@p bra` the loop leaves when `setp.eq … 0` is false, so `selp` reads `p` as 0
  (`spin_pred_pos`: out = 1 forbidden); with `@!p bra`, when `setp.ne … 0` is true, read as 1 (`spin_pred_neg`: out =
  2 forbidden). A signed test (`setp.lt.s32 … 0`) keeps looping on 0xFFFFFFFF, -1, so the loop leaves only on the
  initial 0 and may hang (`spin_signed`); with `@!p bra` it leaves on 0xFFFFFFFF, its predicate read as 1 by the
  signed test (`spin_pred_signed`: out = 2 forbidden). (from reviewers' probes of 82f4b19ac and 10a5a2a76.)
* **Never-written operands** (T1000, T1001): `Operands.lean`, over `Valid` itself. Where such a fault counts
  (`Prog.Undefined`, D82: a read an execution performs): on a path an admitted execution takes, the program is bad and
  admits every outcome (`fault_reached`); on a path coherence forbids (the thread's load reads its own store) it is
  not reached, so the program stays clean and its outcome forbidden (`fault_infeasible`).
* **Leftover contents** (S:4177–4179: shared memory takes no initializer; T651: a load reads what earlier CTAs left):
  a read of them returns some number (`Exec.Returns`). `atom.exch`
  writes its operand on every number (S:27538), so a spin after the barrier reads it and the outcome is admitted
  (`exch_leftover`, the litmus file `admission/atom-exch-shared-then-bar-sync-spin-sees-written-value`). A spin whose
  test compares the value read with itself (`%r1 == %r1`, `admission/spin-shared-leftover-tautology-exits`) never
  repeats and has no step (`tautology_undefined`).
  The checker holds such a read as `.leftover` (`Check.onLeftover`): its `exch` writes its operand (`Check.wvOf`), and a
  spin's exit holds, or fails in its stall test, where some number meets, or fails, its test (`Check.someAnswers`): a
  spin whose exit `r >= 0` (unsigned) holds of every number never repeats and has no step (`spin_leftover_every`,
  `admission/spin-leftover-exit-holds-of-every-value`; before: `bad [leftover, hang]`), one whose exit `r < 0` holds of
  none hangs and never stores (`spin_leftover_none`, `admission/spin-leftover-exit-holds-of-no-value`; before: its exit
  held and the outcome was admitted). A reading where a read of leftover contents returns `.leftover`, on which no data
  code is defined, fails the first (a check's: witness, `bad [hang]`, outcome forbidden).

* **What a verdict says after an early end** (from probes): a witness found decides however
  the search ended, its absence only a search that searched everything (`Runner.outcomeOpen`, `programOpen`), so an
  open part reads "no fault found" or "outcome not found", never "clean" or "forbidden", and is undecided where the
  mark reads it. Decided as `evtchk` runs a file (`Runner.runOf`, `Runner.reportOf`), with its bounds and `--full`:
  a `forbidden` outcome is searched through the stall searches too, whose regrowths may be alone in reaching it
  (`regrown_outcome_found`), so the default run finds the hang beside a complete run (`full_search_hang`'s `someHang`);
  with no complete run found (`Found.unrun`) neither `clean` nor `forbidden` is decided, and the default run looks for
  a hang, the reason it takes (`fullHang`; `manyWaits`, whose
  stall search is undecided: outcome not found;, finding 9: `clean, outcome forbidden, execs 0` where the program hangs); a program bound ends the search of programs,
  not the stall searches of those judged
  (`bound_keeps_stall`; the default run finds the hang in the first program's regrowth, before a second is grown, so
  its bound of one is not reached); the program bound counts the programs judged, and finds the outcome's, the ninth, within a
  bound of nine (`bound_counts_programs`); a program bound, a run bound and an undecided stall search each leave a read part undecided (`program_bound_open`,
  `run_bound_open`, `stall_undecided_open`). A checked witness settles an `unseen` file's `program` line despite a
  gap (`Runner.markOf`'s `badChecked`), where `bad` takes an unchecked one (`checked_witness_settles_unseen`:
  `litmus/numerics/approx-div-zero-bound-bad` under `--full` with a program bound of two, the flag set by hand;
  `evtchk --full --progs 2` sets it from `checkRun`, `Main.lean`, which accepts that undefined run). Other early
  ends: an unrecognized loop and an open value (`Alu.lean`'s `unseen_open`, `forbidden_open`, `open_race`), a
  `try_cancel` response's open bits (`Launch.openBits`) reaching a
  decision included (`clc_open_bits`, `clc_open_bits_trap`; the twin querying the success bit, `clc_query_clean`), where
  reaching the outcome alone leaves only its absence open, and only where a choice of them not tried may meet it
  (`clc_open_outcome`), a condition on a bit the answer fixes decided (`clc_fixed_bits`; the bits it leaves open,
  `clc_open_bits_exact`); a stop at the witness, every `allowed` file's default run; time, a run
  killed with no line.

The programs are decided through the checker (`Runner.verdictOf`: runs of the step function on proposed choices,
`propose_sound`; each execution judged by the checker on events, `Check.lean`, under its premises, which `verdictOf`
checks). A fault or `admits` is found with its witness, except `undefined`, which also
rests on the choices proposed (`choices`, `Search.lean`): a state where none gives a step is read as one where no step is
valid, which holds where every step fails whatever it is told and picks (an address reaching nothing, a never-written register),
the stuck states the layer has; `forbids` and a missing fault mean none found by a bounded search.

Each verdict but `exch_leftover`'s, `tautology_undefined`'s, the four loop tests', `spin_clears_byte`'s, `spin_own_relay`'s and `checked_witness_settles_unseen`'s (new), `exit_holds`'s (D-EX), and `full_search_hang`'s and `stall_undecided_open`'s (no complete run found) is the one a check gave (no change of meaning, our choice 7, December 9).
-/

namespace Lachesis.Defects

open Runner

def exitAtBarrier : String :=
  "name exit releases a barrier: warp 0's thread exits at once, warp 1's thread passes bar.sync 0 and stores\nstatus PTX S:26587-26588\nexpect allowed\nprogram clean\nblock 64\ndecl .global .u32 x;\nthread 0 0\n  ret;\nthread 0 32\n  bar.sync 0;\n  st.relaxed.gpu.global.u32 [x], 1;\nfinal x = 1\n"

def nonexitedHolds : String :=
  "name a non-exited thread that never arrives holds the barrier: warp 0 waits at bar.sync 1, warp 1 at bar.sync 0\nstatus PTX S:26700-26705\nexpect unseen\nprogram bad\nblock 64\ndecl .global .u32 x;\nthread 0 0\n  bar.sync 1;\nthread 0 32\n  bar.sync 0;\n  st.relaxed.gpu.global.u32 [x], 1;\nfinal x = 1\n"

def deadlockPlain : String :=
  "name three-thread deadlock, plain store after the barrier: t0 bar.sync; st x. t1 spins on y, then bar.sync. t2 (another CTA) spins on x, then stores y\nstatus question (bar.sync requests no new access before it completes, S:26712-26716)\nexpect unseen\ngrid 2\nblock 64\ndecl .global .u32 x;\ndecl .global .u32 y;\nthread 0 0\n  bar.sync 0;\n  st.global.u32 [x], 1;\nthread 0 32\n  L1:\n  ld.relaxed.gpu.global.u32 %r1, [y];\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra L1;\n  bar.sync 0;\nthread 1 0\n  L2:\n  ld.relaxed.gpu.global.u32 %r2, [x];\n  setp.ne.u32 %p2, %r2, 1;\n  @%p2 bra L2;\n  st.relaxed.gpu.global.u32 [y], 1;\nfinal x = 1\nfinal y = 1\n"

def deadlockRelaxed : String :=
  "name three-thread deadlock, relaxed store after the barrier: t0 bar.sync; st x. t1 spins on y, then bar.sync. t2 (another CTA) spins on x, then stores y\nstatus question (bar.sync requests no new access before it completes, S:26712-26716)\nexpect unseen\ngrid 2\nblock 64\ndecl .global .u32 x;\ndecl .global .u32 y;\nthread 0 0\n  bar.sync 0;\n  st.relaxed.gpu.global.u32 [x], 1;\nthread 0 32\n  L1:\n  ld.relaxed.gpu.global.u32 %r1, [y];\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra L1;\n  bar.sync 0;\nthread 1 0\n  L2:\n  ld.relaxed.gpu.global.u32 %r2, [x];\n  setp.ne.u32 %p2, %r2, 1;\n  @%p2 bra L2;\n  st.relaxed.gpu.global.u32 [y], 1;\nfinal x = 1\nfinal y = 1\n"

def spinRelaxed : String :=
  "name mutual relaxed spin, relaxed stores: each thread spins with relaxed loads until the other's later store\nstatus question\nexpect unseen\ngrid 2\ndecl .global .u32 x;\ndecl .global .u32 y;\nthread 0 0\n  L0:\n  ld.relaxed.gpu.global.u32 %r0, [y];\n  setp.ne.u32 %p0, %r0, 1;\n  @%p0 bra L0;\n  st.relaxed.gpu.global.u32 [x], 1;\nthread 1 0\n  L1:\n  ld.relaxed.gpu.global.u32 %r1, [x];\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra L1;\n  st.relaxed.gpu.global.u32 [y], 1;\nfinal x = 1\nfinal y = 1\n"

def spinPlain : String :=
  "name mutual relaxed spin, plain stores: each thread spins with relaxed loads until the other's later store\nstatus question\nexpect unseen\ngrid 2\ndecl .global .u32 x;\ndecl .global .u32 y;\nthread 0 0\n  L0:\n  ld.relaxed.gpu.global.u32 %r0, [y];\n  setp.ne.u32 %p0, %r0, 1;\n  @%p0 bra L0;\n  st.global.u32 [x], 1;\nthread 1 0\n  L1:\n  ld.relaxed.gpu.global.u32 %r1, [x];\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra L1;\n  st.global.u32 [y], 1;\nfinal x = 1\nfinal y = 1\n"

/-- `litmus/queries/poll-then-own-weak-store-to-part-of-polled-word-clean`. -/
def spinClearsByte : String :=
  "name a spin until a word is set, then a plain store clearing its second byte\nexpect unseen\ngrid 2\n" ++
    "decl .global .u32 f;\nthread 0 0\n  fence.release.gpu;\n  st.relaxed.gpu.global.u32 [f], 256;\nthread 1 0\n  P:\n" ++
    "  ld.relaxed.gpu.global.u32 %r0, [f];\n  setp.eq.u32 %p0, %r0, 0;\n  @%p0 bra P;\n  fence.acquire.gpu;\n" ++
    "  mov.u32 %r1, 0;\n  st.global.u8 [f+1], %r1;\nfinal f = 0\n"

/-- Thread 1 spins on `f = 2` and then stores `f = 1`, plain; thread 0 passes 1 on to `g`, and thread 2 `g` to `f = 2`. -/
def spinOwnRelay : String :=
  "name a spin ended only by a relay of its thread's later plain store to the word\nexpect unseen\ngrid 3\n" ++
    "decl .global .u32 f;\ndecl .global .u32 g;\nthread 0 0\n  L:\n  ld.relaxed.gpu.global.u32 %r0, [f];\n" ++
    "  setp.ne.u32 %p0, %r0, 1;\n  @%p0 bra L;\n  st.relaxed.gpu.global.u32 [g], 1;\nthread 1 0\n  P:\n" ++
    "  ld.relaxed.gpu.global.u32 %r0, [f];\n  setp.ne.u32 %p0, %r0, 2;\n  @%p0 bra P;\n  st.global.u32 [f], 1;\n" ++
    "thread 2 0\n  Q:\n  ld.relaxed.gpu.global.u32 %r0, [g];\n  setp.ne.u32 %p0, %r0, 1;\n  @%p0 bra Q;\n" ++
    "  st.relaxed.gpu.global.u32 [f], 2;\nfinal g = 1\n"

def relaxedWaitPlain : String :=
  "name a relaxed try_wait loop, then a plain store that the other thread's load reads before its arrival completes the phase\nstatus question (T1201: ptxas issues a plain store before a relaxed loop's exit)\nexpect unseen\nblock 64\nlocal .shared .b64 bar;\ndecl .global .u32 x;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  bar.sync 0;\n  LW:\n  mbarrier.try_wait.parity.relaxed.cta.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  st.global.u32 [x], 1;\nthread 0 32\n  bar.sync 0;\n  ld.relaxed.gpu.global.u32 %r1, [x];\n  mbarrier.arrive.release.cta.shared::cta.b64 %rd1, [bar];\nreads 1 1\n"

def relaxedWaitRelaxed : String :=
  "name a relaxed try_wait loop, then a relaxed store that the other thread's load reads before its arrival completes the phase\nstatus question (T1201: ptxas issues a plain store before a relaxed loop's exit)\nexpect unseen\nblock 64\nlocal .shared .b64 bar;\ndecl .global .u32 x;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  bar.sync 0;\n  LW:\n  mbarrier.try_wait.parity.relaxed.cta.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  st.relaxed.gpu.global.u32 [x], 1;\nthread 0 32\n  bar.sync 0;\n  ld.relaxed.gpu.global.u32 %r1, [x];\n  mbarrier.arrive.release.cta.shared::cta.b64 %rd1, [bar];\nreads 1 1\n"

def acquireWaitPlain : String :=
  "name a acquire try_wait loop, then a plain store that the other thread's load reads before its arrival completes the phase\nstatus question (T1201: ptxas issues a plain store before a relaxed loop's exit)\nexpect unseen\nblock 64\nlocal .shared .b64 bar;\ndecl .global .u32 x;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  bar.sync 0;\n  LW:\n  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  st.global.u32 [x], 1;\nthread 0 32\n  bar.sync 0;\n  ld.relaxed.gpu.global.u32 %r1, [x];\n  mbarrier.arrive.release.cta.shared::cta.b64 %rd1, [bar];\nreads 1 1\n"

def faultReached : String :=
  "name CoWR, the guarded line taken: a thread reads its own store, then a line guarded by the read's value being its store reads a never-written register\nstatus D82\nexpect bad\nblock 1\ndecl .global .u32 x;\ndecl .global .u32 y;\nthread 0 0\n  st.global.u32 [x], 1;\n  ld.global.u32 %r1, [x];\n  setp.eq.u32 %p1, %r1, 1;\n  @%p1 add.u32 %r2, %r9, 1;\n  st.global.u32 [y], %r1;\nfinal y = 0\n"

def faultInfeasible : String :=
  "name CoWR, the guarded line on a path coherence forbids: a line guarded by the read's value being other than its store reads a never-written register\nstatus D82; the load reads 1 (coherence)\nexpect forbidden\nblock 1\ndecl .global .u32 x;\ndecl .global .u32 y;\nthread 0 0\n  st.global.u32 [x], 1;\n  ld.global.u32 %r1, [x];\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 add.u32 %r2, %r9, 1;\n  st.global.u32 [y], %r1;\nfinal y = 0\n"

def exchLeftover : String :=
  "name Warp 0 writes shared s = 42 with atom.shared.exch before bar.sync 0; warp 1's spin after the barrier reads 42 and stores out = 1, whatever s held at launch\nrecords T651; hardware/index/admission-exit.md:9\nstatus PTX S:4177-4179, S:27538, S:26712-26717; ptxas 13.3 sm_103a exit=0\nnote Shared word s takes no initializer (S:4177-4179) and holds what earlier CTAs on its SM left there (T651). Warp 0's atom.relaxed.cta.shared.exch.b32 %r0, [s], 42 unconditionally writes 42 to [s] (S:27538), and bar.sync 0 publishes it to warp 1, whose spin reads 42 and stores [out] = 1 (allowed).\nnote Kept as the witness of a finding against relchk: Model.Op.upd matches (.rmw f, .num x) only and returns Val.leftover on Val.leftover, so warp 1's Op.spin reads Val.leftover, Op.ans is false, and relchk reports bad [hang], outcome forbidden.\nexpect allowed\nblock 64\nlocal .shared .u32 s;\ndecl .global .u32 out;\nthread 0 0\n  atom.relaxed.cta.shared.exch.b32 %r0, [s], 42;\n  bar.sync 0;\nthread 0 32\n  bar.sync 0;\n  L:\n  ld.relaxed.cta.shared.u32 %r1, [s];\n  setp.ne.u32 %p1, %r1, 42;\n  @%p1 bra L;\n  st.global.u32 [out], 1;\nfinal out = 1\n"

def tautologyExits : String :=
  "name A one-iteration spin loop on uninitialized shared memory whose exit test is %r1 == %r1 exits immediately and stores 1\nrecords T651; hardware/index/admission.md\nstatus PTX S:4177-4179, S:26343-26353 · T651: HW+ (unwritten shared load returns leftover 32-bit word)\nnote Shared variable s has leftover contents at launch (S:4177-4179, T651). For every 32-bit value %r1 read from [s], setp.eq.u32 %p1, %r1, %r1 sets %p1 = true, so @!%p1 bra L is not taken and [out] = 1 is stored. Allowed.\nexpect allowed\nlocal .shared .u32 s;\ndecl .global .u32 out;\nthread 0 0\n  L:\n  ld.relaxed.cta.shared.u32 %r1, [s];\n  setp.eq.u32 %p1, %r1, %r1;\n  @!%p1 bra L;\n  st.global.u32 [out], 1;\nfinal out = 1\n"

/-- `admission/spin-leftover-exit-holds-of-every-value`: a spin on a leftover shared word leaving when `r >= 0`
(unsigned), which every number meets. -/
def spinLeftoverEvery : String :=
  "name spin on leftover contents, exit r >= 0\nexpect bad\nblock 1\nlocal .shared .u32 s;\ndecl .global .u32 out;\n" ++
    "thread 0 0\n  L:\n  ld.relaxed.cta.shared.u32 %r1, [s];\n  setp.ge.u32 %p1, %r1, 0;\n  @!%p1 bra L;\n" ++
    "  st.global.u32 [out], 1;\nfinal out = 1\n"

/-- `admission/spin-leftover-exit-holds-of-no-value`: the same leaving when `r < 0` (unsigned), which no number meets. -/
def spinLeftoverNone : String :=
  "name spin on leftover contents, exit r < 0\nexpect bad\nblock 1\nlocal .shared .u32 s;\ndecl .global .u32 out;\n" ++
    "thread 0 0\n  L:\n  ld.relaxed.cta.shared.u32 %r1, [s];\n  setp.lt.u32 %p1, %r1, 0;\n  @!%p1 bra L;\n" ++
    "  st.global.u32 [out], 1;\nfinal out = 1\n"

def spinPredPos : String :=
  "name a spin leaving when setp.eq %r1, 0 is false under @%p1 bra: selp reads %p1 as 0, so out = 2\nstatus PTX S:15697-15784, S:26343-26353\nexpect forbidden\ngrid 2\ndecl .global .u32 x;\ndecl .global .u32 out;\nthread 0 0\n  st.relaxed.gpu.global.u32 [x], 4294967295;\nthread 1 0\n  L:\n  ld.relaxed.gpu.global.u32 %r1, [x];\n  setp.eq.u32 %p1, %r1, 0;\n  @%p1 bra L;\n  selp.u32 %r5, 1, 2, %p1;\n  st.relaxed.gpu.global.u32 [out], %r5;\nfinal out = 1\n"

def spinPredNeg : String :=
  "name a spin leaving when setp.ne %r1, 0 is true under @!%p1 bra: selp reads %p1 as 1, so out = 1\nstatus PTX S:15697-15784, S:26343-26353\nexpect forbidden\ngrid 2\ndecl .global .u32 x;\ndecl .global .u32 out;\nthread 0 0\n  st.relaxed.gpu.global.u32 [x], 4294967295;\nthread 1 0\n  L:\n  ld.relaxed.gpu.global.u32 %r1, [x];\n  setp.ne.u32 %p1, %r1, 0;\n  @!%p1 bra L;\n  selp.u32 %r5, 1, 2, %p1;\n  st.relaxed.gpu.global.u32 [out], %r5;\nfinal out = 2\n"

def spinPredSigned : String :=
  "name a signed spin leaving when setp.lt.s32 %r1, 0 is true under @!%p1 bra, on 0xFFFFFFFF (-1): selp reads %p1 as 1, so out = 1\nstatus PTX S:15697-15784, S:26343-26353\nexpect forbidden\ngrid 2\ndecl .global .u32 x;\ndecl .global .u32 out;\nthread 0 0\n  st.relaxed.gpu.global.u32 [x], 4294967295;\nthread 1 0\n  L:\n  ld.relaxed.gpu.global.u32 %r1, [x];\n  setp.lt.s32 %p1, %r1, 0;\n  @!%p1 bra L;\n  selp.u32 %r5, 1, 2, %p1;\n  st.relaxed.gpu.global.u32 [out], %r5;\nfinal out = 2\n"

def spinSigned : String :=
  "name a signed spin: setp.lt.s32 %r1, 0 keeps looping on 0xFFFFFFFF (-1), so it leaves only on the initial 0 and may hang\nstatus PTX S:15697-15784, S:26343-26353\nexpect allowed\ngrid 2\ndecl .global .u32 x;\ndecl .global .u32 out;\nthread 0 0\n  st.relaxed.gpu.global.u32 [x], 4294967295;\nthread 1 0\n  L:\n  ld.relaxed.gpu.global.u32 %r1, [x];\n  setp.lt.s32 %p1, %r1, 0;\n  @%p1 bra L;\n  st.relaxed.gpu.global.u32 [out], 1;\nfinal out = 1\n"

/-- `evtchk`'s mark and verdict for a litmus text (`Runner.runOf`, `Runner.reportOf`), within `fuel` steps a
thread and `progs` programs, with `--full` when `full`, and `badChecked` where the check accepted a found fault, hang or
undefined run (`Main.lean`). -/
def report (full : Bool) (fuel progs : Nat) (text : String) (badChecked : Bool := false) :
    Option (String × String) := do
  let T ← (testOf text).toOption
  let (m, v) := reportOf T (Id.run (runOf full T fuel progs)) badChecked
  pure (m.name, v)

/--: the initialized flag stays 0, so the acquiring poll never leaves. -/
def fullHang : String :=
  "name An outcome-only litmus whose full search finds a hang\nexpect forbidden\ndecl .global .u32 flag;\nthread 0 0\n" ++
    "  POLL:\n  ld.acquire.gpu.global.u32 %r0, [flag];\n  setp.eq.u32 %p0, %r0, 0;\n  @%p0 bra POLL;\nreads 0 1\n"

/-- Thread 0 polls a flag thread 1 sets only where it read `y` before thread 2's store: a complete run where it did,
a hang where it did not; `flag = 2` is never written. -/
def someHang : String :=
  "name a hang beside a complete run\nexpect forbidden\nblock 96\ndecl .global .u32 flag;\ndecl .global .u32 y;\n" ++
    "thread 0 0\n  POLL:\n  ld.acquire.gpu.global.u32 %r0, [flag];\n  setp.eq.u32 %p0, %r0, 0;\n  @%p0 bra POLL;\n" ++
    "thread 0 32\n  ld.relaxed.gpu.global.u32 %r1, [y];\n  setp.eq.u32 %p1, %r1, 0;\n" ++
    "  @%p1 st.relaxed.gpu.global.u32 [flag], 1;\nthread 0 64\n  st.relaxed.gpu.global.u32 [y], 1;\nfinal flag = 2\n"

/-- Thread 0 sets a flag only where it reads both of thread 1's, and thread 1 then polls it: a run where it read both
completes, every other hangs, and the search reaches the first only by regrowing a stall of another
(`Found.unwalked`). -/
def onlyRegrown : String :=
  "name the one run that completes is found from a stall\nexpect forbidden\ngrid 2\ndecl .global .u32 a;\n" ++
    "decl .global .u32 b;\ndecl .global .u32 f;\nthread 0 0\n  ld.acquire.gpu.global.u32 %r0, [a];\n" ++
    "  setp.eq.u32 %p0, %r0, 0;\n  @%p0 bra E;\n  ld.acquire.gpu.global.u32 %r1, [b];\n  setp.eq.u32 %p0, %r1, 0;\n" ++
    "  @%p0 bra E;\n  st.release.gpu.global.u32 [f], 1;\n  E:\n  ret;\nthread 1 0\n  st.release.gpu.global.u32 [a], 1;\n" ++
    "  st.release.gpu.global.u32 [b], 1;\n  L:\n  ld.acquire.gpu.global.u32 %r2, [f];\n  setp.eq.u32 %p1, %r2, 0;\n" ++
    "  @%p1 bra L;\n"

/--: thread 0 polls a flag that stays 0; thread 1's read gives it two runs,
so two programs. -/
def deferredStall : String :=
  "name A stall before the search reaches its program bound\nexpect bad\ngrid 2\ndecl .global .u32 flag;\n" ++
    "decl .global .u32 choice;\ndecl .global .u32 sink;\nthread 0 0\n  POLL:\n  ld.acquire.gpu.global.u32 %r0, [flag];\n" ++
    "  setp.eq.u32 %p0, %r0, 0;\n  @%p0 bra POLL;\nthread 1 0\n  ld.weak.global.u32 %r1, [choice];\n" ++
    "  setp.eq.u32 %p1, %r1, 0;\n  @%p1 st.weak.global.u32 [sink], 1;\nreads 0 1\n"

/-- Two warps meet at `bar.warp.sync`, then each loads `x` (initially 2, then 1 and 3 by a third warp) and stores it:
nine programs, the outcome's the last the search judges. -/
def meetChoices : String :=
  "name meetings then choices\nexpect allowed\nblock 96\ndecl .global .u32 x = 2;\ndecl .global .u32 out0;\n" ++
    "decl .global .u32 out1;\nthread 0 0\n  bar.warp.sync 0xffffffff;\n  ld.relaxed.gpu.global.u32 %r1, [x];\n" ++
    "  st.global.u32 [out0], %r1;\nthread 0 32\n  bar.warp.sync 0xffffffff;\n  ld.relaxed.gpu.global.u32 %r1, [x];\n" ++
    "  st.global.u32 [out1], %r1;\nthread 0 64\n  st.relaxed.gpu.global.u32 [x], 1;\n" ++
    "  st.relaxed.gpu.global.u32 [x], 3;\nfinal out0 = 3\nfinal out1 = 3\n"

/-- A thread reads `choice`, 0 or 1 (another CTA's store): two programs; `sink = 2` is never written. -/
def twoPrograms : String :=
  "name two programs\nexpect forbidden\ngrid 2\ndecl .global .u32 choice;\ndecl .global .u32 sink;\nthread 0 0\n" ++
    "  st.relaxed.gpu.global.u32 [choice], 1;\nthread 1 0\n  ld.relaxed.gpu.global.u32 %r1, [choice];\n" ++
    "  setp.eq.u32 %p1, %r1, 0;\n  @%p1 st.global.u32 [sink], 1;\nfinal sink = 2\n"

/-- Three stores, the last giving the outcome. -/
def threeSteps : String :=
  "name three steps\nexpect allowed\ndecl .global .u32 x;\nthread 0 0\n  st.global.u32 [x], 1;\n  st.global.u32 [x], 2;\n" ++
    "  st.global.u32 [x], 3;\nfinal x = 3\n"

/-- Seventeen threads each polling a flag that stays 0: more than `2 ^ 16` choices of who waits where, which the stall
search does not decide (`Prog.stalls`). -/
def manyWaits : String :=
  "name seventeen polls\nexpect bad\ngrid 17\ndecl .global .u32 flag;\n" ++
    String.join ((List.range 17).map fun i => s!"thread {i} 0\n  P{i}:\n  ld.relaxed.gpu.global.u32 %r0, [flag];\n" ++
      s!"  setp.eq.u32 %p0, %r0, 0;\n  @%p0 bra P{i};\n")

theorem full_search_hang :
    report true 400 64 someHang = some ("PASS", "bad [hang], outcome forbidden") ∧
      report false 400 64 someHang = some ("PASS", "bad [hang], outcome forbidden") ∧
      report true 400 64 fullHang = some ("PASS", "bad [hang], outcome forbidden") ∧
      report false 400 64 fullHang = some ("PASS", "bad [hang], outcome forbidden") := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-- The default run finds under `forbidden` what the full search does; under `unseen`, whose mark reads no outcome, it
leaves the stall searches out and says the outcome is not found, never forbidden. -/
theorem regrown_outcome_found :
    report false 400 64 onlyRegrown = some ("MISS", "bad [hang], outcome admitted, search stopped at the witness") ∧
      report false 400 64 (onlyRegrown.replace "expect forbidden" "expect unseen\nprogram clean") =
        some ("MISS", "bad [hang], outcome not found") := by
  constructor <;> native_decide

theorem bound_keeps_stall :
    report false 400 1 deferredStall = some ("PASS", "bad [hang], outcome not found, search stopped at the witness") ∧
      report false 400 2 deferredStall = some ("PASS", "bad [hang], outcome not found, search stopped at the witness") ∧
      report true 400 1 deferredStall = some ("PASS", "bad [hang], outcome not found (program bound)") := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-- A `bad` line naming fault kinds passes only on a verdict showing each (`Runner.Verdict.shows`), and the search
goes on until it has them (`Runner.needOf`): the deferred stall hangs and races nowhere, so `bad [race]` fails where
`bad [hang]` passes; the mutual spin with plain stores races and hangs, and `bad [race, hang]` finds both. -/
theorem kinds_named :
    (report false 400 64 (deferredStall.replace "expect bad" "expect bad [hang]")).map (·.1) = some "PASS" ∧
      (report false 400 64 (deferredStall.replace "expect bad" "expect bad [race]")).map (·.1) = some "FAIL" ∧
      (report false 400 64 (spinPlain.replace "expect unseen" "expect bad [race, hang]")).map (·.1) = some "PASS" := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

theorem bound_counts_programs :
    report false 400 9 meetChoices =
        some ("PASS", "no fault found, outcome admitted, search stopped at the witness") ∧
      report false 400 8 meetChoices = some ("FAIL", "UNDECIDED no fault found, outcome not found (program bound)") := by
  constructor <;> native_decide

theorem program_bound_open :
    report false 400 1 twoPrograms = some ("FAIL", "UNDECIDED no fault found, outcome not found (program bound)") ∧
      report false 400 2 twoPrograms = some ("PASS", "clean, outcome forbidden") := by
  constructor <;> native_decide

theorem run_bound_open :
    report false 2 64 threeSteps = some ("FAIL", "UNDECIDED no fault found, outcome not found (run bound)") ∧
      report false 400 64 threeSteps =
        some ("PASS", "no fault found, outcome admitted, search stopped at the witness") := by
  constructor <;> native_decide

theorem stall_undecided_open :
    report false 400 64 manyWaits =
      some ("FAIL", "UNDECIDED no fault found, outcome not found (stall search undecided)") := by
  native_decide

/-- `litmus/numerics/approx-div-zero-bound-bad`'s program under expectation lines `e`: `div.approx.f32` of 0 by 2, a
trap where the result is 0x80000002, two ulps below 0, inside the bound (S:12210–12213). -/
def divZeroBound (e : String) : String :=
  "name div.approx.f32 of 0 by 2 can trap at two ulps below 0\n" ++ e ++ "thread 0 0\n  mov.b32 %f1, 0x00000000;\n" ++
    "  mov.b32 %f2, 0x40000000;\n  div.approx.f32 %f3, %f1, %f2;\n  mov.b32 %f4, 0x80000002;\n" ++
    "  setp.eq.f32 %p1, %f3, %f4;\n  @!%p1 bra DONE;\n  trap;\n  DONE:\n  exit;\n"

theorem checked_witness_settles_unseen :
    report true 400 2 (divZeroBound "expect unseen\nprogram bad\n") =
        some ("FAIL", "UNDECIDED bad [undefined], outcome admitted (program bound)") ∧
      report true 400 2 (divZeroBound "expect unseen\nprogram bad\n") (badChecked := true) =
        some ("PASS", "bad [undefined], outcome admitted (program bound)") ∧
      report true 400 2 (divZeroBound "expect bad\n") =
        some ("PASS", "bad [undefined], outcome admitted (program bound)") ∧
      report true 400 64 (divZeroBound "expect unseen\nprogram bad\n") =
        some ("PASS", "bad [undefined], outcome admitted") := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-- The divisor, 2^-127 unflushed, is below PTX's error-bound range (S:12212–12213). The model leaves the result open.
The search tries IEEE's quotient alone, so it finds the outcome and the verdict stays undecided. Removing the divisor's write instead gives an undefined step (D82). -/
theorem approx_empty_open :
    let divide (init : List String) := String.intercalate "\n" (
      ["name Fast division with an unbounded or undefined input", "expect allowed", "program clean",
        "block 1", "thread 0 0", "  mov.b32 %f1, 0x40800000;"] ++ init ++
      ["  div.approx.f32 %f3, %f1, %f2;"])
    report true 400 64 (divide ["  mov.b32 %f2, 0x00400000;"]) =
      some ("FAIL", "UNDECIDED no fault found, outcome admitted (an open value tried over the written values only)") ∧
    report true 400 64 (divide []) = some ("MISS", "bad [undefined], outcome admitted") := by
  constructor <;> native_decide

theorem exit_holds : summary exitAtBarrier = some (["hang"], false) := by native_decide

theorem nonexited_holds : summary nonexitedHolds = some (["hang"], false) := by native_decide

theorem deadlock_plain : summary deadlockPlain = some (["hang"], false) := by native_decide

theorem deadlock_relaxed : summary deadlockRelaxed = some (["hang"], false) := by native_decide

theorem spin_relaxed : summary spinRelaxed = some (["hang"], false) := by native_decide

theorem spin_plain : summary spinPlain = some (["race", "hang"], true) := by native_decide

theorem spin_clears_byte : summary spinClearsByte = some ([], true) := by native_decide

theorem spin_own_relay : summary spinOwnRelay = some (["hang"], false) := by native_decide

theorem relaxed_wait_plain : summary relaxedWaitPlain = some (["race"], true) := by native_decide

theorem relaxed_wait_relaxed : summary relaxedWaitRelaxed = some ([], true) := by native_decide

theorem acquire_wait_plain : summary acquireWaitPlain = some ([], false) := by native_decide

theorem fault_reached : summary faultReached = some (["undefined"], true) := by native_decide

theorem fault_infeasible : summary faultInfeasible = some ([], false) := by native_decide

theorem exch_leftover : summary exchLeftover = some ([], true) := by native_decide

theorem spin_leftover_every : summary spinLeftoverEvery = some (["undefined"], true) := by native_decide

/-- Load buffering through two loops that never repeat (`r >= 0`, unsigned): each thread stores after its loop, which
waits for nothing, so both may read 1, as T016 saw behind a dependency on nothing. Read as waits, the loops forbid it. -/
def neverRepeats : String :=
  "name load buffering through loops that never repeat\nstatus PTX S:7527-7531\nexpect unseen\ngrid 2\n" ++
  "decl .global .u32 x;\ndecl .global .u32 y;\n" ++ String.join ([("0","x","y"),("1","y","x")].map fun (c, l, s) =>
    s!"thread {c} 0\n  L{c}:\n  ld.relaxed.gpu.global.u32 %r1, [{l}];\n  setp.ge.u32 %p1, %r1, 0;\n  @!%p1 bra L{c};\n" ++
    s!"  st.relaxed.gpu.global.u32 [{s}], 1;\n  st.global.u32 [{l}+4], %r1;\n") |>.replace "u32 x;" "u32 x[2];" |>.replace "u32 y;" "u32 y[2];"
    |>.append "final x+4 = 1\nfinal y+4 = 1\n"

theorem never_repeats : summary neverRepeats = some (["undefined"], true) := by native_decide

theorem spin_leftover_none : summary spinLeftoverNone = some (["hang"], false) := by native_decide

theorem spin_pred_pos : summary spinPredPos = some ([], false) := by native_decide

theorem spin_pred_neg : summary spinPredNeg = some ([], false) := by native_decide

theorem spin_pred_signed : summary spinPredSigned = some ([], false) := by native_decide

theorem spin_signed : summary spinSigned = some (["hang"], true) := by native_decide

theorem tautology_undefined : summary tautologyExits = some (["undefined"], true) := by native_decide

/-- The checker's coherence orders are the model's (`Check.Prog.coConsistent`, `WF.co_trans` with `co_irrefl`): three
writers whose keys overlap pairwise (three MMAs' masked rows over cells {0, 1}, {1, 2}, {0, 2}) ordered in a cycle are
none; the same writers in a line are one; four in a cycle whose chains' ends share no key are one, as `co_trans`
relates only overlapping ends; two keys ordering two shared writers both ways are none. Wrong readings separated: keys
compared two at a time (the check before, which took the cycle); one order over all writers (which drops the four). -/
theorem co_consistent : Check.Prog.coConsistent [[1, 2], [2, 3], [3, 1]] = false ∧
    Check.Prog.coConsistent [[1, 2], [2, 3], [1, 3]] = true ∧
    Check.Prog.coConsistent [[1, 2], [2, 3], [3, 4], [4, 1]] = true ∧
    Check.Prog.coConsistent [[1, 2], [2, 1]] = false := by decide

#print axioms spin_pred_pos
#print axioms spin_pred_neg
#print axioms spin_pred_signed
#print axioms spin_signed
#print axioms exit_holds
#print axioms nonexited_holds
#print axioms deadlock_plain
#print axioms deadlock_relaxed
#print axioms spin_relaxed
#print axioms spin_plain
#print axioms spin_clears_byte
#print axioms spin_own_relay
#print axioms relaxed_wait_plain
#print axioms relaxed_wait_relaxed
#print axioms acquire_wait_plain
#print axioms fault_reached
#print axioms fault_infeasible
#print axioms exch_leftover
#print axioms spin_leftover_every
#print axioms spin_leftover_none
#print axioms tautology_undefined
#print axioms never_repeats
#print axioms full_search_hang
#print axioms bound_keeps_stall
#print axioms bound_counts_programs
#print axioms program_bound_open
#print axioms run_bound_open
#print axioms stall_undecided_open
#print axioms checked_witness_settles_unseen
#print axioms approx_empty_open

/-! ## What every realization holds prunes no admitted realization

The search drops the coherence orders and the reads' sources that contradict what every realization holds
(`Prog.fixedCause`, `Prog.fixedBefore`): its program's own base causality, completions and proxy fences, and what waits
for what. On the hand-built rows (`Rows.lean`: bulk copies, proxy fences, relays through completions, a cycle through two
completions), `admittedRuns` gives exactly the admitted realizations of its specification `admittedRunsFold` (every
candidate judged, every coherence order and source tried), in its order (`rows_exact`); and the pruning drops some
coherence order or source there (`rows_pruned`), so the rows test it. -/

/-- A list of realizations, compared by their reads-from, coherence and Fence-SC orders. -/
def realsOf (rs : List (Check.Wit × Check.Facts)) : List (List (List Nat) × List (List Nat) × List Nat) :=
  rs.map fun (W, _) => (W.R.rf.toList, W.R.co.toList, W.R.sc)

def allRows : List Rows.Row :=
  Rows.obsRows ++ Rows.groupRows ++ Rows.triwarp1Rows ++ Rows.fencePlaceRows ++ Rows.bulkFenceRows ++ Rows.orderRows

/-- Row `r`'s admitted realizations are its specification's. -/
def rowExact (r : Rows.Row) : Bool :=
  let P := r.P.prog
  realsOf P.admittedRuns == realsOf (Exact.admittedRunsFold P)

theorem rows_exact : allRows.all rowExact = true := by native_decide

/-- Some row's coherence orders or sources the pruning drops: fewer orders keep the fixed causality than there are, or
some read's sources under some kept order fewer than `rfOpts` gives. -/
theorem rows_pruned : allRows.any (fun r => let P := r.P.prog
    let S := P.tabs
    let K := P.fixedCause S
    let H := P.fixedBefore S
    (P.coOpts (Check.Wit.look K)).length < (P.coOpts fun _ _ => false).length ||
      (P.coOpts (Check.Wit.look K)).any fun co => (P.rfOpts co).zipIdx.any fun (os, e) =>
        (os.filter (P.keepsSources K H co.toArray e)).length < os.length) = true := by native_decide

/-- A release and an acquire hand `x = 5` to a peer, which loads `x` by `load`: it sees the flag and answers 0. -/
def ncStale (load : String) : String :=
  "name nc stale\nexpect allowed\nblock 2\ndecl .global .u32 x;\ndecl .global .u32 f;\nthread 0 0\n" ++
    "  st.global.u32 [x], 5;\n  st.release.gpu.global.u32 [f], 1;\nthread 0 1\n" ++
    s!"  ld.acquire.gpu.global.u32 %r2, [f];\n  {load}.u32 %r1, [x];\nreads 1 1 0\n"

/-- The pruning keeps an `ld.global.nc`'s older sources: no order within a launch leads to it (D-NC), so it
may return the value before a store caused before it, where a plain load may not. -/
theorem nc_unpruned :
    report false 400 64 (ncStale "ld.global.nc") =
      some ("PASS", "bad [race], outcome admitted, search stopped at the witness") ∧
    report false 400 64 (ncStale "ld.global") =
      some ("FAIL", "bad [race], outcome forbidden") := by
  constructor <;> native_decide

#print axioms rows_exact
#print axioms rows_pruned
#print axioms nc_unpruned

/-! ## The coherence-order cuts drop no realization

The loop the search takes realizations from (`Prog.Sampled`) drops a coherence order before it is complete where a read
its chosen keys decide has no source left (the dead cut), or, at a key with a choice while the last complete order gave
no candidate, where `cutFold`'s judgment rejects the reads that part forces (the judge cut; `Prog.cutsOrder`): argued,
not proved, to drop only orders under which `cutFold` gives no candidate (`coFold_eq` states the uncut fold). On every
program `evtchk` judges of two litmus files, `Sampled`'s realizations are the uncut fold's, in its order, and so are
those of the fold judging every partial order, which cuts every partial order `Sampled` cuts and so every one the dead
cut alone cuts (`cuts_exact`); and there the uncut fold has realizations, and the dead cut drops orders in the one file,
the judge judging every partial order more in the other (`cuts_fire`). -/

/-- A file where the dead cut drops coherence orders. -/
def deadFile : String := include_str "../../litmus/open-faults/aligned-bar-sync-within-warp-loop-skew-bad-repaired.litmus"

/-- A file where judging every partial order drops coherence orders the dead cut keeps. -/
def judgeFile : String := include_str "../../litmus/memory/lock-cas-acq-rel-gpu-exch-unlock-no-lost-update.litmus"

/-- The programs `evtchk`'s run of a litmus text judges (`Runner.runOf`, `Found.judged`). -/
def judgedOf (text : String) : List Check.Prog :=
  ((testOf text).toOption.map fun T => (Id.run (runOf false T 400 64)).judged.map (·.1)).getD []

/-- The coherence orders `coFold` reaches dropping those `cutsOrder` cuts (none, or with the judge or not), and
`cutFold`'s realizations over them, sampled as `Sampled` samples. -/
def cutRealsOf (P : Check.Prog) (judge : Option Bool) :
    Nat × List (List (List Nat) × List (List Nat) × List Nat) :=
  let S := P.tabs
  let K := P.fixedCause S
  let H := P.fixedBefore S
  let byKey : {t // t = P.readsByKey} := ⟨P.readsByKey, rfl⟩
  P.coFold (Check.Wit.look K) (fun _ => false)
    (fun (n, rs) co => (n + 1, rs ++ realsOf ((P.cutRuns S K H co true).2.flatMap (·.2)))) (0, [])
    fun _ j co => judge.any (P.cutsOrder S K H byKey · j co)

/-- `Sampled`'s realizations, in its order. -/
def sampledReals (P : Check.Prog) : List (List (List Nat) × List (List Nat) × List Nat) := Id.run do
  let mut rs := []
  for w in Check.Prog.Sampled.mk P do
    if let some w := w then rs := rs ++ [w]
  return realsOf rs

/-- `P`'s realizations under `Sampled` and under the cuts judging every partial order are the uncut fold's. -/
def cutsExact (P : Check.Prog) : Bool :=
  let all := (cutRealsOf P none).2
  sampledReals P == all && (cutRealsOf P (some true)).2 == all

theorem cuts_exact : (judgedOf deadFile ++ judgedOf judgeFile).all cutsExact = true := by native_decide

theorem cuts_fire :
    (judgedOf deadFile).any (fun P => !(cutRealsOf P none).2.isEmpty &&
      decide ((cutRealsOf P (some false)).1 < (cutRealsOf P none).1)) = true ∧
    (judgedOf judgeFile).any (fun P => !(cutRealsOf P none).2.isEmpty &&
      decide ((cutRealsOf P (some true)).1 < (cutRealsOf P (some false)).1)) = true := by
  constructor <;> native_decide

#print axioms cuts_exact
#print axioms cuts_fire

/-! ## A value left open and tried over the program's values only leaves the outcome open

Two places where the search tried a value the model leaves open over the program's values only, or not in every
combination, yet printed a decided outcome (a collaborator, issue #744, finding 3): an MMA's word on a nonfinite or
non-numeric input (`Mma.outs`' none, D37), proposed from 0, 1 and the program's values, the open words together; and
two or more of a `tcgen05.ld`'s registers on leftover cells, each tried with every program value but together
(`cycle`). Each now counts as open (`choices`, `Found.opened`): on leftover inputs the flag is set, on numbers it is not
(`mma_open_word`, `tcld_open_pair`; registers nothing reads after take one value, `tcld_dead_pair`), and a collaborator's two-register load prints its outcome undecided (`tcld_leftover_pair`;
before: `PASS … outcome forbidden`), while the vector load's control finds it admitted (`ld_leftover_pair`). -/

/-- One thread on `Fin 3` registers running `i`, alone in its warp, CTA and cluster: shared bytes at their addresses, a Tensor Memory cell past them. -/
def envOne (i : Instr (Fin 3)) : Env (Fin 3) Nat :=
  { code := [(none, i), (none, .exit)], tid := 0,
    locate := fun sp _ a => if sp = .sp .shared then some a else
      if sp = .sp .tmem ∧ a / 2 ^ 16 < 128 ∧ a % 2 ^ 16 < 512 then some (1000000 + a) else none,
    wgLanes := 1, ctaSize := 32, cluSize := 1, leader := fun _ => 0, policy := cachePolicies.contains, bar := fun _ => 100, round := fun m => m, meet := fun _ k => 200 + k }

/-- A shared-memory descriptor (start 0, leading 8, stride 16, version 1) and an M = 64, N = 8 instruction descriptor
(f16 inputs, f32 accumulator). -/
def descOne : Nat := 8 * 2 ^ 16 + 16 * 2 ^ 32 + 2 ^ 46
def idesc64x8 : Nat := 16 + 2 ^ 17 + 4 * 2 ^ 24

def mma64 : Instr (Fin 3) := .mma .f16 (.imm 0) 0 (.imm descOne) none (.imm descOne) (.imm idesc64x8) [] none (.imm 0)

/-- `choices` for one thread's line `i`, whose unit's first two reads return `v` (`Slots`: unit 0's read `j` is
`2 * pair 0 j + 1`), 0 and 1 the program's values. -/
def choicesOn (env : Env (Fin 3) Nat) (i : Instr (Fin 3)) (v : Val) : List Taken × Bool :=
  choices env {} (fun _ => 0) (.ofList ([0, 1].map fun j => (2 * Nat.pair 0 j + 1, v))) none false [0, 1] i

theorem mma_open_word :
    (choicesOn (envOne mma64) mma64 .leftover).2 = true ∧
      (choicesOn (envOne mma64) mma64 (.num 0)).2 = false := by
  native_decide

def tcLd2 : Instr (Fin 3) := .tcLd .s32x32b false [0, 1] (.imm 0) 0 0

/-- `tcLd2` followed by a store of both registers it loads. -/
def envUse : Env (Fin 3) Nat :=
  { envOne tcLd2 with code := [(none, tcLd2), (none, .st .weak (.sp .shared) 4 (.shared 0) [.reg 0, .reg 1]),
      (none, .exit)] }

theorem tcld_open_pair :
    (choicesOn envUse tcLd2 .leftover).2 = true ∧
      (choicesOn envUse tcLd2 (.num 5)).2 = false := by
  native_decide

/-- Registers nothing reads after (`tailLive`: `tcLd2` then `exit`) take one value each, and leave nothing open. -/
theorem tcld_dead_pair :
    (choicesOn (envOne tcLd2) tcLd2 .leftover).1.length = 1 ∧
      (choicesOn (envOne tcLd2) tcLd2 .leftover).2 = false ∧
      (choicesOn envUse tcLd2 .leftover).1.length = 2 := by
  native_decide

/-- a collaborator's `tcld-x2-cycle-leftover-diff.litmus`: two leftover cells loaded, their difference
stored; the cells a 512-column grant's (at column 0, its only base), so leftover contents, freed after `wait::ld`. The
wait passes the load on to the deallocation, a synchronous `tcgen05` instruction (`Exec.tcgen05`, S:41118–41121), so
the load's read does not race the free. -/
def tcldLeftoverPair : String :=
  "name tcld x2 leftover\nexpect forbidden\nblock 1\ndecl .global .u32 out;\nlocal .shared .align 4 .b32 a;\n" ++
    "thread 0 0\n  tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [a], 512;\n" ++
    "  tcgen05.fence::after_thread_sync;\n  mov.u32 %r0, 0;\n" ++
    "  tcgen05.ld.sync.aligned.32x32b.x2.b32 {%r1, %r2}, [%r0];\n  sub.u32 %r3, %r2, %r1;\n  st.global.u32 [out], %r3;\n" ++
    "  tcgen05.wait::ld.sync.aligned;\n  tcgen05.dealloc.cta_group::1.sync.aligned.b32 %r0, 512;\nfinal out = 1\n"

/-- Its control, `ld-v2-foldr-leftover-diff.litmus`: two leftover shared words by one vector load. -/
def ldLeftoverPair : String :=
  "name ld v2 leftover\nexpect forbidden\nblock 1\ndecl .global .u32 out;\nlocal .shared .align 8 .u32 sh[2];\n" ++
    "thread 0 0\n  ld.shared.v2.u32 {%r1, %r2}, [sh];\n  sub.u32 %r3, %r2, %r1;\n  st.global.u32 [out], %r3;\nfinal out = 1\n"

theorem tcld_leftover_pair : report false 400 64 tcldLeftoverPair =
    some ("FAIL", "UNDECIDED bad [leftover], outcome not found (an open value tried over the written values only)") := by
  native_decide

theorem ld_leftover_pair : report false 400 64 ldLeftoverPair =
    some ("MISS", "no fault found, outcome admitted, search stopped at the witness") := by
  native_decide

/-! ## A stall in a program no realization gives

The grown search regrows each read that took a number at each other value the program writes (`Search.grow`'s
speculation), so a program whose run reads a value no write gives it is judged too; its stall search counts a stall only
with a realization that takes each thread along its run to its wait (`GS.performs`), so such a program, no run, has no
stall. Thread 0 reads `n`, always 1, and arrives on FULL unless it
read 0; thread 32 waits for FULL's phase 0: clean (`stall_unrealized_read`), as with the read a `mov` of 1
(`stall_unrealized_mov`). finding: without that test the run reading 0 was a hang. -/

def stallUnrealizedRead : String :=
  "name stall unrealized read\nexpect allowed\nprogram clean\nblock 64\ndecl .global .u32 n[1] = {1};\n" ++
    "local .shared .align 8 .b64 full;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [full], 1;\n  barrier.sync 0;\n" ++
    "  ld.global.u32 %r5, [n];\n  setp.eq.u32 %p2, %r5, 0;\n  @%p2 bra D;\n" ++
    "  mbarrier.arrive.release.cta.shared::cta.b64 _, [full];\n  D:\nthread 0 32\n  barrier.sync 0;\n  F:\n" ++
    "  mbarrier.try_wait.parity.shared::cta.b64 %p1, [full], 0;\n  @!%p1 bra F;\nreads 0 1\n"

/-- The same with thread 0's trip test on a `mov` of 1. -/
def stallUnrealizedMov : String :=
  "name stall unrealized mov\nexpect allowed\nprogram clean\nblock 64\ndecl .global .u32 n[1] = {1};\n" ++
    "local .shared .align 8 .b64 full;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [full], 1;\n  barrier.sync 0;\n" ++
    "  mov.u32 %r5, 1;\n  setp.eq.u32 %p2, %r5, 0;\n  @%p2 bra D;\n" ++
    "  mbarrier.arrive.release.cta.shared::cta.b64 _, [full];\n  D:\nthread 0 32\n  barrier.sync 0;\n  F:\n" ++
    "  mbarrier.try_wait.parity.shared::cta.b64 %p1, [full], 0;\n  @!%p1 bra F;\n"

theorem stall_unrealized_read : report false 400 64 stallUnrealizedRead = some ("PASS", "clean, outcome admitted") := by
  native_decide

theorem stall_unrealized_mov : report false 400 64 stallUnrealizedMov = some ("PASS", "clean, outcome admitted") := by
  native_decide

/-! ## A speculated program that changes an event, not only a value

A speculated program no write realizes is judged where it differs from its parent in more than values read and writes no
read sees (`GS.differs`: an event, or a value written where a read looks): a qualifier, a fence or a meeting counts.
Thread 0 reads `x`; reading 1 it stores the flag `f` relaxed, not release, and writes `z`; thread 1 writes `z`, and, acquiring the flag and then reading 0 from `d1` and `d2`,
which thread 0 wrote before it, writes `x = 1`: possible only where the flag is relaxed. That program, speculated, writes
`x = 1` in no realization; judged, its replays reach the race on `z` (`spec_qualifier`). The reviewer's probe of a cut
comparing only the bytes a read sees, which found the program clean. -/

def specQualifier : String :=
  "name spec qualifier\nexpect bad\ngrid 2\ndecl .global .align 128 .u32 x[32];\n" ++
    "decl .global .align 128 .u32 f[32];\ndecl .global .align 128 .u32 d1[32];\n" ++
    "decl .global .align 128 .u32 d2[32];\ndecl .global .align 128 .u32 z[32];\nthread 0 0\n" ++
    "  ld.relaxed.gpu.global.u32 %r1, [x];\n  st.relaxed.gpu.global.u32 [d1], 1;\n" ++
    "  st.relaxed.gpu.global.u32 [d2], 1;\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra REL;\n" ++
    "  st.relaxed.gpu.global.u32 [f], 1;\n  st.global.u32 [z], 1;\n  bra END;\n  REL:\n" ++
    "  st.release.gpu.global.u32 [f], 1;\n  bra END;\n  END:\n  mov.b32 %r9, 0;\nthread 1 0\n" ++
    "  st.global.u32 [z], 2;\n  ld.acquire.gpu.global.u32 %r1, [f];\n" ++
    "  ld.relaxed.gpu.global.u32 %r2, [d1];\n  ld.relaxed.gpu.global.u32 %r3, [d2];\n" ++
    "  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra E1;\n  setp.ne.u32 %p2, %r2, 0;\n  @%p2 bra E1;\n" ++
    "  setp.ne.u32 %p3, %r3, 0;\n  @%p3 bra E1;\n  st.relaxed.gpu.global.u32 [x], 1;\n  E1:\n" ++
    "  mov.b32 %r9, 0;\n"

theorem spec_qualifier : report true 400 64 specQualifier = some ("PASS", "bad [race], outcome admitted") := by
  native_decide

/-! ## Constant updates and width bounds on leftover contents (`Check.updVal`, `Wit.freeW`, `Wit.meets`) -/

def leftoverU8 (v : Nat) : String :=
  s!"name leftover u8 load\nexpect forbidden\nblock 1\nlocal .shared .u32 s;\nthread 0 0\n  ld.shared.u8 %r0, [s];\nreads 0 {v}\n"

def atomOnLeftover (ins : String) (fin : Nat) : String :=
  "name atom on leftover\nexpect forbidden\nblock 1\nlocal .shared .u32 s;\nthread 0 0\n  " ++ ins ++
    s!"\nfinal s = {fin}\n"

theorem meets_u8_out_of_width : summary (leftoverU8 256) = some ([], false) := by native_decide

theorem meets_u8_in_width : summary (leftoverU8 255) = some ([], true) := by native_decide

theorem exch_leftover_const :
    summary (atomOnLeftover "atom.relaxed.cta.shared.exch.b32 %r0, [s], 42;" 99) = some ([], false) ∧
    summary (atomOnLeftover "atom.relaxed.cta.shared.exch.b32 %r0, [s], 42;" 42) = some ([], true) := by
  constructor <;> native_decide

theorem and_zero_leftover :
    summary (atomOnLeftover "atom.relaxed.cta.shared.and.b32 %r0, [s], 0;" 99) = some ([], false) ∧
    summary (atomOnLeftover "atom.relaxed.cta.shared.and.b32 %r0, [s], 0;" 0) = some ([], true) := by
  constructor <;> native_decide

theorem or_ones_leftover :
    summary (atomOnLeftover "atom.relaxed.cta.shared.or.b32 %r0, [s], 0xffffffff;" 99) = some ([], false) ∧
    summary (atomOnLeftover "atom.relaxed.cta.shared.or.b32 %r0, [s], 0xffffffff;" 0xffffffff) =
      some ([], true) := by
  constructor <;> native_decide

theorem min_zero_u32_leftover :
    summary (atomOnLeftover "atom.relaxed.cta.shared.min.u32 %r0, [s], 0;" 99) = some ([], false) ∧
    summary (atomOnLeftover "atom.relaxed.cta.shared.min.u32 %r0, [s], 0;" 0) = some ([], true) := by
  constructor <;> native_decide

theorem min_zero_s32_leftover :
    summary (atomOnLeftover "atom.relaxed.cta.shared.min.s32 %r0, [s], 0;" 0xffffffff) =
      some ([], true) := by native_decide

theorem cas_leftover :
    summary (atomOnLeftover "atom.relaxed.cta.shared.cas.b32 %r0, [s], 0, 42;" 99) =
      some ([], true) := by native_decide

def bulkReduceAfterLeftoverCopy (op : String) (fin : Nat) : String :=
  "name bulk reduce after leftover copy\nexpect forbidden\nblock 1\n" ++
    "decl .global .align 16 .u32 g[4];\nlocal .shared .align 16 .b8 raw[16];\nlocal .shared .align 16 .u32 buf[4];\n" ++
    "thread 0 0\n  mov.u32 %r0, 0;\n  st.shared.v4.u32 [buf], {%r0, %r0, %r0, %r0};\n" ++
    "  fence.proxy.async.shared::cta;\n  cp.async.bulk.global.shared::cta.bulk_group [g], [raw], 16;\n" ++
    "  cp.async.bulk.commit_group;\n  cp.async.bulk.wait_group 0;\n" ++
    s!"  cp.reduce.async.bulk.global.shared::cta.bulk_group.{op} [g], [buf], 16;\n" ++
    s!"  cp.async.bulk.commit_group;\n  cp.async.bulk.wait_group 0;\nfinal g = {fin}\n"

def bulkSignalOnLeftoverMbar : String :=
  "name bulk signal on leftover mbar\nexpect bad\nblock 1\n" ++
    "decl .global .align 16 .u32 src[4];\nlocal .shared .align 16 .b8 dst[16];\nlocal .shared .align 8 .b64 bar;\n" ++
    "thread 0 0\n  cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [dst], [src], 16, [bar];\n"

theorem bulk_reduce_leftover_not_invalid :
    summary (bulkReduceAfterLeftoverCopy "add.u32" 99) = some ([], true) ∧
    summary (bulkReduceAfterLeftoverCopy "and.b32" 99) = some ([], false) ∧
    summary bulkSignalOnLeftoverMbar = some (["invalid"], true) := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

#print axioms mma_open_word
#print axioms tcld_open_pair
#print axioms tcld_dead_pair
#print axioms tcld_leftover_pair
#print axioms ld_leftover_pair
#print axioms stall_unrealized_read
#print axioms stall_unrealized_mov
#print axioms spec_qualifier
#print axioms meets_u8_out_of_width
#print axioms meets_u8_in_width
#print axioms exch_leftover_const
#print axioms and_zero_leftover
#print axioms or_ones_leftover
#print axioms min_zero_u32_leftover
#print axioms min_zero_s32_leftover
#print axioms cas_leftover
#print axioms bulk_reduce_leftover_not_invalid
#print axioms co_consistent

/-- A copy, its unit issued by `iss`, of the first half of its source, which holds 7, and of the second, which holds
leftover contents, to two locations: two bytes of global memory to two of shared memory, or, `tcm` true, eight bytes of
shared memory to two Tensor Memory cells (as the A review's `part1`). -/
def copyTorn (iss : AsyncOp) (tcm : Bool := false) : Check.Layout :=
  let w := if tcm then 4 else 1
  let dst := [2 * w, 2 * w + 1]
  { locs := 2 * w + 2, shared := if tcm then List.range (2 * w) else dst, tmem := if tcm then dst else [],
    answer := fun _ => none,
    evs := ((List.range (2 * w)).map fun l => .init l (if l == 0 then .num 7 else if l < w then .num 0 else .leftover)).toArray ++
      #[.init (2 * w) (.num 0), .init (2 * w + 1) (.num 0), .own 0 0 0 (.issue iss),
        .unit (2 * w + 2) ⟨List.range (2 * w), .read .weak (.feed .src) (.num 0)⟩,
        .unit (2 * w + 2) ⟨dst, .copy (2 * w + 3)⟩] }

def copyAdmits (D : Check.Layout) (v : Nat) : Bool :=
  let P := D.prog; P.admittedRuns.any fun (W, F) => P.holds W F (.fin [D.locs - 2] v)

def copyFaults (D : Check.Layout) : List String :=
  let P := D.prog; (P.admittedRuns.flatMap fun (W, F) => Check.Wit.faults P W F).eraseDups

/-- The checker keeps a copy's given slices (`Check.Wit.freeAt`, `Exec.Returns`): `cp.async`, a bulk copy and
`tcgen05.cp` reading one half known and one leftover do not fault, and the destination's first location holds 7 in every admitted run, never 99. Wrong reading separated: the whole copy free once its
read meets leftover contents (`Wit.freeW`, the check before, which admitted 99: the A review's item 1, `part1`). -/
theorem copy_keeps_given_slice :
    [AsyncOp.cpAsync, .bulkGroup].all (fun i => copyFaults (copyTorn i) == [] && copyAdmits (copyTorn i) 7 &&
      !copyAdmits (copyTorn i) 99) ∧
    copyFaults (copyTorn (.tcCp true) true) = [] ∧ copyAdmits (copyTorn (.tcCp true) true) 7 ∧
      !copyAdmits (copyTorn (.tcCp true) true) 99 := by native_decide

#print axioms copy_keeps_given_slice

/-- A leftover word `x`, changed by `via`, stored to `a`, which a poll that repeats while `again` holds then reads. -/
private def leftRelay (via again tail : String) : String :=
  "name A leftover word stored to another word, then polled there\nexpect allowed\n" ++
    "decl .global .u32 g;\ndecl .global .u32 h;\nlocal .shared .u32 x;\nlocal .shared .u32 a;\nthread 0 0\n" ++
    s!"  ld.shared.u32 %r0, [x];\n{via}  st.relaxed.cta.shared.u32 [a], %r0;\n" ++
    s!"  L:\n  ld.acquire.cta.shared.u32 %r1, [a];\n  setp.{again};\n  @%p0 bra L;\n{tail}"

private def leftRace : String :=
  "name A leftover word stored to a flag that another lane sets, and polled there\nexpect allowed\nblock 2\n" ++
    "decl .global .u32 g;\nlocal .shared .u32 x;\nlocal .shared .u32 a;\nthread 0 0\n  B:\n  mov.u32 %r7, %tid.x;\n" ++
    "  setp.eq.u32 %p7, %r7, 0;\n  @!%p7 bra M;\n  ld.shared.u32 %r0, [x];\n  add.u32 %r0, %r0, 3;\n" ++
    "  st.relaxed.cta.shared.u32 [a], %r0;\n  M:\n  bar.sync 0;\n  @!%p7 bra W;\n" ++
    "  L:\n  ld.acquire.cta.shared.u32 %r1, [a];\n  setp.ne.u32 %p0, %r1, 205;\n  @%p0 bra L;\n" ++
    "  ld.global.u32 %r2, [g];\n  ret;\n  W:\n  st.global.u32 [g], 1;\n  st.release.cta.shared.u32 [a], 205;\n" ++
    "  ret;\nthread 0 1\n  bra B;\n"

private def leftBody : String :=
  "name A poll that two instructions decide, over a leftover word\nexpect allowed\ndecl .global .u32 g;\n" ++
    "local .shared .u32 a;\nthread 0 0\n  L:\n  ld.relaxed.cta.shared.u32 %r1, [a];\n  mul.lo.u32 %r2, %r1, 7;\n" ++
    "  setp.ne.u32 %p0, %r2, 1435;\n  @%p0 bra L;\n  st.global.u32 [g], 1;\nfinal g = 1\n"

private def leftCopy : String :=
  "name A poll that two instructions decide, over a leftover word that the thread's own copy may not have written yet\n" ++
    "expect allowed\ndecl .global .u32 g[4];\ndecl .global .u32 h;\nlocal .shared .align 16 .u32 a;\nthread 0 0\n" ++
    "  cp.async.ca.shared.global [a], [g], 4;\n  L:\n  ld.relaxed.cta.shared.u32 %r1, [a];\n  mul.lo.u32 %r2, %r1, 7;\n" ++
    "  setp.ne.u32 %p0, %r2, 1435;\n  @%p0 bra L;\n  st.global.u32 [h], %r1;\nfinal h = 205\n"

private def leftFloat (loops : String) : String :=
  "name A poll that a float comparison decides, over a leftover word\nexpect bad [hang]\nlocal .shared .f32 a;\n" ++
    s!"thread 0 0\n  L:\n  ld.relaxed.cta.shared.f32 %f1, [a];\n  setp.{loops};\n  @%p0 bra L;\n"

/-- A poll of a leftover word hangs where some number keeps it going, above a float as above an integer. Wrong reading
separated: the ends of the integer orders tried alone, none of which is a float above 1 or below 0. -/
theorem leftover_float_hangs :
    [leftFloat "gt.f32 %p0, %f1, 1.0", leftFloat "lt.f32 %p0, %f1, 0.0"].all fun t =>
      (verdictOf t).toOption.any (·.1.faults.contains "hang") := by native_decide

private def rarePoll : String :=
  "name A poll that two instructions keep going on one number alone, which nothing here writes\nexpect bad\n" ++
    "local .shared .u32 a;\ndecl .global .u32 g;\ndecl .global .u32 h;\nblock 2\nthread 0 0\n" ++
    "  st.relaxed.cta.shared.u32 [a], 3;\n  ld.relaxed.cta.global.u32 %r5, [g];\n  setp.eq.u32 %p5, %r5, 1;\n" ++
    "  @%p5 bra R;\n  L:\n  ld.relaxed.cta.shared.u32 %r1, [a];\n" ++
    "  mul.lo.u32 %r2, %r1, 7;\n  setp.eq.u32 %p0, %r2, 1435;\n  @%p0 bra L;\n" ++
    "  exit;\n  R:\n  st.global.u32 [h], 1;\nthread 0 1\n  st.relaxed.cta.global.u32 [g], 1;\n"

/-- Where the search finds no number on which a poll repeats, it says that something is left open, names no fault, and goes
on: it admits what the branch that skips the poll stores. The program is clean, as its test says once `values` gives the
number. Wrong readings separated: no step found read as none existing (undefined); the search ending there. -/
theorem rare_poll_open :
    (verdictOf rarePoll).toOption.any (fun (v, why) => v.faults.isEmpty && why.isSome) = true ∧
    (verdictOf (rarePoll ++ "final h = 1\n")).toOption.any (·.1.admits) = true ∧
    summary (rarePoll.replace "local" "values 205\nlocal") = some ([], true) := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

private def leftBranch : String :=
  "name A leftover word that only a number written nowhere takes to the store, the other path hanging\n" ++
    "expect allowed\ndecl .global .u32 g;\ndecl .global .u32 f;\nlocal .shared .u32 s;\nblock 2\nthread 0 0\n" ++
    "  st.relaxed.cta.shared.u32 [s], 0;\n  st.relaxed.cta.shared.u32 [s], 2;\nthread 0 1\n" ++
    "  ld.relaxed.cta.shared.u32 %r0, [s];\n  setp.gt.u32 %p0, %r0, 2;\n  @%p0 bra G;\n" ++
    "  L:\n  ld.relaxed.gpu.global.u32 %r1, [f];\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra L;\n  bra E;\n" ++
    "  G:\n  st.global.u32 [g], 1;\n  E:\n  ret;\nfinal g = 1\n"

/-- A decision that rests on a leftover word's number is left open, as the search tries the written numbers only
(`GS.openMasks`): a poll of a word a store carried it to, which on some numbers hangs, or ends on another lane's store
only on the numbers tried (on 202 it ends on its own lane's, and the load after it races), or hangs on the numbers tried
(above 10 it ends); a poll over a leftover word whose exit two instructions decide (at 205), also where the thread's own copy to it is under way; and a branch in a run that hangs on the numbers tried. Each was decided, as `clean` or as an outcome
`forbidden`. -/
theorem relayed_leftover_open :
    [leftRelay "" "gt.u32 %p0, %r1, 7" "", leftRace,
      leftRelay "  max.u32 %r0, %r0, 10;\n" "le.u32 %p0, %r1, 10" "  st.global.u32 [h], 1;\nfinal h = 1\n",
      leftBody, leftCopy, leftBranch].map (fun t => (verdictOf t).toOption.map (·.2)) =
    List.replicate 6 (some (some "an open value tried over the written values only")) := by
  native_decide

private def clcHeader : String :=
  "name A failed try_cancel response (S:30373-30376)\n" ++
    "local .shared .align 16 .b8 resp[16];\nlocal .shared .align 8 .b64 mb;\n"

private def clcWait : String := "  mbarrier.init.shared::cta.b64 [mb], 1;\n" ++
  "  mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [mb], 16;\n" ++
  "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp], [mb];\n" ++
  "  WAIT:\n  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p0, [mb], 0;\n  @!%p0 bra WAIT;\n"

private def clcTrap : String := "  mul.lo.u32 %r2, %r1, %r1;\n  setp.eq.u32 %p1, %r2, 9;\n  @%p1 trap;\n"

private def clcRaw : String := clcHeader ++ "expect bad\nthread 0 0\n" ++ clcWait ++
  "  ld.shared.u32 %r1, [resp];\n" ++ clcTrap

private def clcLocal : String := clcHeader ++
  "expect bad\nlocal .local .align 4 .u32 spill;\nthread 0 0\n" ++ clcWait ++
  "  ld.shared.u32 %r1, [resp];\n  st.local.u32 [spill], %r1;\n  ld.local.u32 %r1, [spill];\n" ++ clcTrap

private def clcGlobal : String := clcHeader ++
  "expect bad\nblock 64\ndecl .global .u32 relay;\nthread 0 0\n" ++
  "  bar.sync 0;\n  ld.global.u32 %r1, [relay];\n" ++ clcTrap ++
  "thread 0 32\n" ++ clcWait ++ "  ld.shared.u32 %r1, [resp];\n  st.global.u32 [relay], %r1;\n  bar.sync 0;\n"

private def clcGlobalAlternate : String :=
  ((clcGlobal.replace "  bar.sync 0;\n" "").replace "ld.global" "ld.relaxed.cta.global").replace
    "st.global" "st.relaxed.cta.global"

private def clcAlternatePath : String :=
  ((clcLocal.replace "thread 0 0\n" "block 64\ndecl .global .u32 flag;\nthread 0 0\n").replace
    "  mul.lo.u32 %r2, %r1, %r1;\n"
    ("  ld.relaxed.cta.global.u32 %r4, [flag];\n  setp.ne.u32 %p3, %r4, 0;\n  @%p3 bra OPEN;\n" ++
      "  mov.u32 %r2, 0;\n  bra JOIN;\n  OPEN:\n  mul.lo.u32 %r2, %r1, %r1;\n  bra JOIN;\n  JOIN:\n")) ++
    "thread 0 32\n  st.relaxed.cta.global.u32 [flag], 1;\n"

private def clcQuery : String := clcHeader ++
  "expect allowed\nprogram clean\ndecl .global .u32 out;\nthread 0 0\n  .reg .b128 %rq;\n" ++ clcWait ++
  "  fence.proxy.async.shared::cta;\n  ld.shared.b128 %rq, [resp];\n" ++
  "  clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 %p1, %rq;\n  @!%p1 st.global.u32 [out], 1;\n" ++
  "final out = 1\n"

/-- The two admission witnesses use untried bits, directly and via a local spill. The global relay reads from a
thread scanned after its reader, either after a barrier or in a realization where the growth read the initial value.
The last program uses the spilled bits only on a replayed branch with the same event sequence. -/
theorem clc_open_bits :
    [clcRaw, clcLocal, clcGlobal, clcGlobalAlternate, clcAlternatePath].all (fun p => report false 400 64 p == some
      ("FAIL", "UNDECIDED no fault found, outcome admitted (an open value tried over the written values only)")) = true :=
  by native_decide

/-- The repaired twin queries the defined success bit of the same response. -/
theorem clc_query_clean : report false 400 64 clcQuery = some ("PASS", "clean, outcome admitted") := by native_decide

private def clcTrapChecked (text : String) : Option Bool := do
  let T ← (testOf text).toOption
  let r := Id.run (runOf false { T with values := [3] } 400 64)
  let (_, x) ← r.runs.find? fun (cs, _) => cs.any fun | .stuck 0 => true | _ => false
  pure (x.witness.failed (x.prog T.R.d))

/-- Supplying the untried value as a proposal gives a model-checked undefined run of each program. -/
theorem clc_open_bits_trap :
    [clcRaw, clcLocal, clcGlobal, clcGlobalAlternate, clcAlternatePath].all
      (fun p => clcTrapChecked p == some true) = true := by native_decide

#print axioms clc_open_bits
#print axioms clc_query_clean
#print axioms clc_open_bits_trap

/-- One thread's `try_cancel` in a grid of `grid` one-CTA clusters (in a grid of two, CTA 1 holds no thread, so a success
names it), its response's words read out: `x`, bits 0–31 (D75's `x` field), and `s`, bits 64–95 (the success bit its
lowest), with `values` added to the search's (`Runner.domOf`). -/
private def clcWords (grid : Nat) (fin : String) (values : String := "") : String :=
  s!"name A try_cancel response's words (S:30373-30376)\nexpect allowed\ngrid {grid}\n" ++
    "decl .global .u32 x;\ndecl .global .u32 s;\nlocal .shared .align 16 .b8 resp[16];\n" ++
    "local .shared .align 8 .b64 mb;\nthread 0 0\n" ++ clcWait ++
    "  ld.shared.u32 %r1, [resp];\n  st.global.u32 [x], %r1;\n  ld.shared.u32 %r2, [resp+8];\n  st.global.u32 [s], %r2;\n" ++
    fin ++ values

/-- The bits a response's answer fixes decide (`Check.Prog.untried`). What a response says (`Prog.answer`,
`Front.clcAnswer`, which `Prog.Scheduled` holds every response to) fixes a failure's success bit, bit 64, and a success's
bits 0–64 (the cancelled cluster's first CTA and the success bit), leaving the rest open (`Launch.openBits`). So
`x = 3, s = 1`, a success naming CTA 3, no cluster's first CTA in a grid of two, is forbidden, and in a grid of one,
where every response fails, so is `s = 1`; their twins are admitted. A reading that takes a word the open bits reach as
open (the scan before), or a success's cluster bits as open, leaves the forbidden two undecided. -/
theorem clc_fixed_bits :
    summary (clcWords 2 "final x = 3\nfinal s = 1\n") = some ([], false) ∧
    summary (clcWords 2 "final x = 1\nfinal s = 1\n") = some ([], true) ∧
    summary (clcWords 1 "final s = 1\n") = some ([], false) ∧
    summary (clcWords 1 "final s = 0\n") = some ([], true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-- The search's outcome witness on `text`, put to the model's definitions (`Cert.admits`, through
`Cert.Witness.outcome`). -/
private def clcOutcomeChecked (text : String) : Option Bool := do
  let T ← (testOf text).toOption
  let r := Id.run (runOf false T 400 64)
  let (_, x) ← r.runs.find? fun (cs, _) => cs.any fun | .outcome => true | _ => false
  pure (x.witness.outcome (x.prog T.R.d) [] (x.finals.map fun (ls, v) => (ls.map x.loc, v)))

/-- The bits a response leaves open stay open: bit 65 (`s = 2` on a failure in a grid of one, `s = 3` on a success in a
grid of two) is tried only at the written values, so the outcome is undecided; supplied (`values` 2^65, and 3·2^64 + 1,
the success naming CTA 1 with bit 65 set), it is admitted and the witness checked. A reading fixing the bits outside
D75's fields, as the search before a check did, would forbid both. -/
theorem clc_open_outcome :
    [clcWords 1 "final s = 2\n", clcWords 2 "final s = 3\n"].all (fun p => report false 400 64 p == some
      ("FAIL", "UNDECIDED no fault found, outcome not found (an open value tried over the written values only)")) ∧
    summary (clcWords 1 "final s = 2\n" "values 36893488147419103232\n") = some ([], true) ∧
    summary (clcWords 2 "final s = 3\n" "values 55340232221128654849\n") = some ([], true) ∧
    clcOutcomeChecked (clcWords 1 "final s = 2\n" "values 36893488147419103232\n") = some true ∧
    clcOutcomeChecked (clcWords 2 "final s = 3\n" "values 55340232221128654849\n") = some true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

#print axioms clc_fixed_bits
#print axioms clc_open_outcome

/-- A launch reading responses as a grid of 2×2×2 CTAs in clusters of two along `x` does (`Front.clcAnswer`: clusters
named 0, 2, 4 and 6 by their first CTAs, `x = 0`), every cluster one a success may cancel. -/
private def clcLaunch : Launch Front.Reg :=
  { envs := [], ctas := [], init := fun _ => .num 0, shared := [], clu := fun c => c - c % 2,
    answer := Front.clcAnswer ⟨(2, 2, 2), (2, 1, 1)⟩, free := [0, 2, 4, 6] }

/-- The bits the search treats as open are those the answer leaves open (`Launch.openBits`, `Prog.answer`): a failure's
all but the success bit 64, whatever its other bits (0, and 2^127 + 5); a success's bits 65–127, its bits 0–63 naming
the cancelled cluster's first CTA (the cluster of CTA 6: `y = z = 1`, `Runner.clcSuccess`). A value naming no cluster's first CTA
(`x = 1`) is no response the launch gives (`Launch.responds`, `Prog.Scheduled`), so none of its bits is tried. -/
theorem clc_open_bits_exact :
    clcLaunch.openBits 0 = 2 ^ 128 - 1 - 2 ^ 64 ∧ clcLaunch.openBits (2 ^ 127 + 5) = 2 ^ 128 - 1 - 2 ^ 64 ∧
    clcSuccess (2, 2, 2) 6 = 2 ^ 64 + 2 ^ 32 + 2 ^ 48 ∧
    clcLaunch.openBits (clcSuccess (2, 2, 2) 6) = 2 ^ 128 - 2 ^ 65 ∧
    clcLaunch.responds 0 (clcSuccess (2, 2, 2) 6) ∧ !clcLaunch.responds 0 (2 ^ 64 + 1) := by
  native_decide

#print axioms clc_open_bits_exact

end Lachesis.Defects
