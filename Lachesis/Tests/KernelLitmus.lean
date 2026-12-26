import Tests.Defects

/-!
# The toy kernels and their broken copies as litmus files, decided through the checker

A proof of a kernel says little if the model passes its broken copies too, and proving a copy bad by a hand-built
execution costs hundreds of lines (`Proofs/Small/K4/Neg.lean` of the first release: 569). Here each toy kernel (the ring and the copy
proved; of the counter, `ends` and `defined`, its `no_fault` and `output` open) is a litmus file in its own spelling,
at the smallest launch the checker judges, clean with its output's run found; and each broken copy is the same file
with one change a programmer makes, judged bad by the witness the checker finds (a bad program is decided by
exhibiting its bad run, `docs/instruction/model-changes.md`). Each theorem is the line `evtchk` prints for the
file at its defaults
(`Defects.report`: 400 steps a thread, 64 programs, the search stopping where the mark is decided): the file's mark
against its expectation, then its verdict. A right copy's `clean` is a full search's; a broken copy's fault is its
witness's, however the search ended (`Runner.programOpen`). Each file's notes give the kernel, its simplifications
against the kernel's text, the change and the PTX lines it breaks.

* **The ring**, one CTA of 2 threads, 2 rounds
  (`litmus/mbarrier/ring-kernel-two-rounds`): clean, the reader's sum 1 found (`ring_clean`); it tests the hand-off
  through `full`, its waits on `empty` passing a fresh mbarrier's parity 1. Broken: the reader's
  parity by `xor` (a race, reading the slot before the producer's store, `ring_reader_parity`), the producer's without
  the `not` (a hang, `ring_producer_phase`), no `bar.sync` after the `init`s (a race on the object,
  `ring_no_barrier`), a `.relaxed` arrive on `full` (a race, `ring_relaxed_arrive`), `full` counting 2 (a hang,
  `ring_full_count`). At 3 rounds, where slot 0 is used again (`litmus/mbarrier/ring-kernel-three-rounds`), the
  output's run is found (`ring3_run`), but no program is judged within 1,400 s, so that file has no `program` line;
  broken there: the reader arriving on `empty` before its load (`ring3_arrive_before_load`) and a `.relaxed` arrive on
  `empty` (`ring3_relaxed_empty`), each a race with the producer's refill; and the producer not waiting on `empty`
  (`ring-kernel-three-rounds-producer-skips-empty-wait`, `bad [race, window]` by `evtchk`), whose witness takes about
  50 s and so has no theorem here, keeping the module near a minute. At 2 rounds each of these changes leaves the
  program clean: no slot is filled twice.
* **The asynchronous copy**, one CTA of 2 threads, 16 bytes
  (`litmus/async/copy-kernel`): clean, `dst = {1, 2}` found (`copy_clean`). Broken: no wait (a race with the copy,
  `copy_no_wait`), `expect_tx` of 32 bytes for a 16-byte copy (a hang, `copy_expect_tx`), no `bar.sync` after the
  `init` (a race, `copy_no_barrier`), the wait at parity 1 (a race, `copy_parity`), a
  `.relaxed` wait (a race, `copy_relaxed_wait`), no `arrive.expect_tx` (a hang, `copy_no_arrive`).
* **The shared counter**, 2 CTAs of one thread
  (`litmus/memory/counter-kernel`): clean, `out = 3` found (`counter_clean`). Broken, five races: no
  `fence.acq_rel.gpu` before the atom (`counter_no_release`), no `fence.acquire.gpu` after it
  (`counter_no_acquire`), the last arriver tested against `%nctaid.x - 2` (`counter_minus_two`), the atom at `.cta`
  scope (`counter_atom_cta`), the release fence at `.cta` scope (`counter_fence_cta`); and an `nc` fault, the
  partial loaded by `ld.global.nc` (`counter_nc_load`). The kernel waits for nothing, so no one-line change makes it
  hang, waiting for good on another thread (deleting its sum loop's increment makes the loop spin, which the
  checker's step bound leaves undecided).
-/

namespace Lachesis.Tests.KernelLitmus

open Lachesis.Defects (report)

/-! ## The ring -/

def ring : String := include_str "../../litmus/mbarrier/ring-kernel-two-rounds.litmus"
def ringReaderParity : String := include_str "../../litmus/mbarrier/ring-kernel-reader-parity-flipped.litmus"
def ringProducerPhase : String := include_str "../../litmus/mbarrier/ring-kernel-producer-waits-current-phase.litmus"
def ringNoBarrier : String := include_str "../../litmus/mbarrier/ring-kernel-no-barrier-after-init.litmus"
def ringRelaxedArrive : String := include_str "../../litmus/mbarrier/ring-kernel-relaxed-full-arrive.litmus"
def ringFullCount : String := include_str "../../litmus/mbarrier/ring-kernel-full-count-two.litmus"
def ring3 : String := include_str "../../litmus/mbarrier/ring-kernel-three-rounds.litmus"
def ring3ArriveBeforeLoad : String :=
  include_str "../../litmus/mbarrier/ring-kernel-three-rounds-reader-arrives-before-load.litmus"
def ring3RelaxedEmpty : String := include_str "../../litmus/mbarrier/ring-kernel-three-rounds-relaxed-empty-arrive.litmus"

theorem ring_clean : report false 400 64 ring = some ("PASS", "clean, outcome admitted") := by native_decide

theorem ring_reader_parity : report false 400 64 ringReaderParity =
    some ("PASS", "bad [race], outcome admitted, search stopped at the witness") := by native_decide

theorem ring_producer_phase : report false 400 64 ringProducerPhase =
    some ("PASS", "bad [hang], outcome not found, search stopped at the witness") := by native_decide

theorem ring_no_barrier : report false 400 64 ringNoBarrier =
    some ("PASS", "bad [race, invalid], outcome admitted, search stopped at the witness " ++
      "(an open value tried over the written values only)") := by native_decide

theorem ring_relaxed_arrive : report false 400 64 ringRelaxedArrive =
    some ("PASS", "bad [race], outcome admitted, search stopped at the witness") := by native_decide

theorem ring_full_count : report false 400 64 ringFullCount =
    some ("PASS", "bad [hang], outcome not found, search stopped at the witness") := by native_decide

theorem ring3_run : report false 400 64 ring3 =
    some ("PASS", "no fault found, outcome admitted, search stopped at the witness") := by native_decide

theorem ring3_arrive_before_load : report false 400 64 ring3ArriveBeforeLoad =
    some ("PASS", "bad [race], outcome not found, search stopped at the witness (a racy read's bytes from two writes not tried)") := by
  native_decide

theorem ring3_relaxed_empty : report false 400 64 ring3RelaxedEmpty =
    some ("PASS", "bad [race], outcome admitted, search stopped at the witness") := by native_decide

/-! ## The asynchronous copy -/

def copy : String := include_str "../../litmus/async/copy-kernel.litmus"
def copyNoWait : String := include_str "../../litmus/async/copy-kernel-no-wait.litmus"
def copyExpectTx : String := include_str "../../litmus/async/copy-kernel-expect-tx-32.litmus"
def copyNoBarrier : String := include_str "../../litmus/async/copy-kernel-no-barrier-after-init.litmus"
def copyParity : String := include_str "../../litmus/async/copy-kernel-wait-parity-1.litmus"
def copyRelaxedWait : String := include_str "../../litmus/async/copy-kernel-relaxed-wait.litmus"
def copyNoArrive : String := include_str "../../litmus/async/copy-kernel-no-arrive.litmus"

theorem copy_clean : report false 400 64 copy = some ("PASS", "clean, outcome admitted") := by native_decide

theorem copy_no_wait : report false 400 64 copyNoWait =
    some ("PASS", "bad [race], outcome admitted, search stopped at the witness") := by native_decide

theorem copy_expect_tx : report false 400 64 copyExpectTx =
    some ("PASS", "bad [hang], outcome not found, search stopped at the witness") := by native_decide

theorem copy_no_barrier : report false 400 64 copyNoBarrier =
    some ("PASS", "bad [race, invalid], outcome admitted, search stopped at the witness " ++
      "(an open value tried over the written values only)") := by native_decide

theorem copy_parity : report false 400 64 copyParity =
    some ("PASS", "bad [race], outcome admitted, search stopped at the witness") := by native_decide

theorem copy_relaxed_wait : report false 400 64 copyRelaxedWait =
    some ("PASS", "bad [race], outcome admitted, search stopped at the witness") := by native_decide

theorem copy_no_arrive : report false 400 64 copyNoArrive =
    some ("PASS", "bad [hang], outcome not found, search stopped at the witness") := by native_decide

/-! ## The shared counter -/

def counter : String := include_str "../../litmus/memory/counter-kernel.litmus"
def counterNoRelease : String := include_str "../../litmus/memory/counter-kernel-no-release-fence.litmus"
def counterNoAcquire : String := include_str "../../litmus/memory/counter-kernel-no-acquire-fence.litmus"
def counterMinusTwo : String := include_str "../../litmus/memory/counter-kernel-last-test-minus-two.litmus"
def counterAtomCta : String := include_str "../../litmus/memory/counter-kernel-atom-cta-scope.litmus"
def counterFenceCta : String := include_str "../../litmus/memory/counter-kernel-release-fence-cta-scope.litmus"
def counterNcLoad : String := include_str "../../litmus/memory/counter-kernel-nc-partial-load.litmus"

theorem counter_clean : report false 400 64 counter = some ("PASS", "clean, outcome admitted") := by native_decide

theorem counter_no_release : report false 400 64 counterNoRelease =
    some ("PASS", "bad [race], outcome admitted, search stopped at the witness") := by native_decide

theorem counter_no_acquire : report false 400 64 counterNoAcquire =
    some ("PASS", "bad [race], outcome admitted, search stopped at the witness") := by native_decide

theorem counter_minus_two : report false 400 64 counterMinusTwo =
    some ("PASS", "bad [race], outcome not found, search stopped at the witness") := by native_decide

theorem counter_atom_cta : report false 400 64 counterAtomCta =
    some ("PASS", "bad [race], outcome admitted, search stopped at the witness") := by native_decide

theorem counter_fence_cta : report false 400 64 counterFenceCta =
    some ("PASS", "bad [race], outcome admitted, search stopped at the witness") := by native_decide

theorem counter_nc_load : report false 400 64 counterNcLoad =
    some ("PASS", "bad [race], outcome admitted, search stopped at the witness") := by native_decide

#print axioms ring_clean
#print axioms ring_reader_parity
#print axioms ring_producer_phase
#print axioms ring_no_barrier
#print axioms ring_relaxed_arrive
#print axioms ring_full_count
#print axioms ring3_run
#print axioms ring3_arrive_before_load
#print axioms ring3_relaxed_empty
#print axioms copy_clean
#print axioms copy_no_wait
#print axioms copy_expect_tx
#print axioms copy_no_barrier
#print axioms copy_parity
#print axioms copy_relaxed_wait
#print axioms copy_no_arrive
#print axioms counter_clean
#print axioms counter_no_release
#print axioms counter_no_acquire
#print axioms counter_minus_two
#print axioms counter_atom_cta
#print axioms counter_fence_cta
#print axioms counter_nc_load

end Lachesis.Tests.KernelLitmus
