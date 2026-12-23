import Tests.Defects

/-!
# `tcgen05`'s own synchronization decided on programs

PTX's `tcgen05` fences "compose with execution ordering instructions, like morally strong ld/st/atom instructions,
mbarrier instruction, barrier instructions" (S:41254–41257), and its canonical patterns hand Tensor Memory between
threads with relaxed arrives and waits (S:41343–41395). The model reads this as `Exec.TcSync`, a step of
causality for a Tensor Memory access (`Exec.Carries`): from a before-fence it reaches, through a write a blocking read
observes, to the after-fence after that read.

Each theorem is the line `evtchk` prints for the file at its defaults (`Defects.report`: 400 steps a thread, 64
programs, the search stopping where the mark is decided), as `KernelLitmus.lean`'s are. The files share one program:
warp 0's `tcgen05.st`, `wait::st`, before-fence and relaxed write; warp 4's blocking read, after-fence and
`tcgen05.ld` of the same cell.

* **Clean**: through an `mbarrier.arrive.relaxed.cluster` and a `try_wait.relaxed.cluster` retry loop (`handoff_clean`),
  and through a relaxed shared flag and a relaxed spin (`flag_clean`), the load reading the store.
* **Bad**, each one change, each a wrong reading it separates: no before-fence (`no_before_races`: the arrive itself
  carrying the store), no after-fence (`no_after_races`: the wait itself holding the load), a one-shot query
  (`one_shot_races`: any observing read, not only a blocking one, D-Q1), and an ordinary store beside the
  `tcgen05` pair (`ordinary_races`: the fences read as release and acquire fences, which would carry it).
* **A grant** (`grant_clean`, `grant_no_before_races`), a `tcgen05` operation too (S:41118–41146).
-/

namespace Lachesis.Tests.TcSync

open Lachesis.Defects (report)

def handoff : String := include_str "../../litmus/tcgen05/relaxed-handoff-st-fences-other-warp-ld-reads-store.litmus"
def flag : String := include_str "../../litmus/tcgen05/relaxed-flag-handoff-st-fences-other-warp-ld-reads-store.litmus"
def noBefore : String := include_str "../../litmus/tcgen05/relaxed-handoff-st-no-before-fence-races.litmus"
def noAfter : String := include_str "../../litmus/tcgen05/relaxed-handoff-st-no-after-fence-races.litmus"
def oneShot : String := include_str "../../litmus/tcgen05/relaxed-handoff-st-one-shot-query-races.litmus"
def ordinary : String := include_str "../../litmus/tcgen05/relaxed-handoff-ordinary-store-not-carried-races.litmus"

theorem handoff_clean : report false 400 64 handoff = some ("PASS", "clean, outcome admitted") := by native_decide

theorem flag_clean : report false 400 64 flag = some ("PASS", "clean, outcome admitted") := by native_decide

theorem no_before_races : report false 400 64 noBefore =
    some ("PASS", "bad [race], outcome admitted, search stopped at the witness") := by native_decide

theorem no_after_races : report false 400 64 noAfter =
    some ("PASS", "bad [race], outcome admitted, search stopped at the witness") := by native_decide

theorem one_shot_races : report false 400 64 oneShot =
    some ("PASS", "bad [race], outcome admitted, search stopped at the witness") := by native_decide

theorem ordinary_races : report false 400 64 ordinary =
    some ("PASS", "bad [race], outcome admitted, search stopped at the witness") := by native_decide

/-- A grant rides the fences as an asynchronous access does, and not without the before-fence. -/
theorem grant_clean : report false 400 64
    (include_str "../../litmus/tcgen05/relaxed-flag-handoff-grant-fences-other-warp-st-clean.litmus") =
    some ("PASS", "clean, outcome admitted") := by native_decide

theorem grant_no_before_races : report false 400 64
    (include_str "../../litmus/tcgen05/relaxed-flag-handoff-grant-no-before-fence-races.litmus") =
    some ("PASS", "bad [race], outcome admitted, search stopped at the witness") := by native_decide

end Lachesis.Tests.TcSync
