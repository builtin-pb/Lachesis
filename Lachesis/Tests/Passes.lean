import Tests.Rows

/-! # What program order passes on (`CausalPo`), decided on hand-built programs

Each row is a numbered program of the one event type (`Rows.lean`'s vocabulary), its outcome and what the checker must
decide of it (`Rows.Row.ok`), its program within the checker's premises. The programs are built by hand, each event
the one the thread step would emit (they predate the decode of `tcgen05.ld`, `tcgen05.st` and `tcgen05.wait::*`).
Two threads of one CTA; locations: a Tensor Memory cell 0 (holding 0), a global flag 1, an mbarrier 2 in the CTA's
shared memory, initialized with count 1 before the program (`Rows.imb`). One thread releases the flag
(`st.release.gpu`) and the other polls it with `.acquire` (`Rows.poll`), so they synchronize (S:7278–7280); what
crosses depends on what program order passes on at each end.

* **A synchronous `tcgen05` instruction passes on to an ordinary one only through the before-fence** (S:41261–41262,
  D-ORD): `tcgen05.ld` of the cell, then `tcgen05.wait::ld`, then `mid`, then the release; the reader's after-fence and
  `tcgen05.st` of 5 to the cell. The wait reports the load's read (S:42137–42141); with the before-fence as `mid` it
  reaches the release, so the read precedes the write in causality: clean, the read returning 5 forbidden (`ldRows`,
  first row). With nothing, the after-fence or a `tcgen05.commit` in its place, the wait passes nothing on to the
  release: the two race (second to fourth rows, `litmus/tcgen05/fence-wrong-direction-producer-after-sync-2lane-bad`),
  the 5 still forbidden by time, the release executing after the wait and the wait after the read (`Enables`). Without
  the wait nothing carries the read: an asynchronous operation leaves only by its completion (S:41115–41116), so the two
  race (fifth row). An MMA reading the cell, then `tcgen05.commit`, then the before-fence: the commit's signal reports
  the MMA (S:45111–45112), but its issue passes on only what reached it, so the two race (sixth row). Wrong readings each
  fail a row: nothing passing on (the first turns racy); every synchronous instruction passing on (the second turns
  clean); either fence passing on (the third turns clean); the commit passing on as the before-fence does (the fourth
  turns clean); an asynchronous issue passing its operations on to later instructions (the fifth turns clean); a
  synchronous instruction carrying on the operations it tracks (the sixth turns clean).
* **An ordinary instruction passes nothing on to a synchronous one** (D-ORD, ruled): `tcgen05.st` of 5,
  `tcgen05.wait::st`, the before-fence, then the release; the reader's `mid`, then `tcgen05.ld` of the cell. With the
  after-fence: clean, the stale 0 forbidden (`stRows`, first row). With a `tcgen05.commit` in its place, or nothing,
  or the before-fence, which orders only what reaches it from the thread's `tcgen05` instructions (S:41261–41262,
  D-ORD): racy, the stale 0 admitted (the last's counterpart through `bar.sync`:
  `litmus/tcgen05/fence-wrong-direction-consumer-before-sync-2lane-bad`). Wrong readings each fail a row: program order
  passing everything on (the second to fourth turn clean); an ordinary instruction passing on to a synchronous one (the
  second and fourth turn clean, the commit or the before-fence passing it on to the load); the before-fence taking order
  from the ordinary instructions before it, as the after-fence does (the fourth turns clean). -/

namespace Lachesis.Passes

open Lachesis Check Rows

/-- The initial values: the cell, the flag, the mbarrier. -/
def initVals : List E := inits [.num 0, .num 0, imb 1]

/-- Thread 0 issues the asynchronous `tcgen05` operation `c` (event 3) whose unit reads the cell (4), runs `mid`
(records 1 to `r - 1`, from event 5), then releases the flag (record `r`); thread 1 polls the flag (event `n`), runs
`tcgen05.fence::after_thread_sync` and issues `tcgen05.st` (event `n + 2`) whose unit writes 5 to the cell. -/
def ldThenSt (c : AsyncOp) (mid : List E) (r : Nat) : Layout :=
  let n := 6 + mid.length
  { locs := 3, shared := [2], tmem := [0], answer := fun _ => none,
    evs := (initVals ++ issue 0 0 c ++ [uR 3 0] ++ mid ++ stRel 0 r 1 1 ++
      poll 1 0 1 ++ one 1 1 (.fence .tcAfter) ++ issue 1 2 .tcSt ++ [uW (n + 2) 0 5]).toArray }

/-- `tcgen05.commit` by thread 0 at record 1 (event 5), its arrive-on the mbarrier (6). -/
def commit0 : List E := issue 0 1 .commit ++ [.unit 5 (.signal [2] (.mb 1 0) (.num 0))]

/-- The wait passes the load's read on to the release through the before-fence: the outcome is the load's read (event 4)
returning the store's 5. -/
def ldRows : List Row := [
  -- tcgen05.wait::ld reports the read, the before-fence passes it on to the release: clean, the 5 forbidden
  ⟨ldThenSt .tcLd (one 0 1 (.asyncWait (.tc false)) ++ one 0 2 (.fence .tcBefore)) 3, [.rd 4 5], .clean false⟩,
  -- near miss: the wait alone passes nothing on to the release: the read races the write; the 5 still forbidden, the
  -- wait returning after the read and the release after the wait (`Enables`)
  ⟨ldThenSt .tcLd (one 0 1 (.asyncWait (.tc false))) 2, [.rd 4 5], .bad "race" false⟩,
  -- near miss: the after-fence in the before-fence's place passes nothing on: racy, the 5 forbidden
  ⟨ldThenSt .tcLd (one 0 1 (.asyncWait (.tc false)) ++ one 0 2 (.fence .tcAfter)) 3, [.rd 4 5], .bad "race" false⟩,
  -- near miss: a `tcgen05.commit` in its place, its implicit before-fence its arrive-on's (S:41314–41320), passes
  -- nothing on: racy, the 5 forbidden
  ⟨ldThenSt .tcLd (one 0 1 (.asyncWait (.tc false)) ++ issue 0 2 .commit ++ [.unit 6 (.signal [2] (.mb 1 0) (.num 0))]) 3,
    [.rd 4 5], .bad "race" false⟩,
  -- near miss: no wait, the issue carries nothing on: the read races the write, the 5 admitted
  ⟨ldThenSt .tcLd (one 0 1 (.fence .tcBefore)) 2, [.rd 4 5], .bad "race" true⟩,
  -- an MMA reading the cell, then `tcgen05.commit` and the before-fence: the commit's signal reports the MMA, its issue
  -- passes on only what reached it, so the read races the write, the 5 admitted
  ⟨ldThenSt (.mma 0 (128, 16)) (commit0 ++ one 0 2 (.fence .tcBefore)) 3, [.rd 4 5], .bad "race" true⟩]

/-- Thread 0 issues `tcgen05.st` (event 3) whose unit writes 5 to the cell (4), runs `tcgen05.wait::st` (5) and
`tcgen05.fence::before_thread_sync` (6), then releases the flag (7); thread 1 polls the flag (8), runs `mid` (record 1,
from event 9), then issues `tcgen05.ld` of the cell (event `n`; its unit's read, `n + 1`). -/
def stThenLd (mid : List E) : Layout :=
  let n := 9 + mid.length
  { locs := 3, shared := [2], tmem := [0], answer := fun _ => none,
    evs := (initVals ++ issue 0 0 .tcSt ++ [uW 3 0 5] ++ one 0 1 (.asyncWait (.tc true)) ++ one 0 2 (.fence .tcBefore) ++
      stRel 0 3 1 1 ++
      poll 1 0 1 ++ mid ++ issue 1 2 .tcLd ++ [uR n 0]).toArray }

/-- `tcgen05.commit` by thread 1 at record 1 (event 9), its arrive-on the mbarrier (10). -/
def commit1 : List E := issue 1 1 .commit ++ [.unit 9 (.signal [2] (.mb 1 0) (.num 0))]

/-- The poll passes nothing on to the commit: the outcome is the load's read returning the cell's initial 0. -/
def stRows : List Row := [
  -- the after-fence carries the acquire on to the load: clean, the stale 0 forbidden
  ⟨stThenLd (one 1 1 (.fence .tcAfter)), [.rd 11 0], .clean false⟩,
  -- a commit in its place: an ordinary instruction passes nothing to it, so nothing reaches the load: racy
  ⟨stThenLd commit1, [.rd 12 0], .bad "race" true⟩,
  -- nothing in its place (D-ORD): racy
  ⟨stThenLd [], [.rd 10 0], .bad "race" true⟩,
  -- the before-fence in its place: the acquire reaches neither it nor the load, so racy
  ⟨stThenLd (one 1 1 (.fence .tcBefore)), [.rd 11 0], .bad "race" true⟩]

/-- Every row meets its expectation, its program within the checker's premises (`verdictOf`'s) and not refused. -/
theorem passes_decided : (ldRows ++ stRows).all (fun r => let P := r.P.prog
    P.wf && P.srcOk && P.unitOk && P.blkOk && r.ok) = true := by native_decide

#print axioms passes_decided

end Lachesis.Passes
