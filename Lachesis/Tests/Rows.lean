import Tools.Check
import Model.Step

/-!
# hand-built rows on the checker on events

rows of `RelPat.lean` (`obsRows`, `groupRows`: S:7188, a strong read an asynchronous operation performs, whose
completion the thread observes, then an acquire fence) and of `RelWarp.lean` (`triwarp1Rows`: the window a proxy fence
names, S:27100–27102, S:3283–3288), each a numbered program of the one event type (`Check.Layout`), its outcome and
what the checker must decide of it, with expectation. `Pat.lean` decides them, but for one part below.

Each of parts is the event the thread step emits for its instruction (`Step.lean`): a `try_wait` loop is its
first attempt, a relaxed query at stage 0, and the wait at stage 1 of one record (what `expand` added); a bulk
copy is its issue and its unit's read, copy of that read and `complete_tx` signal (S:21326–21328); a strength is the
step's reading of `.sem` (`Strength`). A thread's records are numbered in its program order, its
events by their place in the listing, which the unit events (their issue, a copy's source) and the outcomes name. A
read carries a placeholder value, `num 0`: the checker fills in each witness's (`Real.vals`). The initial values are
a check's: a number, an mbarrier `init`ed before the program (`imb`), and a barrier round with no arrivals, the object
state its arrivals update (`Val.arrived`, as the litmus launch gives it, `Runner.launch`). An event's CTA is its
thread's (`Layout.ctas`), a location's home CTA its initial write's (`Layout.home`); every CTA here is in
cluster 0 (`Layout.clu`: clusters of two CTAs, each named by its first, `Front.Clusters`). A program with an access into another CTA's shared memory ends each thread with its exit,
listed last: the access must come before an exit of the CTA that owns the memory (`Exec.InLifetime`, S:1666–1669), which
a program without exits never meets.

bulk store writes `m` and its bulk copy reads `m` at `.relaxed.gpu` or `.relaxed.cta`. Here both accesses
are weak (`uW`, `uR`, as in `Instr.step`). The completion signal (`uCtx`) is strong on the barrier. On the rows
that seek ordering through S:7188 (the first and fourth of `obsRows`, the first of `groupRows`), the checker
finds a race and admits the outcome that `.bad "race" false` asks it to forbid. `Pat.lean` decides only the
premises of these rows.

A row is a program, its outcome and what the checker must decide (`Want`): `clean a`, no fault found and the outcome
admitted iff `a`; `bad f a`, fault `f` found and the outcome admitted iff `a`. The judge (`Row.ok`) is (`Row.check`) on the checker on events, as `Search.lean`'s `grow` judges one program: the
admitted realizations (`Prog.admittedRuns`), their faults (`Wit.faults`) and a hang (`Prog.hangs`), the outcome met by
an admitted one (`Prog.holds`), each search exhaustive within its bounds and the program not refused.
-/

namespace Lachesis.Rows

open Check

/-- An event of a numbered program. -/
abbrev E := Event NatIds Nat

/-! ## The vocabulary -/

/-- The locations' initial values, location `l`'s as event `l`. -/
def inits (vs : List Val) : List E := vs.mapIdx fun l v => .init l v

/-- An mbarrier `init`ed with count `n` before the program (`imb`; S:28987–29027). -/
def imb (n : Nat) : Val := .mbar (MbState.fresh n)

/-- Record `r` of thread `t`, one event. -/
def one (t r : Nat) (e : Ev Nat) : List E := [.own t r 0 e]

/-- A weak store of `v` to `l`, a weak load of `l`. -/
def st (t r l v : Nat) : List E := one t r (.acc ⟨[l], .write .weak v⟩)
def ld (t r l : Nat) : List E := one t r (.acc ⟨[l], .read .weak .ret (.num 0)⟩)
def fence (t r : Nat) (o : FOrd) (sc : Scope) : List E := one t r (.fence (.thread o sc))
/-- `fence.proxy.async` naming window `w` (S:27085–27102). -/
def pfence (t r : Nat) (w : Win) : List E := one t r (.fence (.proxy w))
def issue (t r : Nat) (c : AsyncOp) : List E := one t r (.issue c)
/-- `cp.async.bulk.commit_group`, `cp.async.bulk.wait_group 0` (S:23070–23099). -/
def commitG (t r : Nat) : List E := one t r (.commitGroup true)
def waitG (t r : Nat) : List E := one t r (.asyncWait (.group true 0))

/-- `mbarrier.arrive[.expect_tx]` of `tx` on `l`: default `.release.cta` (S:29485–29497). -/
def mbArr (t r l : Nat) (o : Wr := .release) (tx : Nat := 0) (sc : Scope := .cta) : List E :=
  one t r (.acc ⟨[l], .rmw (.strong (.relaxed, o) sc) (.mb 1 tx) (some .ret) (.num 0)⟩)

/-- A `try_wait.parity` loop on `l` for parity 0: default `.acquire.cta` (S:29935–29946); its first attempt, a relaxed
query, at stage 0, the wait at stage 1. -/
def mbWait (t r l : Nat) (o : Rd := .acquire) (sc : Scope := .cta) : List E :=
  [.own t r 0 (.acc ⟨[l], .read (.strong .relaxed sc) (.test (.parity false)) (.num 0)⟩),
   .own t r 1 (.acc ⟨[l], .read (.strong o sc) (.wait (.parity false)) (.num 0)⟩)]

/-- `barrier.cluster.arrive` at round `l`, `.release`; `barrier.cluster.wait` for its round, `.acquire` (S:26933–26937),
reading after the round counts the cluster's `n` threads (`Cond.reached`, `Step`'s `cluWait`). -/
def barArr (t r l : Nat) : List E := one t r (.acc ⟨[l], .rmw (.strong (.relaxed, .release) .cluster) .rendezvousArrive none (.num 0)⟩)
def barWait (t r l n : Nat) : List E :=
  one t r (.acc ⟨[l], .read (.strong .acquire .cluster) (.wait (.reached n)) (.num 0)⟩)

/-- The work of the unit the issue event `i` started: a read of `l` feeding its source operand; a write of `v` to `l`;
a copy to `l` of what its read event `s` read; `complete_tx` of `tx` on the mbarrier `l` (S:21326–21328). -/
def uR (i l : Nat) : E := .unit i ⟨[l], .read .weak (.feed .src) (.num 0)⟩
def uW (i l v : Nat) : E := .unit i ⟨[l], .write .weak v⟩
def uCopy (i l s : Nat) : E := .unit i ⟨[l], .copy s⟩
def uCtx (i l tx : Nat) : E := .unit i (.signal [l] (.mb 0 (-tx)) (.num 0))
/-- Thread `t`'s exit, its record `r` (`Step.step`'s `.exit`: it performs no access). -/
def exit (t r : Nat) : List E := one t r .exit

/-! ## Rows and the judge -/

/-- What the checker must decide of a row. -/
inductive Want
  | clean (admits : Bool)
  | bad (fault : String) (admits : Bool)

structure Row where
  P : Layout
  out : List Out
  want : Want

/-- The row holds: the program is not refused, the searches are exhaustive, the faults found (a hang among them) and
whether an admitted realization meets the outcome are what the row wants. -/
def Row.ok (r : Row) : Bool :=
  let P := r.P.prog
  let rs := P.admittedRuns
  let (_, h) := P.hangs
  let fs := (rs.flatMap fun (W, F) => Wit.faults P W F) ++ (if h.join.isSome then ["hang"] else [])
  let admits := rs.any fun (W, F) => r.out.all (P.holds W F)
  !P.refused && h.isSome && match r.want with
    | .clean a => fs.isEmpty && admits == a
    | .bad f a => fs.contains f && admits == a

/-! ## S:7188 through a completion signal (`RelPat.lean`'s `obsRows`)

Locations: `data` 0 (global), `m` 1 (global, the 16 bytes both copies access, one location), the reader's barrier 2
(shared, initialized with count 1 by its prologue: `imb`), the reader's tile 3 (shared); both of CTA 1 but `data` and
`m`. Thread 0 (CTA 0) stores the data, then `fence.release.gpu`, then a bulk store whose unit writes `m` (a check's:
`.relaxed.gpu`, S:7162; simplification: the copied value is a constant, so its shared source and proxy fence are
omitted, and no wait closes its bulk group). Thread 1 (CTA 1) arrives with `expect_tx` 16, issues the bulk copy of `m`
into its tile completing on its barrier (a check's: `.relaxed.gpu`), waits (a `try_wait` loop, `.acquire.cta` unless
named), then `fence.acquire.gpu`, then loads the data. Simplification: both CTAs in cluster 0 (every order here is at
`.gpu`). The outcome: the copy read 1 from `m`, the data load 0. -/

/-- The writer, its events from 4 when `locs` is 4: the data store (4), the release fence (5), the bulk store's issue
(`i`) and its unit's write of `m`. -/
def writer (i : Nat) (sc : Scope) : List E := st 0 0 0 1 ++ fence 0 1 .release sc ++ issue 0 2 .bulkGroup ++ [uW i 1 1]

/-- The reader, its events from 8: the arrive (8), the copy's issue (9), its unit's read of `m` (10), its copy into
the tile (11) and its `complete_tx` (12); then `tail`, from event 13 and record 2. -/
def obsProg (tail : List E) : Layout :=
  { locs := 4, ctas := #[0, 1], clu := fun c => c - c % 2, home := #[0, 0, 1, 1], shared := [2, 3], answer := fun _ => none,
    evs := (inits [.num 0, .num 0, imb 1, .num 0] ++ writer 6 .gpu ++
      mbArr 1 0 2 (tx := 16) ++ issue 1 1 .bulkMb ++ [uR 9 1, uCopy 9 3 10, uCtx 9 2 16] ++ tail).toArray }

/-- The outcome: the copy's read (10) reads 1, the data load (event `d`) 0. -/
def obsOut (d : Nat) : List Out := [.rd 10 1, .rd d 0]

def obsRows : List Row := [
  -- S:7188: observed by an acquiring wait, then fence.acquire: the writer's release synchronizes with the fence
  ⟨obsProg (mbWait 1 2 2 ++ fence 1 3 .acquire .gpu ++ ld 1 4 0), obsOut 16, .bad "race" false⟩,
  -- near miss: no fence.acquire (the wait's own pattern is on the barrier, its complete_tx orders the copy only)
  ⟨obsProg (mbWait 1 2 2 ++ ld 1 3 0), obsOut 15, .bad "race" true⟩,
  -- near miss: fence.acquire before the observation
  ⟨obsProg (fence 1 2 .acquire .gpu ++ mbWait 1 3 2 ++ ld 1 4 0), obsOut 16, .bad "race" true⟩,
  -- The first row with a relaxed retry loop observing completion before fence.acquire (S:7188–7194).
  ⟨obsProg (mbWait 1 2 2 .relaxed ++ fence 1 3 .acquire .gpu ++ ld 1 4 0), obsOut 16, .bad "race" false⟩,
  -- near miss: an arrive reading the completion signal observes no completion (S:20702-20708)
  ⟨obsProg (mbWait 1 2 2 .relaxed ++ mbArr 1 3 2 .relaxed ++ fence 1 4 .acquire .gpu ++ ld 1 5 0), obsOut 17,
    .bad "race" true⟩]

/-! ## S:7188 through a `wait_group` that reports the read (`RelPat.lean`'s `groupRows`)

Thread 1 (CTA 0, its own warp) issues a bulk-group copy whose unit reads `m` (here in CTA 0's shared memory, as
`cp.async.bulk.global.shared::cta.bulk_group.relaxed.cta` reads its source; a check's: `.relaxed.cta`) and writes global
`g`, commits the group, waits for it, then `fence.acquire.cta` (or no fence) and loads the data. Thread 0 (CTA 0)
writes `m` with an asynchronous store (a check's: `.relaxed.cta`) after `fence.release.cta` (a constant value; its
completion omitted). Locations: `data` 0, `m` 1 (shared), `g` 2. Events: the writer 3–6, the copy's issue (7), its
unit's read of `m` (8) and copy into `g` (9), the commit (10), the wait (11), then `tail`, from event 12 and
record 3. -/
def groupProg (tail : List E) : Layout :=
  { locs := 3, ctas := #[0, 0], shared := [1], answer := fun _ => none,
    evs := (inits [.num 0, .num 0, .num 0] ++ writer 5 .cta ++ issue 1 0 .bulkGroup ++ [uR 7 1, uCopy 7 2 8] ++
      commitG 1 1 ++ waitG 1 2 ++ tail).toArray }

def groupRows : List Row := [
  -- S:7188: reported by wait_group, then fence.acquire
  ⟨groupProg (fence 1 3 .acquire .cta ++ ld 1 4 0), [.rd 8 1, .rd 13 0], .bad "race" false⟩,
  -- near miss: no fence.acquire after the wait_group
  ⟨groupProg (ld 1 3 0), [.rd 8 1, .rd 12 0], .bad "race" true⟩]

/-! ## The window a proxy fence names (`Rows.lean`'s `triwarp1Rows`) -/

/-- After a first cluster round (so rank 1 has started, S:1666–1669), rank 0 stores 1 into rank 1's tile (through
`mapa`, `.shared::cluster`), runs `fence.proxy.async` naming window `w`, then writes 3 there by its own bulk copy (the
asynchronous proxy; simplification: a constant, waited for by `wait_group 0`) and arrives at a second round (release);
rank 1 arrives and waits (acquire), then loads its tile. Locations: tile 0 (rank 1's, holding 2), the rounds 1 and 2.
Events: thread 0's 3–6, the copy's issue (7) and write (8), the commit (9), the wait (10), the arrival (11), thread 1's
rounds 12–15, its load (16), then the exits. -/
def pfencePeer (w : Win) : Layout :=
  { locs := 3, ctas := #[0, 1], clu := fun c => c - c % 2, home := #[1, 0, 0], shared := [0], answer := fun _ => none,
    evs := (inits [.num 2, .arrived 0, .arrived 0] ++
      barArr 0 0 1 ++ barWait 0 1 1 2 ++ st 0 2 0 1 ++ pfence 0 3 w ++ issue 0 4 .bulkGroup ++ [uW 7 0 3] ++
      commitG 0 5 ++ waitG 0 6 ++ barArr 0 7 2 ++
      barArr 1 0 1 ++ barWait 1 1 1 2 ++ barArr 1 2 2 ++ barWait 1 3 2 2 ++ ld 1 4 0 ++ exit 0 8 ++ exit 1 5).toArray }

/-- A thread's own store into its CTA's tile, `fence.proxy.async` naming window `w`, then its own bulk copy of the
tile into `slot`. Locations: tile 0 (holding 0), `slot` 1. Events: the store (2), the fence (3), the copy's issue (4),
its unit's read of the tile (5) and copy into `slot` (6), the commit (7), the wait (8). -/
def pfenceOwn (w : Win) : Layout :=
  { locs := 2, shared := [0], answer := fun _ => none,
    evs := (inits [.num 0, .num 0] ++ st 0 0 0 2 ++ pfence 0 1 w ++ issue 0 2 .bulkGroup ++ [uR 4 0, uCopy 4 1 5] ++
      commitG 0 3 ++ waitG 0 4).toArray }

/-- A proxy fence orders the accesses of the locations in the window it names (`Exec.ProxyFence`, S:27100–27102):
`.shared::cta` its own CTA's shared memory only (S:3283–3288), `.shared::cluster` its cluster's shared memory, none all
of memory its thread reaches, `.global` global memory. Each wrong reading fails a row: `::cta` as all shared memory (the peer row turns
clean), `::cta` as nothing (the own row turns racy), `.global` covering shared memory. -/
def triwarp1Rows : List Row := [
  -- rank 0's fence.proxy.async.shared::cta does not cover rank 1's tile: its copy's write races its own store, the
  -- overwritten 1 admitted
  ⟨pfencePeer (.sp .shared), [.rd 16 1], .bad "race" true⟩,
  -- the same with .shared::cluster: ordered, clean, the overwritten 1 forbidden
  ⟨pfencePeer .cluster, [.rd 16 1], .clean false⟩,
  -- the same with no state space: ordered, clean, the overwritten 1 forbidden
  ⟨pfencePeer .generic, [.rd 16 1], .clean false⟩,
  -- the same with .global: racy, the overwritten 1 admitted
  ⟨pfencePeer (.sp .global), [.rd 16 1], .bad "race" true⟩,
  -- a thread's own store, fence.proxy.async.shared::cta, its own bulk copy: covered, clean, the stale 0 forbidden
  ⟨pfenceOwn (.sp .shared), [.rd 5 0], .clean false⟩]

/-- A polling loop's wait at `.gpu` for a nonzero value of `l`, `.acquire` (S:6929–6958; `setp.eq.u32 p, r, 0; @p bra`:
out on a nonzero read); a `.release.gpu` store of `v` to `l`. -/
def poll (t r l : Nat) : List E :=
  one t r (.acc ⟨[l], .read (.strong .acquire .gpu) (.wait (.cmp .eq 32 false 0 true)) (.num 0)⟩)
def stRel (t r l v : Nat) : List E := one t r (.acc ⟨[l], .write (.strong .release .gpu) v⟩)

/-- `litmus/proxies/cluster-proxy-fence-in-other-cluster-generic-store-then-bulk-store-races` and its twin
`proxy-fence-all-spaces-in-other-cluster-…` (`c4`, built by hand; the files are decoded and judged too): thread 0 (CTA 0,
cluster 0) stores 1 into its stage and releases `f1`; thread 1, of CTA `c` (cluster `c / 2`), acquires `f1`, runs
`fence.proxy.async` naming window `w` and releases `f2`; thread 0 acquires `f2` and bulk-stores the stage to `out`
(its unit reads the stage, the asynchronous proxy). Simplification: the stage holds 0 initially (the litmus file
initializes it with its own store and fence). Locations: stage 0 (CTA 0's), `out` 1, `f1` 2, `f2` 3. Events: thread
0's store (4), release (5), poll (6), the copy's issue (7), its unit's read of the stage (8) and copy into `out` (9),
the commit (10), the wait (11); thread 1's poll (12), fence (13), release (14). -/
def pfenceRelay (c : Nat) (w : Win) : Layout :=
  { locs := 4, ctas := #[0, c], clu := fun c => c - c % 2, home := #[0, 0, 0, 0], shared := [0], answer := fun _ => none,
    evs := (inits [.num 0, .num 0, .num 0, .num 0] ++
      st 0 0 0 1 ++ stRel 0 1 2 1 ++ poll 0 2 3 ++ issue 0 3 .bulkGroup ++ [uR 7 0, uCopy 7 1 8] ++ commitG 0 4 ++
      waitG 0 5 ++ poll 1 0 2 ++ pfence 1 1 w ++ stRel 1 2 3 1).toArray }

/-- A tile copy's map (location 0, at address 0), written by thread 0 (CTA 0), which runs the tensormap release and
releases `f1`; thread 1 (CTA `c`) acquires `f1`, runs the tensormap acquire of the map and releases `f2`; thread 2
(CTA 1) acquires `f2` and copies through the map into `slot` (simplification: a constant). Locations: the map 0, `slot`
1, `f1` 2, `f2` 3. Events: thread 0's store (4), release fence (5), release (6), thread 1's poll (7), acquire fence
(8), release (9), thread 2's poll (10), the copy's issue (11), its read of the map (12) and write (13), the commit
(14), the wait (15). -/
def mapFence (c : Nat) : Layout :=
  { locs := 4, ctas := #[0, c, 1], home := #[0, 0, 0, 0], answer := fun _ => none,
    evs := (inits [.num 0, .num 0, .num 0, .num 0] ++
      st 0 0 0 1 ++ one 0 1 (.fence (.tmapRelease none)) ++ stRel 0 2 2 1 ++
      poll 1 0 2 ++ one 1 1 (.fence (.tmapAcquire 0)) ++ stRel 1 2 3 1 ++
      poll 2 0 3 ++ issue 2 1 .bulkGroup ++ [.unit 11 ⟨[0], .read .weak (.feed (.map 0 true)) (.num 0)⟩, uW 11 1 5] ++
      commitG 2 2 ++ waitG 2 3).toArray }

/-- A proxy fence orders an access outside the generic proxy only in the CTA that performs or issued it
(`Exec.ProxyFence`), a tile copy's read of its map included (the last two rows): run by
another thread of CTA 0 it orders CTA 0's store before CTA 0's bulk store; run in a peer CTA or in another cluster,
though on the path and naming the bytes, it does not, and the two race, the stage in shared or in global memory. Wrong
readings each fail a row: any fence on the path (the rows of CTAs 1 and 2 turn clean); the fence's own thread's copies
only (the rows of CTA 0 turn racy); a fence's CTA asked of shared memory alone (the eighth and the last turn clean). -/
def fencePlaceRows : List Row := [
  ⟨pfenceRelay 0 (.sp .shared), [], .clean true⟩,
  ⟨pfenceRelay 0 .generic, [], .clean true⟩,
  ⟨pfenceRelay 1 .cluster, [], .bad "race" true⟩,
  ⟨pfenceRelay 1 .generic, [], .bad "race" true⟩,
  ⟨pfenceRelay 2 .cluster, [], .bad "race" true⟩,
  ⟨pfenceRelay 2 .generic, [], .bad "race" true⟩,
  ⟨{ pfenceRelay 0 .generic with shared := [] }, [], .clean true⟩,
  ⟨{ pfenceRelay 1 .generic with shared := [] }, [], .bad "race" true⟩,
  ⟨mapFence 1, [], .clean true⟩,
  ⟨mapFence 0, [], .bad "race" true⟩]

/-! ## A bulk copy's completion, its implicit proxy fence (`Exec.Surfaces`)

fresh check's probe as rows. Thread 0 (CTA 0)
bulk-stores 1 into `out` (a bulk-group store; simplification: the copied value is a constant, so its shared source is
omitted) and commits the group; then `bulkTail` waits for it (`wait_group 0`) and issues a `cp.async` whose unit reads
`out`, through the generic proxy, into `dst`. The completion "is followed by an implicit generic-async proxy fence"
(S:20841–20843) and the `cp.async` is "ordered after prior instructions in the same thread" (S:7229–7230), so the
store's write is causally before the read: clean, the stale 0 forbidden. Locations: `out` 0, `dst` 1 (shared), `T` 2
(shared), `g` 3. Events: the store's issue (4) and its unit's write of `out` (5), the commit (6), then the tail from
event 7 and record 2. -/
def bulkProg (tail : List E) : Layout :=
  { locs := 4, shared := [1, 2], answer := fun _ => none,
    evs := (inits [.num 0, .num 0, .num 0, .num 0] ++ issue 0 0 .bulkGroup ++ [uW 4 0 1] ++ commitG 0 1 ++
      tail).toArray }

/-- A generic store to `T` (4), a bulk-group store of a constant into `g` (its issue 5, its unit's write 6), its commit
(7) and `wait_group 0` (8), then a bulk-group store whose unit reads `T` (its issue 9, the read 10) into `out` (11). -/
def otherCopy : Layout :=
  { locs := 4, shared := [1, 2], answer := fun _ => none,
    evs := (inits [.num 0, .num 0, .num 0, .num 0] ++ st 0 0 2 1 ++ issue 0 1 .bulkGroup ++ [uW 5 3 1] ++
      commitG 0 2 ++ waitG 0 3 ++ issue 0 4 .bulkGroup ++ [uR 9 2, uCopy 9 0 10]).toArray }

/-- A bulk copy's completion fences that copy's own accesses only, once observed (`Exec.Surfaces`). Each wrong reading
fails a row: no fence reaching a later operation through its issue (the first row turns racy); a fence at the commit,
unobserved (the second turns clean); a fence at the completion for every access (the third turns clean). -/
def bulkFenceRows : List Row := [
  -- the copy's write, its completion observed by wait_group, then a cp.async reading it: clean, the stale 0 forbidden
  ⟨bulkProg (waitG 0 2 ++ issue 0 3 .cpAsync ++ [uR 8 0, uCopy 8 1 9]), [.rd 9 0], .clean false⟩,
  -- near miss: no wait_group, nothing observes the completion: the read races the write, the stale 0 admitted
  ⟨bulkProg (issue 0 2 .cpAsync ++ [uR 7 0, uCopy 7 1 8]), [.rd 8 0], .bad "race" true⟩,
  -- an unrelated copy's completion fences none of the generic store's bytes: its later bulk read of `T` races it
  ⟨otherCopy, [.rd 10 0], .bad "race" true⟩]

/-! ## A cycle through two completions with a non-blocking acquire (`Exec.BaseAcyclic`)

`relay2` (its `run/lean/Witness3.lean`, rows): thread 0 (CTA 0) waits on `bar0`, then bulk-copies
`src` into CTA 1's `dst1`, completing on `bar1`; thread 1 (CTA 1) waits on `bar1`, then releases `f`; thread 2 (CTA 0)
loads `f` with `.acquire`, then bulk-copies `src` into `dst0`, completing on `bar0`. The arrives (expecting one byte)
are `.relaxed.cluster` and the waits `.acquire.cluster`, as the copy into the other CTA completes there: at
`.cta` the other CTA's `complete_tx` is not morally strong with the arrive or the wait (S:7097–7108), so no
wait observes a completion and the load reading 1 is admitted (no order lost to soundness, one PTX's text may give
missed). Thread 2's load reading 1 closes a cycle through both copies' issues and completions, but not one of the steps that
carry an operation (`Exec.BaseAcyclic`), a completion being none.
No operation precedes itself either (`Exec.BaseCause`: a completion precedes for its own copy alone, S:7240–7244) and no wait
puts it in time (the load does not block, so it holds nothing for `NoThinAir`), so the model admits it.
A first cluster round shows each CTA started (S:1666–1669). Locations: `src` 0 (holding 7), `dst0` 1 (CTA 0's), `dst1`
2 (CTA 1's), `bar0` 3 (CTA 0's), `bar1` 4 (CTA 1's), `f` 5, the round 6. Events: the round 7–12; thread 0's arrive
(13), query and wait (14, 15), issue (16), its unit's read (17), copy (18) and `complete_tx` (19); thread 1's arrive
(20), query and wait (21, 22), release (23); thread 2's load (24), issue (25), its unit's read (26), copy (27) and
`complete_tx` (28); then the exits (29–31). -/
def relay2 : Layout :=
  { locs := 7, ctas := #[0, 1, 0], clu := fun c => c - c % 2, home := #[0, 0, 1, 0, 1, 0, 0], shared := [1, 2, 3, 4],
    answer := fun _ => none,
    evs := (inits [.num 7, .num 0, .num 0, imb 1, imb 1, .num 0, .arrived 0] ++
      barArr 0 0 6 ++ barWait 0 1 6 3 ++ barArr 1 0 6 ++ barWait 1 1 6 3 ++ barArr 2 0 6 ++ barWait 2 1 6 3 ++
      mbArr 0 2 3 .relaxed 1 .cluster ++ mbWait 0 3 3 .acquire .cluster ++ issue 0 4 .bulkMb ++ [uR 16 0, uCopy 16 2 17, uCtx 16 4 1] ++
      mbArr 1 2 4 .relaxed 1 .cluster ++ mbWait 1 3 4 .acquire .cluster ++ stRel 1 4 5 1 ++
      one 2 2 (.acc ⟨[5], .read (.strong .acquire .gpu) .ret (.num 0)⟩) ++ issue 2 3 .bulkMb ++
      [uR 25 0, uCopy 25 1 26, uCtx 25 3 1] ++ exit 0 5 ++ exit 1 5 ++ exit 2 4).toArray }

/-- Thread 2's load reading 1 is admitted (clean): its cycle through both copies'
issues and completions is no base-causality cycle, and no wait puts it in time. Reading 0 is admitted too. -/
def orderRows : List Row := [⟨relay2, [.rd 24 1], .clean true⟩, ⟨relay2, [.rd 24 0], .clean true⟩]

end Lachesis.Rows
