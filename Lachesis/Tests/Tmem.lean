import Tools.Runner

/-! # EVT: Tensor Memory decided on steps and programs (never lands)

The allocator's rules (`TmemState`, `Upd.alloc`/`dealloc`/`relinquish`, `Cond.room`, `Exec.Leak`, the thread step's
`tcStep` with `ArgOk`) and the accesses' (`tcgen05.ld`, `st`, `wait`: `tcIssue`, `Env.tcCells`, `TcShape.off`), each
decided on both sides: on one step of one lane (`Instr.step`, `decide`, or `native_decide` where a grant's or free's
4,096 cells are more than `decide` unfolds) against an instance
given by hand, as `Prog.Met` reads it off the runs, and on whole programs through the checker (`Runner.summary`,
`native_decide`: its faults and whether the outcome is admitted, the search exhaustive within its bounds). Each
statement's doc names the wrong reading it separates. -/

namespace Lachesis.Tmem

open Lachesis Runner

/-! ## Steps -/

/-- A cell's location in the step tests: its address plus 10^6, for a lane below 128 and a column below 512
(`Front.Vars.locateIn`'s range). -/
def cellAt (a : Nat) : Nat := 1000000 + a

/-- One instruction at pc 0 for the lane of `%tid.x` `t`, its warp's lanes 0 and 1 launched; registers `Fin 3`; the
allocator at location 0; the shared slot `[4, 8)` its address is written to; the Tensor Memory cells (`cellAt`); the
warp's instances at 200 on. -/
def envT (t : Nat) (i : Instr (Fin 3)) : Env (Fin 3) Nat :=
  { code := [(none, i), (none, .exit)], tid := t,
    locate := fun sp al a =>
      if sp = .sp .shared ∧ 4 ≤ a ∧ a < 8 ∧ a % al = 0 then some a
      else if sp = .sp .tmem ∧ a / 2 ^ 16 < 128 ∧ a % 2 ^ 16 < 512 then some (cellAt a) else none,
    wgLanes := 3 * 2 ^ (32 * (t % 128 / 32)), ctaSize := 32, cluSize := 2, leader := fun _ => 0, policy := cachePolicies.contains, round := fun m => m, bar := fun _ => 100, meet := fun _ k => 200 + k,
    alloc := some 0 }

/-- The cells of every lane in the `32·k` columns from address `a`. -/
def cellsAt (a k : Nat) : List Nat :=
  (List.range 128).flatMap fun r => (List.range (32 * k)).map fun c => cellAt (a + 2 ^ 16 * r + c)

/-- Every lane below `n` present, offering `x` at line 0. -/
def all (n x : Nat) : Offers := fun k => if k.val < n then some ⟨0, x⟩ else none

/-- What a lane is told at a meeting at instance `i`: its arrival and its wait read no arrivals (a step reads no value of
the word), and its own reads after them, or its unit's, return `vs` in order. -/
def met (i : Offers) (vs : List Val := []) : Told :=
  ⟨fun j => if j < 2 then .arrived 0 else vs.getD (j - 2) (.num 0), fun _ j => vs.getD j (.num 0), i⟩

/-- A lane's rendezvous at its warp's first `tcgen05` instance (location 200), offering `x` at line 0 and reading
instance `i`: its meeting and weak arrival, then its weak wait for the warp's two lanes (S:41560–41561; weak: D-TL). -/
def rdv (x : Nat) (i : Offers) : List (List (Ev Nat)) :=
  [[.meet 200 ⟨0, x⟩ i, .acc ⟨[200], .rmw .weak .rendezvousArrive none (.arrived 0)⟩],
   [.acc ⟨[200], .read .weak (.wait (.reached 2)) (.arrived 0)⟩]]

/-- An allocator holding the allocations `as` (each its first unit and its units), the next bounded by `cap`. -/
def held (as : List (Nat × Nat)) (cap : Nat := 16) : Val :=
  .tmem [⟨as.foldl (fun s (b, k) => s.set b k) (List.replicate 16 0), cap⟩]

/-- What a lane allocating `n` columns with `dst` 4 offers: `nCols` and the address (`ArgOk`). -/
def dst (n : Nat) : Nat := Nat.pair n 4

/-- `tcgen05.alloc [4], 32` (one unit). -/
def alloc32 : Instr (Fin 3) := .alloc (.imm 4) (.imm 32)

/-- What an unpaired allocation at instance `i` is told: the allocator's state `a`, what the granted cells hold (`c`),
and the arrivals at the instance's word that its second arrival and its last wait read. -/
def alloc (i : Offers) (a : Val) (c : Val := .unheld) : Told := met i [a, .num 0, c, .arrived 1, .arrived 3]

/-- The record a lane's step emits, picking `n` (an allocation's base), or `none` where it has no step. -/
def recOf (t : Nat) (i : Instr (Fin 3)) (told : Told) (n : Nat := 0) : Option (StepOut Nat) :=
  (Instr.step (envT t i) {} told { Pick.all with num := fun j => if j = 0 then n else 0 } i).map (·.1)

/-- Whether a lane's step says that its line failed. -/
def failOf (t : Nat) (i : Instr (Fin 3)) (told : Told) : Option Bool := (recOf t i told).map (·.fails)

/-- Whether an allocation of `n` columns at base `b` returns on the allocator's state `a`: the condition of the wait its
step records, on the value it reads; none where the step cannot pick `b`. -/
def grants (n b : Nat) (a : Val) : Option Bool :=
  (recOf 0 (.alloc (.imm 4) (.imm n)) (alloc (all 1 (dst n)) a) b).bind fun r => r.own.flatten.findSome? fun
    | .acc ⟨_, .rmw _ _ (some (.wait c)) v⟩ => c.eval v
    | _ => none

/-- Lane 0 allocating 32 columns from a free allocator at unit 0: its rendezvous (`rdv`), a blocking read-modify-write
of the allocator waiting for room, its grant of the cells of all 128 lanes in columns 0–31, reading them unheld, and its
weak store of the address 0 (lane 0, column 0), then its second weak arrival at the instance's word and its wait for
it, which every lane takes (`alloc_mate`). Wrong readings separated: the store before the grant (one stage), a release
store, the address in units rather than columns, the allocation before the warp's lanes have all arrived; a grant of
lane 0's cells alone, or of none; the grant's read fixed unheld, which leaves no run where every cell it covers holds data (then
`Exec.Returns` gives a number): where the cells hold 7, it reads 7; no second arrival, the mates running on past an allocation
waiting for room (`litmus/tcgen05/alloc-blocked-warp-mate-waits-hangs`). -/
theorem alloc_free : recOf 0 alloc32 (alloc (all 1 (dst 32)) (.tmem [TmemState.init])) =
    some ⟨rdv (dst 32) (all 1 (dst 32)) ++
      [[.acc ⟨[0], .rmw .weak (.alloc 0 1) (some (.wait (.room 1))) (.tmem [TmemState.init])⟩],
       [.acc ⟨(cellsAt 0 1), .rmw .weak (.alloc 0 1) none .unheld⟩],
       [.acc ⟨[4, 5, 6, 7], .write .weak 0⟩],
       [.acc ⟨[200], .rmw .weak .rendezvousArrive none (.arrived 1)⟩],
       [.acc ⟨[200], .read .weak (.wait (.reached 3)) (.arrived 3)⟩]], []⟩ ∧
    (recOf 0 alloc32 (alloc (all 1 (dst 32)) (.tmem [TmemState.init]) (.num 7))).map (·.own[3]?) =
      some (some [.acc ⟨(cellsAt 0 1), .rmw .weak (.alloc 0 1) none (.num 7)⟩]) := by native_decide

/-- With unit 0 held, a grant at unit 1 writes column 32 (`alloc-two-warps-share-512-columns`' second grant). -/
theorem alloc_next :
    (recOf 0 alloc32 (alloc (all 1 (dst 32)) (held [(0, 1)])) 1).map (·.own[4]?) =
      some (some [.acc ⟨[4, 5, 6, 7], .write .weak 32⟩]) ∧ grants 32 1 (held [(0, 1)]) = some true := by native_decide

/-- No grant overlaps a held unit: with unit 0 held an allocation cannot take base 0. Wrong reading separated: the
column-0 grant (the old front end's). -/
theorem alloc_held : grants 32 0 (held [(0, 1)]) = none := by native_decide

/-- A grant is size-aligned (D-TA): 64 columns (two units) cannot be taken at unit 1 though units 1 and 2 are free. -/
theorem alloc_misaligned : grants 64 1 (held [(0, 1)]) = none := by native_decide

/-- With no unit free the step is there at any base, and waits. Wrong reading separated: a line that refuses what it
read. -/
theorem alloc_waits : (List.range 16).all (fun b => grants 32 b (held ((List.range 16).map ((·, 1)))) == some false) := by
  native_decide

/-- `nCols` must be a power of 2 in [32, 512] (S:41472–41473): 48 has no step. -/
theorem alloc_48 :
    recOf 0 (.alloc (.imm 4) (.imm 48)) (alloc (all 1 (dst 48)) (.tmem [TmemState.init])) =
      none :=
  by decide

/-- The allocation waits for room: it answers false where no aligned range is free, even with enough free
units in total (units 0, 2, 4, … held: eight free, no two adjacent aligned ones), so a count would let it through. -/
theorem room_fragmented :
    (Cond.room 2).eval (held ((List.range 8).map ((2 * ·, 1)))) = some false ∧
    (Cond.room 1).eval (held ((List.range 8).map ((2 * ·, 1)))) = some true := by decide

/-- A full allocator answers false for the least size; freed, true for the greatest. -/
theorem room_full : (Cond.room 1).eval (held ((List.range 16).map ((·, 1)))) = some false ∧
    (Cond.room 16).eval (held []) = some true := by decide

/-- A lane other than the lowest launched meets, then waits for the performing lane's second arrival at the instance's
word (three arrivals: the warp's two and that one): S:41445–41451, S:41560–41561. Wrong readings separated: every lane
allocates (the old warp-wide instruction performed by each lane); the lane running on past its warp's allocation
(`litmus/tcgen05/alloc-blocked-warp-mate-waits-hangs`, hole 2). -/
theorem alloc_mate :
    (recOf 1 alloc32 (alloc (all 2 (dst 32)) (.tmem [TmemState.init]))).map (·.own) =
      some (rdv (dst 32) (all 2 (dst 32)) ++ [[.acc ⟨[200], .read .weak (.wait (.reached 3)) (.arrived 3)⟩]]) := by
  decide

/-- An instance lacking a lane, as one exited would (undefined, S:41568–41569), is no failure of the step: lane 0's step
is the same as with the whole warp, and its wait at the instance's word, counting the warp's two lanes, never answers
for a lane that never arrives (D-EX, `Step.syncEvs`): `alloc_lane_exits` hangs. -/
theorem alloc_absent_no_failure :
    failOf 0 alloc32 (alloc (all 1 (dst 32)) (.tmem [TmemState.init])) = some false ∧
    failOf 0 alloc32 (alloc (all 2 (dst 32)) (.tmem [TmemState.init])) = some false := by
  native_decide

/-- The lowest launched lane performs (`Env.leads`), whatever the instance: with lane 0 absent from the instance (a
prefix of the runs where it has not arrived), lane 1 meets and waits; in a launch holding lane 1 but not lane 0, lane 1
performs (its rendezvous's two stages, then the allocator's, the grant's, the store's, its second arrival and its wait).
Wrong readings separated:
the lowest lane present in the instance, which in such a prefix makes lane 1 allocate and then lane 0 again; lane 0 by
number, which leaves a warp launched without lane 0 allocating nothing (`litmus/tcgen05/alloc-warp-without-lane-0`). -/
theorem alloc_leads : (recOf 1 alloc32 (alloc (fun k => if k.val = 1 then some ⟨0, dst 32⟩ else none)
    (.tmem [TmemState.init]))).map (·.own.length) = some 3 ∧
    (Instr.step { envT 1 alloc32 with wgLanes := 2 } {} (alloc (fun k => if k.val = 1 then some ⟨0, dst 32⟩ else none)
      (.tmem [TmemState.init])) .all alloc32).map (·.1.own.length) = some 7 := by native_decide

/-- The lanes must give one `nCols` (S:41568–41569): at lane 1 offering 64 lane 0's line fails. -/
theorem alloc_ncols_differ : failOf 0 alloc32 (alloc (fun k => if k.val = 0 then some ⟨0, dst 32⟩ else
    if k.val = 1 then some ⟨0, dst 64⟩ else none) (.tmem [TmemState.init])) = some true := by
  native_decide

/-- The lanes must give one `dst` (D-DT): at lane 1 naming another address lane 0's line fails. -/
theorem alloc_dst_differ : failOf 0 alloc32 (alloc (fun k => if k.val = 0 then some ⟨0, dst 32⟩ else
    if k.val = 1 then some ⟨0, Nat.pair 32 8⟩ else none) (.tmem [TmemState.init])) = some true := by
  native_decide

/-- Allocating after the CTA relinquished the right to allocate (the bound 0) is undefined (S:41509–41512); before,
defined. -/
theorem alloc_after_relinquish : (Upd.alloc 0 1).eval (held [] 0) = none ∧ ((Upd.alloc 0 1).eval (held [])).isSome ∧
    (Upd.relinquish 0).eval (held [(0, 1)] 1) = some (held [(0, 1)] 0) := by decide

/-- A larger allocation after a smaller one is undefined (S:41469–41470; PTX 9.5); an equal or smaller one is not. -/
theorem alloc_grows : (Upd.alloc 2 2).eval (held [(0, 1)] 1) = none ∧ ((Upd.alloc 1 1).eval (held [(0, 1)] 1)).isSome ∧
    ((Upd.alloc 2 1).eval (held [(0, 2)] 2)).isSome := by decide

/-- A deallocation frees held units and is undefined on free ones ("taddr must point to a previous Tensor Memory
allocation", S:41454–41455): column 0 frees held unit 0; column 32 names unit 1, free. -/
theorem dealloc_held : (Upd.dealloc 0 0 1).eval (held [(0, 1)]) = some (.tmem [TmemState.init]) ∧
    (Upd.dealloc 0 32 1).eval (held [(0, 1)]) = none := by decide

/-- The address must be an allocation's: a unit's first column (16 is not), lane 0 (`0x10000` is lane 1), its units
within the 512 columns (480 with two units reaches column 544, which unit arithmetic modulo 16 units would wrap to
unit 0). Wrong reading separated: the address divided into units, its remainder and lane dropped. -/
theorem dealloc_bad_addr : (Upd.dealloc 0 16 1).eval (held [(0, 1)]) = none ∧
    (Upd.dealloc 0 0x10000 1).eval (held [(0, 1)]) = none ∧ (Upd.dealloc 0 480 2).eval (held [(0, 1), (15, 1)]) = none ∧
    ((Upd.dealloc 0 448 2).eval (held [(14, 2)])).isSome := by decide

/-- A deallocation names one allocation whole (D-TD): two adjacent one-unit allocations freed by one two-unit
deallocation, or either half of a two-unit allocation freed, is undefined; the whole two-unit one is freed. Wrong
reading separated: the freed units read off the free units alone, the rule before, which freed the first. -/
theorem dealloc_whole : (Upd.dealloc 0 0 2).eval (held [(0, 1), (1, 1)]) = none ∧
    (Upd.dealloc 0 0 1).eval (held [(0, 2)]) = none ∧ (Upd.dealloc 0 32 1).eval (held [(0, 2)]) = none ∧
    (Upd.dealloc 0 0 2).eval (held [(0, 2)]) = some (.tmem [TmemState.init]) := by decide

/-- A grant and a free on a cell (`Upd.eval`): the grant turns an unheld cell into leftover contents and is undefined
on a held one; the free turns data unheld (leftover contents read as a number, `Exec.Returns`) and is undefined on an
unheld cell. Wrong readings
separated: a grant keeping the cell's value (T1195 refuted it), or zeroing it (T1152 and T1154 kept it); a free of a
cell no allocation holds defined. -/
theorem cell_grant_free : (Upd.alloc 0 1).eval .unheld = some .leftover ∧ (Upd.alloc 0 1).eval (.num 7) = none ∧
    (Upd.dealloc 0 0 1).eval (.num 7) = some .unheld ∧ (Upd.dealloc 0 0 1).eval .unheld = none := by decide

/-- The performing lane's deallocation names its address: `tcgen05.dealloc 32, 32` updates the allocator and frees
the cells of all 128 lanes in columns 32–63, at one stage, the free reading what the cells hold; with unit 1 not held
it steps all the same, its update undefined (`Invalid`), not a stuck step whose instance decides it; at `0x10000` (lane
1) its 128 lanes leave the Tensor Memory and it has no step. Wrong readings separated: the address checked in the step
against the allocator or the instance's leader; a free of lane 0's cells alone. -/
theorem dealloc_addr :
    (recOf 0 (.dealloc (.imm 32) (.imm 32)) (met (all 1 (Nat.pair 32 32)) [held [(1, 1)]])).map
      (·.own.getLast?) =
      some (some [.acc ⟨[0], .rmw .weak (.dealloc 0 32 1) none (held [(1, 1)])⟩,
        .acc ⟨(cellsAt 32 1), .rmw .weak (.dealloc 0 32 1) none (.num 0)⟩]) ∧
    (recOf 0 (.dealloc (.imm 32) (.imm 32)) (met (all 1 (Nat.pair 32 32)) [held [(0, 1)]])).isSome ∧
    recOf 0 (.dealloc (.imm 0x10000) (.imm 32)) (met (all 1 (Nat.pair 32 0x10000)) [held [(0, 1)]]) = none := by
  native_decide

/-- The lanes name one allocation (`tcStep`: each offers `Nat.pair nCols taddr`, D-DT): lane 0's step, with `taddr` 0
and `nCols` 32, fails at an instance where lane 1 offers `taddr` 32 (inside the allocation at 0 but not its address)
or `nCols` 64, and not where it offers the same. Wrong reading separated: an offer of `nCols` alone, which passes the
first. The reading that judges only the performing lane's `taddr` is separated on programs, where
each lane's offer is its own step's (`dealloc_taddr_programs`). -/
theorem dealloc_lanes_one_taddr :
    failOf 0 (.dealloc (.imm 0) (.imm 32)) (met (fun k => if k.val = 0 then some ⟨0, Nat.pair 32 0⟩ else
      if k.val = 1 then some ⟨0, Nat.pair 32 32⟩ else none) [held [(0, 1)]]) = some true ∧
    failOf 0 (.dealloc (.imm 0) (.imm 32)) (met (fun k => if k.val = 0 then some ⟨0, Nat.pair 32 0⟩ else
      if k.val = 1 then some ⟨0, Nat.pair 64 0⟩ else none) [held [(0, 1)]]) = some true ∧
    failOf 0 (.dealloc (.imm 0) (.imm 32)) (met (all 2 (Nat.pair 32 0)) [held [(0, 1)]]) = some false := by
  native_decide

/-! ## Programs -/

/-- I13a's shape on one thread: allocate 32 columns, read the address, free them, store 1. -/
def allocFree : String :=
  "name alloc, read the address, dealloc, exit: clean\nstatus PTX S:41445-41465\nexpect allowed\nprogram clean\nblock 1\ndecl .global .u32 out;\nlocal .shared .align 4 .b32 taddr;\nthread 0 0\n  tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [taddr], 32;\n  ld.shared.u32 %r0, [taddr];\n  tcgen05.dealloc.cta_group::1.sync.aligned.b32 %r0, 32;\n  mov.u32 %r1, 1;\n  st.global.u32 [out], %r1;\nfinal out = 1\n"

/-- I13b's shape: no dealloc before the exit. -/
def allocLeak : String :=
  "name alloc and exit without dealloc: bad\nstatus PTX S:41464-41465\nexpect bad\nblock 1\nlocal .shared .align 4 .b32 taddr;\nthread 0 0\n  tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [taddr], 32;\n"

/-- An allocation after `relinquish_alloc_permit`. -/
def allocAfterRelinquish : String :=
  "name relinquish, then alloc: bad\nstatus PTX S:41509-41512\nexpect bad\nblock 1\nlocal .shared .align 4 .b32 taddr;\nthread 0 0\n  tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;\n  tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [taddr], 32;\n  ld.shared.u32 %r0, [taddr];\n  tcgen05.dealloc.cta_group::1.sync.aligned.b32 %r0, 32;\n"

/-- 32, then 64 columns (`litmus/tcgen05/alloc-larger-after-smaller-is-bad` on one thread, its frees dropped): the
second allocation is undefined, and the first is never freed. -/
def allocGrows : String :=
  "name 32 then 64 columns: bad\nstatus PTX S:41469-41470\nexpect bad\nblock 1\nlocal .shared .align 4 .b32 a;\nlocal .shared .align 4 .b32 b;\nthread 0 0\n  tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [a], 32;\n  tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [b], 64;\n"

/-- A two-thread warp at one body (`bra JOIN`) whose lane 1 skips the alloc by its guard: lane 0 waits for it for good,
a hang where PTX calls the program undefined (S:41563–41566). -/
def allocLaneSkips : String :=
  "name lane 1 skips the alloc by its guard at the line lane 0 runs: lane 0 waits for it for good\nstatus PTX S:41563-41569\nexpect bad\nblock 2\nlocal .shared .align 4 .b32 a;\nthread 0 0\n  JOIN:\n  mov.u32 %r1, %tid.x;\n  setp.eq.u32 %p0, %r1, 0;\n  @%p0 tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [a], 32;\nthread 0 1\n  bra JOIN;\n"

/-- Lane 1 exits before its warp's `tcgen05.alloc` (undefined, S:41568–41569: "or if any thread in the warp has
exited"): lane 0 waits for it for good, a hang (D-EX). -/
def allocLaneExits : String :=
  "name lane 1 exits before its warp's tcgen05.alloc; lane 0 allocates, frees and stores\nrecords PTX S:41568-41569 (all threads of the warp must execute the same tcgen05.alloc: undefined)\nexpect bad\nblock 2\ndecl .global .u32 out;\nlocal .shared .align 4 .b32 a;\nthread 0 0\n  tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [a], 32;\n  ld.shared.u32 %r0, [a];\n  tcgen05.dealloc.cta_group::1.sync.aligned.b32 %r0, 32;\n  st.global.u32 [out], 1;\nthread 0 1\n  exit;\nfinal out = 1\n"

/-- A `tcgen05.fence` is one event of its kind: the step emits the fence the instruction carries. -/
theorem fence_step : (Instr.step (envT 0 (.fence .tcAfter)) {} .all .all (.fence .tcAfter)).map (·.1) =
    some ⟨[[.fence .tcAfter]], []⟩ := by decide

/-- A deallocation at column 16 of a 32-column grant at column 0 (the fresh check's `deallocMisaligned`): undefined
("taddr must point to a previous Tensor Memory allocation", S:41454–41455), and the grant never freed. Wrong reading
separated: the address checked in the step against the instance's leader, which a hand-chosen instance escapes. -/
def deallocMisaligned : String :=
  "name dealloc at column 16: bad\nstatus PTX S:41454-41455\nexpect bad\nblock 1\nlocal .shared .align 4 .b32 taddr;\nthread 0 0\n  tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [taddr], 32;\n  ld.shared.u32 %r0, [taddr];\n  add.u32 %r0, %r0, 16;\n  tcgen05.dealloc.cta_group::1.sync.aligned.b32 %r0, 32;\n"

theorem alloc_free_clean : summary allocFree = some ([], true) := by native_decide

theorem alloc_leak : summary allocLeak = some (["leak"], true) := by native_decide

theorem alloc_after_relinquish_invalid : summary allocAfterRelinquish = some (["invalid"], true) := by native_decide

theorem alloc_grows_invalid : summary allocGrows = some (["invalid", "leak"], true) := by native_decide

/-- A guard every lane of the warp evaluates identically, false (S:41563–41566 allows it, as the warps but one of a
Gluon matmul kernel studied skip their `@%p1 tcgen05.alloc`): no lane joins, and both relinquish at
one line. -/
def allocWarpSkips : String :=
  "name every lane skips the alloc by its guard, then both relinquish at one line: clean\nstatus PTX S:41563-41566\nexpect allowed\nprogram clean\nblock 2\nlocal .shared .align 4 .b32 a;\nthread 0 0\n  JOIN:\n  mov.u32 %r1, %tid.x;\n  setp.eq.u32 %p0, %r1, 5;\n  @%p0 tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [a], 32;\n  tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;\nthread 0 1\n  bra JOIN;\n"

/-- Both lanes run `tcgen05.relinquish_alloc_permit`, each at a line of its own (a litmus file's threads run one code,
each entering at its own body): not "the same" instruction (S:41563–41566), undefined (`MeetOk`'s one line, D-WARP). -/
def allocTwoSites : String :=
  "name both lanes of a two-thread warp run tcgen05.relinquish_alloc_permit, each at a line of its own: undefined\nstatus PTX S:41563-41566 (all threads in the warp must execute the same tcgen05 instruction)\nexpect bad\nblock 2\nthread 0 0\n  tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;\nthread 0 1\n  tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;\n"

/-- The pairs: a lane skipping the instruction its mates run, or exited before it, holds them (wrong reading
separated: a missing lane counted as arrived, which certified `allocLaneExits` clean before this layer); a guard false
for the whole warp is fine (wrong reading separated: a false guard on an `.aligned` instruction undefined, D-AG before
this layer); two lanes at two lines are undefined (at one line they meet:
`litmus/tcgen05/alloc-two-lanes-one-line-clean`, whose search is too long for a Lean test). -/
theorem alloc_guards_exits : summary allocLaneSkips = some (["hang"], false) ∧
    summary allocLaneExits = some (["hang"], false) ∧ summary allocWarpSkips = some ([], true) ∧
    summary allocTwoSites = some (["undefined"], true) := by native_decide

theorem dealloc_misaligned_invalid : summary deallocMisaligned = some (["invalid", "leak"], true) := by native_decide

/-- `litmus/tcgen05/dealloc-nonleader-taddr-outside-allocation-bad` without its relinquish and store: lane 1 passes
`taddr` 32, inside the warp's 512-column allocation at 0 but not its address ("taddr must point to a previous Tensor
Memory allocation", S:41454–41455). -/
def deallocTaddrDiffer : String :=
  "name lane 1 passes tcgen05.dealloc taddr 32, inside the allocation at 0 but not its address: undefined\nstatus PTX S:41454-41455\nexpect bad\nblock 2\nlocal .shared .align 4 .b32 slot;\nthread 0 0\n  mov.u32 %r1, 0;\n  JOIN:\n  tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [slot], 512;\n  bar.warp.sync 0xffffffff;\n  tcgen05.dealloc.cta_group::1.sync.aligned.b32 %r1, 512;\nthread 0 1\n  mov.u32 %r1, 32;\n  bra JOIN;\n"

/-- Its twin: both lanes pass the allocation's address 0 (512 columns, the only place they fit). -/
def deallocTaddrOne : String :=
  "name both lanes pass tcgen05.dealloc the allocation's address 0: clean\nstatus PTX S:41454-41455\nexpect allowed\nprogram clean\nblock 2\nlocal .shared .align 4 .b32 slot;\nthread 0 0\n  mov.u32 %r1, 0;\n  JOIN:\n  tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [slot], 512;\n  bar.warp.sync 0xffffffff;\n  tcgen05.dealloc.cta_group::1.sync.aligned.b32 %r1, 512;\nthread 0 1\n  mov.u32 %r1, 0;\n  bra JOIN;\n"

/-- Every lane's `taddr` counts (`tcStep`): at two addresses the meeting fails, bad [undefined] with its run; one address
is clean. Wrong reading separated: only the performing lane's `taddr` judged, which certified the first clean. -/
theorem dealloc_taddr_programs : summary deallocTaddrDiffer = some (["undefined"], true) ∧
    summary deallocTaddrOne = some ([], true) := by native_decide

/-! ## Accesses: `tcgen05.ld`, `st`, `wait` -/

/-- The record and register 0 after a lane's step, or `none` where it has no step. -/
def stepC (t : Nat) (i : Instr (Fin 3)) (told : Told) : Option (StepOut Nat × Option Nat) :=
  (Instr.step (envT t i) {} told .all i).map fun (r, s) => (r, s.regs 0)

/-- `tcgen05.ld.sync.aligned.32x32b.x1.b32 {%r0}, [a]`. -/
def ld1 (a : Nat) : Instr (Fin 3) := .tcLd .s32x32b false [0] (.imm a) 0 0

/-- A lane's `tcgen05.ld` at `taddr` 0: its issue, then its warp's rendezvous offering the address, then, as the issue's
unit work, a read of its own lane's cell (lane 0, column 0); the register holds the value read from the step on (an
ordering through a register dependency is respected, S:41396–41400). Wrong readings separated: the read as the
thread's own access (nothing for `wait::ld` to report, `TrackedByArm`), the register written only at the wait. -/
theorem ld_cell : stepC 0 (ld1 0) (met (all 1 0) [.num 5]) =
    some (⟨[.issue .tcLd] :: rdv 0 (all 1 0), [[⟨[cellAt 0], .read .weak (.feed .tmem) (.num 5)⟩]]⟩, some 5) := by
  decide

/-- A lane's `tcgen05.st` of 7 at `taddr` 0: its issue, its meeting, and the write of its cell as unit work. -/
theorem st_cell : (stepC 0 (.tcSt .s32x32b false (.imm 0) 0 0 [.imm 7]) (met (all 1 0))).map (·.1) =
    some ⟨[.issue .tcSt] :: rdv 0 (all 1 0), [[⟨[cellAt 0], .write .weak 7⟩]]⟩ := by decide

/-- `tcgen05.wait::ld` and `wait::st` are their warp's rendezvous, then the completion wait of the kind they name
(`AsyncWait.tc`, reporting the thread's prior loads or stores, S:42137–42141). -/
theorem wait_kinds : (stepC 0 (.tcWait false) (met (all 1 0))).map (·.1) =
      some ⟨rdv 0 (all 1 0) ++ [[.asyncWait (.tc false)]], []⟩ ∧
    (stepC 0 (.tcWait true) (met (all 1 0))).map (·.1) =
      some ⟨rdv 0 (all 1 0) ++ [[.asyncWait (.tc true)]], []⟩ := by decide

/-- The access restriction (S:41648–41675): warp `w` of a warpgroup reaches lanes `32·w … 32·w + 31`. Lane 1 of warp 1
(`%tid.x` 33) reads lane 33 from its chunk's base `0x200000` (lane 32); from lane 0 (warp 0's chunk) and from lane 128
(no lane) it has no step. Warp 5 is warp 1 of its warpgroup, so `%tid.x` 161 reads lane 33 too. Wrong readings
separated: no restriction; the warp's rank in the CTA rather than in its warpgroup; the lane taken from `%tid.x`
rather than from the lane in the warp. -/
theorem ld_quarter : (stepC 33 (ld1 0x200000) (met (all 2 0x200000) [.num 5])).map (·.1.unit) =
      some [[⟨[cellAt 0x210000], .read .weak (.feed .tmem) (.num 5)⟩]] ∧
    stepC 33 (ld1 0) (met (all 2 0) [.num 5]) = none ∧
    stepC 33 (ld1 0x800000) (met (all 2 0x800000) [.num 5]) = none ∧
    (stepC 161 (ld1 0x200000) (met (all 2 0x200000) [.num 5])).map (·.1.unit) =
      some [[⟨[cellAt 0x210000], .read .weak (.feed .tmem) (.num 5)⟩]] := by decide

/-- `.16x256b` (Figure 189, S:39444–39463, `TcShape.off`): lane 5's four registers lie at lanes 1 and 9, columns 2 and 3 (its quad's pair of
columns, its row and the row 8 below); `.x2`'s next four at columns 10 and 11. Wrong readings separated: `.32x32b`'s
row per lane; registers along the row before the second row. -/
theorem ld_16x256b :
    (List.range 8).map (TcShape.s16x256b.off 5) =
      [(1, 2), (1, 3), (9, 2), (9, 3), (1, 10), (1, 11), (9, 10), (9, 11)] := by decide

/-- `.16x32bx2` (Figure 190, S:39464–39483; S:41754–41757): lanes 0–15 read their own row from the base, lanes 16–31 the row 16 below theirs from
the base plus the immediate half-split offset (in columns, `Env.tcCells`): lane 1's register 2 at lane 1, column 2, and
lane 17's at lane 1, column 2 + 8. -/
theorem ld_16x32bx2 :
    (envT 1 (.tcLd .s16x32bx2 false [0, 1, 2] (.imm 0) 0 8)).tcCells .s16x32bx2 false 3 0 8 =
      some [cellAt (2 ^ 16), cellAt (2 ^ 16 + 1), cellAt (2 ^ 16 + 2)] ∧
    (envT 17 (.tcLd .s16x32bx2 false [0, 1, 2] (.imm 0) 0 8)).tcCells .s16x32bx2 false 3 0 8 =
      some [cellAt (2 ^ 16 + 8), cellAt (2 ^ 16 + 9), cellAt (2 ^ 16 + 10)] := by
  decide

/-- `.16x64b` and `.16x128b` (Figures 187, 188, S:39398–39443; `TcShape.off`), as the B300 placed them (T1661):
`.16x64b`'s lane 5 at lane 9, column 0 (`l / 4 + 8·(l mod 2)`; not lane `l / 2`, 2, at column 1), its register 1 two
columns on, and lane 6 at lane 1, column 1; `.16x128b`'s lane 5 at lane 1, column 1 for register 0, at lane 9 for
register 1 (not lane 2, column 2·(l mod 2) + j), and four columns on for register 2. -/
theorem ld_16x64b_16x128b :
    (List.range 2).map (TcShape.s16x64b.off 5) = [(9, 0), (9, 2)] ∧ TcShape.s16x64b.off 6 0 = (1, 1) ∧
    (List.range 3).map (TcShape.s16x128b.off 5) = [(1, 1), (9, 1), (1, 5)] := by decide

/-- `.pack::16b` (S:41887–41889; `Env.tcCells`, `tcPack`, T1661): `.32x32b.x1` reads lane 0's columns 0 and 1 and packs
their low halves, the first low: `0x11112222` and `0x33334444` give `0x44442222` (not the high halves, `0x33331111`,
nor one cell). `.unpack::16b` (S:42077–42079, `tcUnpack`) writes `0x12345678` as `0x5678` in column 0 and `0x1234` in
column 1, each zero above (not the halves kept in place). Under `.16x32bx2` the half-split offset is added after the
doubling: lane 17's register 1 at columns 2 and 3 past offset 8, 10 and 11 (not 2·(1 + 8)). -/
theorem ld_pack :
    stepC 0 (.tcLd .s32x32b true [0] (.imm 0) 0 0)
        (met (all 1 0) [.num 0x11112222, .num 0x33334444]) =
      some (⟨[.issue .tcLd] :: rdv 0 (all 1 0), [[⟨[cellAt 0], .read .weak (.feed .tmem) (.num 0x11112222)⟩,
        ⟨[cellAt 1], .read .weak (.feed .tmem) (.num 0x33334444)⟩]]⟩, some 0x44442222) ∧
    (stepC 0 (.tcSt .s32x32b true (.imm 0) 0 0 [.imm 0x12345678]) (met (all 1 0))).map (·.1) =
      some ⟨[.issue .tcSt] :: rdv 0 (all 1 0), [[⟨[cellAt 0], .write .weak 0x5678⟩, ⟨[cellAt 1], .write .weak 0x1234⟩]]⟩ ∧
    (envT 17 (.tcLd .s16x32bx2 true [0, 1] (.imm 0) 0 8)).tcCells .s16x32bx2 true 2 0 8 =
      some [cellAt (2 ^ 16 + 8), cellAt (2 ^ 16 + 9), cellAt (2 ^ 16 + 10), cellAt (2 ^ 16 + 11)] := by
  decide

/-- The lanes must name one `taddr` (S:41900, `ArgOk`): at lane 1 offering another address lane 0's line fails. -/
theorem ld_taddr_differ : failOf 0 (ld1 0) (met fun k => if k.val = 0 then some ⟨0, 0⟩ else
    if k.val = 1 then some ⟨0, 32⟩ else none) = some true := by decide

/-- Warp 1's only thread (`%tid.x` 32) loads lane 0, warp 0's: undefined (S:41648–41675); from lane 32, its own
chunk, a cell no allocation holds (`Val.unheld`): a read of an object's state, `Invalid` (S:38652–38656: Tensor Memory
"is dynamically allocated"). Wrong readings separated: an access checked against no allocation (the rule before, clean
but for a leftover read); a never-granted cell read as leftover contents (`bad [leftover]`). -/
def ldChunk (a : Nat) : String :=
  s!"name warp 1 loads Tensor Memory lane {a / 65536}\nstatus PTX S:41648-41675\nexpect allowed\nblock 64\ndecl .global .u32 out;\nthread 0 32\n  mov.u32 %r0, {a};\n  tcgen05.ld.sync.aligned.32x32b.x1.b32 \{%r2}, [%r0];\n  tcgen05.wait::ld.sync.aligned;\n  mov.u32 %r1, 1;\n  st.global.u32 [out], %r1;\nfinal out = 1\n"

theorem ld_chunk : summary (ldChunk 0) = some (["undefined"], true) ∧
    summary (ldChunk 0x200000) = some (["invalid"], true) :=
  by native_decide

/-! ## `tcgen05.mma` and `tcgen05.cp` -/

/-- T1057's A descriptor (`litmus/tcgen05/descriptor-kind-f8f6f4-e4m3-same-swizzle-byte-map`): K-major, 128-byte
swizzle, SBO 1024, start `ap = amat + 128` with `amat` at 1024, base offset `(ap >> 7) & 7` = 1. -/
def descT1057 : Nat := 72 + 2 ^ 16 + 64 * 2 ^ 32 + 2 ^ 46 + 2 ^ 49 + 2 * 2 ^ 61

/-- The byte map (S:39490–39644, Table 50): row 0's second 16-byte chunk at `amat + 144` (T1057's marker, K = 16 of
1-byte elements), row 1's first chunk swizzled with phase 1 to `1296`. Wrong readings separated: no swizzle (1280); the
base offset ignored (1312). -/
theorem desc_t1057 :
    (Desc.of descT1057).map (fun d => (d.address false 1 0 16, d.address false 1 1 0)) = some (1168, 1296) := by decide

/-- An M = 64, N = 8 `kind::f16` instruction descriptor: f32 D (bits 4–5), f16 A and B (codes 0), N/8 at bit 17, M/16
at bit 24 (Table 51, S:40011–40035). -/
def idesc64x8 : Nat := 16 + 2 ^ 17 + 4 * 2 ^ 24

/-- K-major unswizzled descriptors: A from 0, B from 16384, 16-byte chunks 128 bytes apart (LBO), 8-row groups 256. -/
def descA : Nat := 8 * 2 ^ 16 + 16 * 2 ^ 32 + 2 ^ 46
def descB : Nat := 1024 + 8 * 2 ^ 16 + 16 * 2 ^ 32 + 2 ^ 46

/-- The instruction descriptor's forms (`IDesc.of`, Table 51): `idesc64x8` decodes, as it does with the sparsity
selector set (bits 0–1, read only when sparse, S:40039–40046) and with bit 3, saturation (S:40058–40064); each of bits
2, 6, 13, 14, 23, 29, 30 and 31 set gives none (PTX's fixed fields and D229). Wrong readings separated: the selector
judged (bits 0–1 none); a field not judged (one of those bits decoding); bit 3 ignored. -/
theorem idesc_forms : (IDesc.of idesc64x8).isSome ∧ (IDesc.of (idesc64x8 + 3)).isSome ∧
    (IDesc.of idesc64x8).map (·.sat) = some false ∧ (IDesc.of (idesc64x8 + 8)).map (·.sat) = some true ∧
    [2, 6, 13, 14, 23, 29, 30, 31].all (fun b => (IDesc.of (idesc64x8 + 2 ^ b)).isNone) := by decide

/-- The shared memory descriptor's forms (`Desc.of`, Table 49): `descA` decodes, as it does with swizzling code 2, 4 or
6; bit 14, 15, 30, 31, 47, 52, 53, 54 or 60 set, bit 46 clear (bits 46–48 not `0b001`) or swizzling code 1, 3, 5 or 7
give none (PTX's fixed bits and D229). Wrong readings separated: code 1 read as another 128-byte swizzle; bit 52 or 53
ignored; bits 46–48 unchecked. -/
theorem desc_forms : (Desc.of descA).isSome ∧ [2, 4, 6].all (fun c => (Desc.of (descA + c * 2 ^ 61)).isSome) ∧
    [14, 15, 30, 31, 47, 52, 53, 54, 60].all (fun b => (Desc.of (descA + 2 ^ b)).isNone) ∧
    (Desc.of (descA - 2 ^ 46)).isNone ∧ [1, 3, 5, 7].all (fun c => (Desc.of (descA + c * 2 ^ 61)).isNone) := by decide

/-- `envT` with shared bytes at their addresses and Tensor Memory cells (`cellAt`). -/
def envM (i : Instr (Fin 3)) : Env (Fin 3) Nat :=
  { envT 0 i with
    locate := fun sp _ a => if sp = .sp .shared then some a else
      if sp = .sp .tmem ∧ a / 2 ^ 16 < 128 ∧ a % 2 ^ 16 < 512 then some (cellAt a) else none }

/-- `tcgen05.mma.cta_group::1.kind::f16 [0], descA, descB, idesc64x8, {ms}, en`. -/
def mma64 (ms : List Nat) (en : Nat) : Instr (Fin 3) :=
  .mma .f16 (.imm 0) 0 (.imm descA) none (.imm descB) (.imm idesc64x8) (ms.map .imm) none (.imm en)

/-- A's row 0 holds 1.0 (f16 `0x3C00`) at K = 0, B's column 0 holds 2.0 (`0x4000`) at K = 0, the rest 0: one packed
little-endian number per operand (`Env.mmaReads`). -/
def vs64 : List Val := [.num 0x3C00, .num 0x4000]

/-- D's values MMA-Sim gives (`Mma.outs`) on `vs`. -/
def outs64 (ms : List Nat) (en : Nat) (vs : List Val) : List (Option Nat) :=
  match (envM (mma64 ms en)).mmaOf {} .f16 (.imm 0) 0 (.imm descA) none (.imm descB) (.imm idesc64x8) (ms.map .imm) none
      (.imm en) with
  | some x => match x.arith 103 with
    | some f => x.outs f vs
    | none => []
  | none => []

/-- `n` bytes `b`, and the 32-bit cells `cs` in order, packed little-endian as `Env.mmaReads`' values are. -/
def bytesOf (n b : Nat) : Nat := b * ((2 ^ (8 * n) - 1) / 255)
def cellsOf (cs : List Nat) : Nat := cs.foldr (fun c acc => c + 2 ^ 32 * acc) 0

/-- The step on the values `vs` its unit reads: the unit's `.src` reads, `.acc` reads, writes, and D's total footprint
cells, or none. -/
def mmaStep (ms : List Nat) (en : Nat) (vs : List Val) : Option (Nat × Nat × Nat × Nat) :=
  (Instr.step (envM (mma64 ms en)) {} (met (fun _ => none) vs) .all (mma64 ms en)).map fun (r, _) =>
    ((r.unit.flatten.filter fun | ⟨_, .read .weak (.feed .src) _⟩ => true | _ => false).length,
     (r.unit.flatten.filter fun | ⟨_, .read .weak (.feed .acc) _⟩ => true | _ => false).length,
     (r.unit.flatten.filter fun | ⟨_, .write ..⟩ => true | _ => false).length,
     (r.unit.flatten.foldl (fun n b => match b with | ⟨ds, .write ..⟩ => n + ds.length | _ => n) 0))

/-- The numbers the step writes to D, picking `n`. -/
def mmaWrote (en : Nat) (vs : List Val) (n : Nat) : Option (List Nat) :=
  (Instr.step (envM (mma64 [] en)) {} (met (fun _ => none) vs) (.all n) (mma64 [] en)).map fun (r, _) =>
    r.unit.flatten.filterMap fun | ⟨_, .write _ v⟩ => some v | _ => none

/-- D = A·B (`en` 0): D[0,0] = 1.0 · 2.0 = 2.0 (f32 `0x40000000`, MMA-Sim's), D[0,1] and D[1,0] 0; the unit emits one
`.src` read for A and one for B, no C read, and one write over all 64 × 8 cells. Wrong readings separated: A's row taken
from a column (D[1,0] would be 2.0), C read without `enable-input-d`. -/
theorem mma_d00 : (outs64 [] 0 vs64).take 2 = [some 0x40000000, some 0] ∧ (outs64 [] 0 vs64)[8]? = some (some 0) ∧
    mmaStep [] 0 vs64 = some (2, 0, 1, 512) := by native_decide

/-- With `enable-input-d` D's 512 cells are read in one `.acc` read (S:44111–44118): C's 1.0 (f32 `0x3F800000`) at
D[0,0] gives 3.0 (`0x40400000`); whatever the step picks, it writes the
values MMA-Sim gives. -/
theorem mma_accumulate :
    (outs64 [] 1 (vs64 ++ [.num 0x3F800000])).head? = some (some 0x40400000) ∧
    mmaStep [] 1 (vs64 ++ [.num 0]) = some (2, 1, 1, 512) ∧
    [0, 7].all fun n => mmaWrote 0 vs64 n == some [cellsOf ((outs64 [] 0 vs64).map (·.getD 1))] := by native_decide

/-- The disable-output-lane mask (S:44171–44180): bit 0 of the first word leaves lane 0, D's row 0, unwritten (one write
of 504 cells; when every row is masked, no C read and no D write); bit 1 of the second word, lane 33, row 17 (M = 64's
lanes `32·(r/16) + r mod 16`). Wrong reading separated: the mask indexed by row rather than by lane (row 33). -/
theorem mma_mask :
    (mmaStep [1, 0, 0, 0] 0 vs64).map (·.2.2) = some (1, 504) ∧
    mmaStep [0xFFFF, 0xFFFF, 0xFFFF, 0xFFFF] 1 vs64 = some (2, 0, 0, 0) ∧
    (IDesc.of idesc64x8).map (fun i =>
        ({ toIDesc := i, kind := .f16, aTmem := false, d := 0, a := descA, b := descB, accumulate := false,
           masks := [0, 2, 0, 0] } : Mma).cells.map Prod.fst |>.eraseDups) = some ((List.range 64).filter (· ≠ 17)) := by
      native_decide

/-- Paths without arithmetic have no step (D15): under `kind::f8f6f4`, A E5M2 (code 1) with B E4M3, mixed types no record
measures, and A and B E2M3 (code 3), whose packed layout is not read (`MmaKind.elt`, T1576). Wrong reading separated:
E5M2 refused as before T1576 (A and B E5M2 have arithmetic). -/
theorem mma_unmeasured :
    [(2 ^ 7, true), (3 * 2 ^ 7 + 3 * 2 ^ 10, true), (2 ^ 7 + 2 ^ 10, false)].all fun (t, refused) =>
      (IDesc.of (idesc64x8 + t)).map (fun i =>
        (({ toIDesc := i, kind := .f8f6f4, aTmem := false, d := 0, a := descA, b := descB, accumulate := false,
            masks := [] } : Mma).arith 103).isNone) == some refused := by native_decide

/-! ### Block-scaled MMAs -/

/-- A one-CTA block-scaled instruction descriptor (Tables 52 and 53): M = 128 (bits 27–28), N = 8 (bits 17–22), A's
and B's type code `t` (bits 7–9 and 10–12), the scale factors' type code `sc` (bits 23–24), and the bytes at which
scale_A's and scale_B's factors start in their cells, `ia` (bits 29–30) and `ib` (bits 4–5). -/
def idescMx (t sc ia ib : Nat) : Nat := 2 ^ 27 + 2 ^ 17 + t * (2 ^ 7 + 2 ^ 10) + sc * 2 ^ 23 + ia * 2 ^ 29 + ib * 2 ^ 4

/-- The block-scaled instruction descriptor's forms (`IDesc.scaled`): T1570's `-id12` (scale_A's byte 1, scale_B's 2);
DeepGEMM's four (`deepgemm-fp8-gemm-1d1d.ptx:789`, `:920`, `:1051`, `:1182`: M 256, N 128, UE8M0, bytes 0 to 3);
FlashInfer's (`fi-mm-fp4-cutedsl.ptx:689`: M 256, N 256, E2M1, UE4M3); each of bits 0–3, 6, 13, 14, 25, 26 and 31 set
gives none (reserved, sparsity, negation, `sm_107f`'s fields; D229). Wrong readings separated: the two bytes' fields
swapped (2, 1); bit 3, 26 or 31 not judged. -/
theorem idesc_scaled_forms :
    (IDesc.scaled (idescMx 0 1 1 2)).map (fun (i, c, a, b) => (i.m, i.n, c, a, b)) = some (128, 8, 1, 1, 2) ∧
    [0x10A00000, 0x30A00010, 0x50A00020, 0x70A00030].map (fun v => (IDesc.scaled v).map fun (i, c, a, b) =>
      (i.m, i.n, c, a, b)) = [0, 1, 2, 3].map (fun j => some (256, 128, 1, j, j)) ∧
    (IDesc.scaled 0x10400480).map (fun (i, c, a, b) => (i.m, i.n, c, a, b)) = some (256, 256, 0, 0, 0) ∧
    (IDesc.scaled 0x10400480).map (fun (i, _) => (i.atype, i.btype)) = some (1, 1) ∧
    [0, 1, 2, 3, 6, 13, 14, 25, 26, 31].all (fun b => (IDesc.scaled (idescMx 0 1 0 0 + 2 ^ b)).isNone) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- A one-CTA block-scaled MMA of kind `k` on `idescMx t sc ia ib`: D at column 0, scale_A at column 256 and scale_B
at 260, A and B through `descA` and `descB`. -/
def mxMma (k : MmaKind) (t sc ia ib : Nat) : Option Mma :=
  (IDesc.scaled (idescMx t sc ia ib)).map fun (i, c, a, b) =>
    { toIDesc := i, kind := k, aTmem := false, d := 0, a := descA, b := descB, accumulate := false, masks := [],
      scales := some ⟨256, 260, c, a, b⟩ }

/-- D's values (`Mma.outs`) of `x` under the B300's arithmetic from the values `vs` read; none where it has none. -/
def mxOuts (x : Option Mma) (vs : List Val) : Option (List (Option Nat)) := do
  let x ← x
  let f ← x.arith 103
  pure (x.outs f vs)

/-- A `.kind::mxf8f6f4` MMA's scale factors, scale_A's from byte 1 and scale_B's from byte 2 (T1570's `-id12`): A and B
all 1.0 (E4M3 `0x38`), every scale_A cell `0x8281807F` (byte 1 is 2^1), and scale_B's cells for sub-partition `p` with
byte 2 `0x7F + p` (2^p), so D's row `r` is 32 · 2 · 2^(r/32): 64, 128, 256 and 512 at rows 0, 32, 64 and 127. Wrong
readings separated: the two bytes' fields swapped (128 in every row); scale_B indexed by its column alone (64 in every
row). -/
theorem mma_scaled_ids :
    (mxOuts (mxMma .mxf8f6f4 0 1 1 2) [.num (bytesOf 4096 0x38), .num (bytesOf 256 0x38),
      .num (cellsOf (List.replicate 128 0x8281807F)),
      .num (cellsOf ((List.range 32).map fun i => 0x7F7F7F7F + i / 8 * 2 ^ 16))]).map
      (fun os => [0, 7, 256, 263, 512, 1023].map (os[·]?)) =
    some ([0x42800000, 0x42800000, 0x43000000, 0x43000000, 0x43800000, 0x44000000].map fun v => some (some v)) := by
  native_decide

/-- A `.kind::mxf8f6f4` MMA of A E2M1 (type code 5) by B E4M3 (S:42788–42807; T1576's packing, T1760's arithmetic): A's
128 rows are read 16 bytes each, the first 8 of each 16-byte chunk (row 0's at 0 and 128), no padding byte, and B's 8
columns whole. A's row 0 is 1, 2 and, at element 16, 4 (codes 2, 4, 6), B's column 0 is 1, 3 and, at 16, 0.5: D[0,0] is
1 + 6 + 2 = 9. Wrong readings separated: the halves of a byte swapped (3 + 2 + 0), the padding read (4096 bytes), the
elements dense past the first 16 (A's element 16 read from the padding), A's width taken for B. With B E2M1 too, its
columns are read so, and D[0,0] is 1 · 1 + 2 · 2 + 4 · 2 = 13 at B's 1, 2 and, at element 16, 2: the kind's width taken for
B reads its padding (256 bytes) or its elements two at a time. -/
theorem mma_e2m1_packed :
    let x := (IDesc.scaled (idescMx 0 1 0 0 + 5 * 2 ^ 7)).map fun (i, c, a, b) =>
      ({ toIDesc := i, kind := .mxf8f6f4, aTmem := false, d := 0, a := descA, b := descB, accumulate := false,
         masks := [], scales := some ⟨256, 260, c, a, b⟩ } : Mma)
    let fps := (x.bind ((envM .exit).mmaReads ·)).map (·.map (·.1))
    (fps.map (·.map (·.length))) = some [2048, 256, 128, 32] ∧
    (fps.bind (·[0]?)).map (fun a => (a.take 16, a.any (8 ≤ · % 16))) =
      some ([0, 1, 2, 3, 4, 5, 6, 7, 128, 129, 130, 131, 132, 133, 134, 135], false) ∧
    (mxOuts x [.num (0x42 + 6 * 2 ^ 64), .num (0x4438 + 0x30 * 2 ^ 128),
      .num (cellsOf (List.replicate 128 0x7F7F7F7F)), .num (cellsOf (List.replicate 32 0x7F7F7F7F))]).map (·.take 2) =
      some [some 0x41100000, some 0] ∧
    let y := mxMma .mxf8f6f4 5 1 0 0
    ((y.bind ((envM .exit).mmaReads ·)).map (·.map (·.1.length))) = some [2048, 128, 128, 32] ∧
    (mxOuts y [.num (0x42 + 6 * 2 ^ 64), .num (0x42 + 4 * 2 ^ 64),
      .num (cellsOf (List.replicate 128 0x7F7F7F7F)), .num (cellsOf (List.replicate 32 0x7F7F7F7F))]).map (·.take 2) =
      some [some 0x41500000, some 0] := by
  native_decide

/-- A `.kind::mxf4nvf4.block16` MMA's four factors per row, block `q`'s from byte `q` (T1570's 4X campaign): A's rows
1.0 (E2M1 `2`) in K's first 16 elements and 0 beyond, B all 1.0, scale_A's cells with bytes 1, 2, 4 and 8 (UE4M3
`0x38`, `0x40`, `0x48`, `0x50`) and scale_B's all 1.0, so every element of D is 16, the first block's. Under type code
2 (UE5M3, which no record measures) the MMA has no arithmetic. Wrong readings separated: the blocks read from the top
byte down (128); the two type codes swapped (code 0's factors read as UE8M0). -/
theorem mma_scaled_blocks :
    (mxOuts (mxMma .mxf4nvf4 1 0 0 0) [.num (0x2222222222222222 * ((2 ^ 32768 - 1) / (2 ^ 256 - 1))),
      .num (2 * ((2 ^ 2048 - 1) / 15)), .num (cellsOf (List.replicate 128 0x50484038)),
      .num (cellsOf (List.replicate 32 0x38383838))]).map
      (fun os => os.length == 1024 && os.all (· == some 0x41800000)) = some true ∧
    (mxMma .mxf4nvf4 1 2 0 0).map (fun x => (x.arith 103).isNone) = some true := by
  native_decide

/-- A `.kind::tf32` MMA (T1620), A's and B's type code 2 (bits 7–9 and 10–12, Table 51) and every element 1.0
(`0x3F800000`), so each element of D is K = 8. Under code 0 (f16's) the kind has no arithmetic, and a transposed A or B
(bit 15 or 16) is no form (`Mma.ok`, S:42588–42590). Wrong readings separated: `.tf32` at code 0 (D 0 here, an
arithmetic there); 16-bit elements (K = 16); either transpose taken. -/
theorem mma_tf32 :
    let x := fun t => (IDesc.of (idesc64x8 + t)).map fun i =>
      ({ toIDesc := i, kind := .tf32, aTmem := false, d := 0, a := descA, b := descB, accumulate := false,
         masks := [] } : Mma)
    let tf := 2 * 2 ^ 7 + 2 * 2 ^ 10
    (mxOuts (x tf) [.num (cellsOf (List.replicate 512 0x3F800000)), .num (cellsOf (List.replicate 64 0x3F800000))]).map
      (fun os => os.length == 512 && os.all (· == some 0x41000000)) = some true ∧
    (x 0).map (fun x => (x.arith 103).isNone) = some true ∧ (x tf).map (·.ok) = some true ∧
    [2 ^ 15, 2 ^ 16].all (fun t => (x (tf + t)).map (·.ok) == some false) := by
  native_decide

private def tf32F (a d n : Nat) : Instr (Fin 3) :=
  .mma .tf32 (.imm d) 0 (.imm a) (some 0) (.imm descB) (.imm (0x04000910 + n / 8 * 2 ^ 17))
    (List.replicate 4 (.imm 0)) none (.imm 0)

/-- Layout F (S:42879–42891, S:42949–42952, T1620). Check both footprints in full. Reading the unused
half of each warp or packing rows at consecutive lanes fails. Only row 16 and the last column have
nonzero elements, both at K index 7. Indexing the packed A by physical lane gives zero there. -/
theorem mma_tf32_layout_f : ([(0,32), (0,24), (16,24)].all fun (lane,n) => Id.run do
    let base := lane * 2 ^ 16
    let i := tf32F (base + 504) base n
    let a := 0x3f801001 * 2 ^ (32 * (8 * 16 + 7))
    let b := 0x40000000 * 2 ^ (32 * (8 * n - 1))
    let some (r, _) := Instr.step (envM i) {} (met (fun _ => none) [.num a, .num b]) .all i | return false
    let [⟨af, .read .weak (.feed .tmem) _⟩, _, ⟨df, .write .weak v⟩] := r.unit.flatten | return false
    let footprint (col width : Nat) := [0,32,64,96].flatMap fun w =>
      (List.range 16).flatMap fun l => (List.range width).map fun j => cellAt (base + (w + l) * 2 ^ 16 + col + j)
    return af == footprint 504 8 && df == footprint 0 n && v == 0x40000000 * 2 ^ (32 * (17 * n - 1))) = true := by
  native_decide

/-- A and D must use the same half. A also needs all eight columns (S:42949–42952, S:38618–38641).
Neither M64 f16 nor paired M128 TF32 gains an A in Tensor Memory (D229). -/
theorem mma_tf32_outside_f :
    let x : Mma := { toIDesc := ⟨1, 2, 2, false, false, 32, 128, false⟩, kind := .tf32, aTmem := true,
                     d := 0, a := 504, b := descB, accumulate := false, masks := [] }
    x.ok 1 = true ∧ x.ok 2 = false ∧
    ([tf32F 0 0x100000 24, tf32F 0x100000 0 24, tf32F 0x80000 0x80000 24, tf32F 505 0 24,
      .mma .f16 (.imm 0) 0 (.imm 504) (some 0) (.imm descB) (.imm idesc64x8) [] none (.imm 0)].all
      fun i => (Instr.step (envM i) {} .all .all i).isNone) = true := by native_decide

/-- A `.kind::i8` MMA into `.s32` (D type 2, bits 4–5), on `sm_100a` (arch 100) and unmeasured (D15): A's and B's
type codes 1 (`.s8`) or 0 (`.u8`) (bits 7–9 and 10–12, Table 51), saturation from bit 3, and C in every cell (`en` 1).
32 products of −128 · −128 beside C = 2^31 − 1 limit to it with bit 3 and wrap without; A's `0xff` is 255 under `.u8`
(beside C = −2^31, limited) and −1 under `.s8`. On the B300 (103), into `.f32` (D type 1), and a floating-point kind
with bit 3, the MMA has no arithmetic. N steps by 8 to 32 on one CTA, then by 16, and by 32 paired (Table 48,
S:38700–39092; `Mma.ok`). Wrong readings separated: bit 3 ignored; the codes swapped; i8 run on the B300; N = 40 read
as `.kind::f8f6f4`'s; a paired N = 16 read with the one-CTA step. -/
theorem mma_i8 :
    let x := fun (k : MmaKind) (t : Nat) => (IDesc.of (idesc64x8 + t)).map fun i =>
      ({ toIDesc := i, kind := k, aTmem := false, d := 0, a := descA, b := descB, accumulate := true,
         masks := [] } : Mma)
    let run := fun (t a b c : Nat) => show Option (List (Option Nat)) from do
      let x ← x .i8 (16 + t)
      let f ← x.arith 100
      pure (x.outs f [.num (bytesOf 2048 a), .num (bytesOf 256 b), .num (cellsOf (List.replicate 512 c))])
    let ss := 2 ^ 7 + 2 ^ 10
    let sized := fun (k : MmaKind) (m n : Nat) =>
      ({ toIDesc := ⟨2, 1, 1, false, false, n, m, false⟩, kind := k, aTmem := false, d := 0, a := descA, b := descB,
         accumulate := false, masks := [] } : Mma)
    [(ss + 8, 0x80, 0x80, 0x7fffffff, 0x7fffffff), (ss, 0x80, 0x80, 0x7fffffff, 0x8007ffff),
      (2 ^ 10 + 8, 0xff, 0x80, 0x80000000, 0x80000000), (ss, 0xff, 0x80, 0, 0x1000)].all
      (fun (t, a, b, c, d) => (run t a b c).map (fun os => os.length == 512 && os.all (· == some d)) == some true) ∧
    [(x .i8 (16 + ss), 103), (x .i8 ss, 100), (x .f16 8, 103)].all (fun (y, arch) => y.map (fun z => (z.arith arch).isNone) == some true) ∧
    [24, 32, 48, 256].all (fun n => (sized .i8 64 n).ok) ∧ [40, 264].all (fun n => !(sized .i8 128 n).ok) ∧
    (sized .f8f6f4 128 40).ok ∧ [32, 64, 256].all (fun n => (sized .i8 256 n).ok 2) ∧
    [16, 48].all (fun n => !(sized .i8 256 n).ok 2) ∧
    (sized .f8f6f4 256 48).ok 2 = true := by
  native_decide

/-- A `.kind::mxf4` MMA (`.block32`, UE8M0, T1621): A and B all 1.0 (E2M1 `2`), each row's two factors 2 and 1
(UE8M0 `0x80` and `0x7F` from byte 0) and scale_B's all 1, so each element of D is 32 · 2 + 32 = 96. Under type code 0
(UE4M3, `sm_107f`'s at a block of 32, S:43405–43406) the MMA has no arithmetic. Wrong readings separated: blocks of 16
(80); code 0 read as UE8M0. -/
theorem mma_mxf4 :
    (mxOuts (mxMma .mxf4 1 1 0 0) [.num (2 * ((2 ^ 32768 - 1) / 15)), .num (2 * ((2 ^ 2048 - 1) / 15)),
      .num (cellsOf (List.replicate 128 0x7F7F7F80)), .num (cellsOf (List.replicate 32 0x7F7F7F7F))]).map
      (fun os => os.length == 1024 && os.all (· == some 0x42C00000)) = some true ∧
    (mxMma .mxf4 1 0 0 0).map (fun x => (x.arith 103).isNone) = some true := by
  native_decide

/-- A factor's first byte is a multiple of the factors a row takes, so that they lie in its cell ("The SFA_ID value
must be 0", S:43454; S:43571): any of 0–3 under `.kind::mxf8f6f4` (one factor), only 0 for scale_A and scale_B under
`.kind::mxf4nvf4.block16` (four). Wrong reading separated: the byte unchecked, byte 2's last two factors read past the
cell as zero. -/
theorem mma_scaled_id_forms :
    ([(0, 0), (3, 3), (1, 2)].all fun (a, b) => (mxMma .mxf8f6f4 0 1 a b).map (·.ok) == some true) &&
    (mxMma .mxf4nvf4 1 0 0 0).map (·.ok) == some true &&
    ([(1, 0), (2, 0), (3, 0), (0, 1), (0, 2)].all fun (a, b) => (mxMma .mxf4nvf4 1 0 a b).map (·.ok) == some false) := by
  decide

/-- `tcgen05.cp.cta_group::1.128x256b [0], descA`: one shared read of 4096 bytes through the descriptor, then one copy
into 1024 Tensor Memory cells, row `r`'s word `j` from byte `16r + ...` to lane `r`, column `j`: word (1, 0) at bytes
32..35 of the footprint holds addresses `[16, 17, 18, 19]` (rows 16 bytes apart in a core matrix) and maps to cell 8 at
lane 1, column 0. Wrong readings separated: words along the lane (word 1 to lane 1), rows as consecutive 32-byte runs
(byte 32). -/
theorem cp_words : (Instr.step (envM (.tcCp .s128x256b (.imm 0) 0 (.imm descA))) {} .all .all
    (.tcCp .s128x256b (.imm 0) 0 (.imm descA))).map (fun (r, _) => match r.unit.flatten with
      | [⟨ls, .read .weak (.feed .src) (.num 0)⟩, ⟨cs, .copy 0⟩] =>
        some (ls.length, (ls.drop 32).take 4, cs.length, cs[8]?)
      | _ => none) =
    some (some (4096, [16, 17, 18, 19], 1024, some (cellAt (2 ^ 16)))) := by native_decide

/-- A copy's units (`Instr.tcCp` of shape `sh`), each as its read's byte count, its copy's cell count, its copy's first
cell and the cell of row 1's word 0. -/
def cpUnits (sh : CpShape) : Option (List (Nat × Nat × Option Nat × Option Nat)) :=
  (Instr.step (envM (.tcCp sh (.imm 0) 0 (.imm descA))) {} .all .all (.tcCp sh (.imm 0) 0 (.imm descA))).bind fun (r, _) =>
    r.unit.mapM fun u => match u with
      | [⟨ls, .read .weak (.feed .src) _⟩, ⟨cs, .copy 0⟩] => some (ls.length, cs.length, cs[0]?, cs[sh.cols]?)
      | _ => none

/-- `tcgen05.cp.cta_group::1.32x128b.warpx4 [0], descA` (S:42281, S:42291–42292, S:41649–41670): four units, one per warp's 32
lanes, each reading the 32 rows of four words (512 bytes) and copying them to 128 cells, row 1's word 0 to lane
`32·w + 1`, column 0. `.128x128b`: one unit, 128 rows of four words (2048 bytes) to 512
cells, row 1's word 0 at lane 1. Wrong readings separated: `.warpx4` copying to lanes 0–31 alone (one unit), or each row
to four consecutive lanes (row 1 at lane 4); `.32x128b` reading 128 rows. -/
theorem cp_shapes :
    cpUnits .s32x128b = some ((List.range 4).map fun w =>
      (512, 128, some (cellAt (2 ^ 16 * (32 * w))), some (cellAt (2 ^ 16 * (32 * w + 1))))) ∧
    cpUnits .s128x128b = some [(2048, 512, some (cellAt 0), some (cellAt (2 ^ 16)))] := by
  constructor <;> native_decide

/-- `tcgen05.cp.cta_group::1.4x256b [0], descA`: one unit, 4 rows of eight words (128 bytes) to 32 cells, row 1 at lane
32, warp 1's first (not lane 1). `.64x128b`: two units, each 64 rows of four words (1024 bytes) to 256 cells, the
first's row 1 at lane 1; the second's row 0 at lane 64 under `.warpx2::02_13` (rows 0–31 in warps 0 and 2) and at lane
32 under `.warpx2::01_23` (rows 0–31 in warps 0 and 1). As the B300 placed them (T1661; `CpShape.lane`). The
`.4x256b` issue says that its pipelined pair asks no common address (S:41185; `pipe_copy`), the others that it does.
Rows 0, 31, 32 and 63 of each `.64x128b` copy: `.warpx2::01_23`'s second half at lanes 64–127 (not 32–63 again). -/
theorem cp_shapes_more :
    cpUnits .s4x256b = some [(128, 32, some (cellAt 0), some (cellAt (2 ^ 16 * 32)))] ∧
    ([CpShape.s4x256b, .s128x256b, .s128x128b, .s64x128b0213, .s64x128b0123, .s32x128b].map fun sh =>
      (Instr.step (envM (.tcCp sh (.imm 0) 0 (.imm descA))) {} .all .all (.tcCp sh (.imm 0) 0 (.imm descA))).map (·.1.own)) =
      ([(false, 1), (true, 1), (true, 1), (true, 2), (true, 2), (true, 4)].map fun (b, n) =>
        some [List.replicate n (.issue (.tcCp b))]) ∧
    [CpShape.s64x128b0213, .s64x128b0123].map (fun sh => [0, 1].map fun c => [0, 31, 32, 63].map (sh.lane c)) =
      [[[0, 31, 32, 63], [64, 95, 96, 127]], [[0, 31, 64, 95], [32, 63, 96, 127]]] ∧
    cpUnits .s64x128b0213 = some [(1024, 256, some (cellAt 0), some (cellAt (2 ^ 16))),
      (1024, 256, some (cellAt (2 ^ 16 * 64)), some (cellAt (2 ^ 16 * 65)))] ∧
    cpUnits .s64x128b0123 = some [(1024, 256, some (cellAt 0), some (cellAt (2 ^ 16))),
      (1024, 256, some (cellAt (2 ^ 16 * 32)), some (cellAt (2 ^ 16 * 33)))] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-! ## PTX's pipelined pairs (`Exec.pipes`, `Exec.Pipe`) -/

/-- Two `tcgen05` operations of one thread, the first issued as `a` (record 0) with access `x`, the second as `b`
(record 1, thread `t`) with access `y`, at Tensor Memory cells 0 to 2; the checker's `pipe` decides `Exec.Pipe` on
them (events 3 and 5). -/
def pipePair (a b : AsyncOp) (x y : Access Nat Nat .unit) (t : Nat := 0) : Check.Layout :=
  { locs := 3, tmem := [0, 1, 2], answer := fun _ => none,
    evs := #[.init 0 (.num 0), .init 1 (.num 0), .own 0 0 0 (.issue a), .unit 2 x, .own t 1 0 (.issue b), .unit 4 y] }

/-- Whether the first operation's access is pipelined before the second's. -/
def piped (a b : AsyncOp) (x y : Access Nat Nat .unit) (t : Nat := 0) : Bool := (pipePair a b x y t).prog.pipe 3 5

/-- A copy of any shape has a step where its column, address and offset together, is a multiple of 4, and nowhere else
(D-CPC; T1731). Wrong readings separated: any column; a multiple of the row's words (`.128x256b` and `.4x256b` at 8
alone); of 2; the address without its offset (2 with offset 2, 0 with offset 2). -/
theorem cp_columns : ([CpShape.s4x256b, .s128x256b, .s128x128b, .s64x128b0213, .s64x128b0123, .s32x128b].all fun sh =>
    ((List.range 9).map (·, 0) ++ [(2, 2), (0, 2)]).all fun (d, o) => (Instr.step (envM (.tcCp sh (.imm d) o (.imm descA)))
      {} .all .all (.tcCp sh (.imm d) o (.imm descA))).isSome == ((d + o) % 4 == 0)) := by
  native_decide

/-- An M128 N16 MMA's issue with D at `d`. -/
def m128 (d : Nat) : AsyncOp := .mma d (128, 16)
def aRd : Access Nat Nat .unit := ⟨[0], .read .weak (.feed .tmem) (.num 0)⟩
def shRd : Access Nat Nat .unit := ⟨[0], .read .weak (.feed .src) (.num 0)⟩
def cRd : Access Nat Nat .unit := ⟨[0], .read .weak (.feed .acc) (.num 0)⟩
def dWr : Access Nat Nat .unit := ⟨[0], .write .weak 7⟩

/-- An MMA's Tensor Memory A read (`AsyncOperand.tmem`) before a later MMA's D write, whatever their accumulators (S:41171,
no premise); the other way round no pair (T934: a later A read reads the old value,
`pipe-mma-d-write-then-later-mma-tmem-a-read-reorders`), and an MMA's shared-memory read (`AsyncOperand.src`) is in no pair
(S:41411–41413). Wrong readings separated: a premise of equal accumulators; a D → A pair; shared A or B reads paired
under `tmem`. -/
theorem pipe_a_then_d : piped (m128 64) (m128 0) aRd dWr = true ∧
    piped (m128 0) (m128 64) dWr aRd = false ∧
    piped (m128 64) (m128 0) shRd dWr = false := by decide

/-- D writes and C reads pair only at the same accumulator address and shape, D's M × N (S:41177–41181), even when
`disable-output-lane` masks give them different footprints (no `SameFp` or `Overlap` premise on this pair): an accumulating
chain at one address pairs both ways, varying masks included; the same first cell at M64 and M128 (`first_head_same_cell_does_not_show_same_accumulator_shape`; T951 open), overlapping accumulators at other addresses
([16] and [32] N32, T935's) and another N at the same address do not. Another K at the same address and N issues the
same (`AsyncOp.mma` carries no K; T942: `kind::f16` and `kind::f8f6f4` there kept issue order). Wrong readings separated:
per-cell footprints or footprint overlap as the premise; the address alone. -/
theorem pipe_accumulator : piped (m128 0) (m128 0) dWr dWr = true ∧ piped (m128 0) (m128 0) dWr cRd = true ∧
    piped (m128 0) (m128 0) cRd dWr = true ∧
    piped (m128 0) (m128 0) (⟨[0], .write .weak 7⟩) (⟨[1], .write .weak 8⟩) = true ∧
    piped (.mma 0 (64, 16)) (m128 0) dWr dWr = false ∧
    piped (.mma 16 (128, 32)) (.mma 32 (128, 32)) dWr dWr = false ∧
    piped (m128 0) (.mma 0 (128, 32)) dWr cRd = false := by decide

/-- D-C4: the same two MMAs at one accumulator, the second issued by another lane of the warp (thread 1), are no
pipelined pair, where PTX pipelines a pair "from the same warp" (S:41165–41168, S:41179–41181), across threads of the
warp ordered by synchronization (S:41258–41259), so their D writes are unordered here and race (`Race`); in one thread
they pair (`pipe_accumulator`). Wrong reading separated: pipelining by warp. -/
theorem pipe_accumulator_other_lane : piped (m128 0) (m128 0) dWr dWr 1 = false := by decide

/-- A copy's write before a later MMA's A or metadata read where the read takes a cell the copy writes ("same N and
address", S:41183), its first cell or not (a copy of cell 1 or of cells 0 and 1, a read of cell 1, of both, or of 2 and 1; T1730); a
copy and a read of different cells are no pair, though a `.4x256b` copy pairs with any (S:41185, "same N"). An MMA's A
read precedes a later copy's write with no premise (S:41173). Wrong readings separated: the two footprints' first cells
compared, or one's first cell in the other; the footprints equal, or one inside the other; no premise; `.4x256b` under the address premise. -/
theorem pipe_copy : (let cp (fp : List Nat) : Access Nat Nat .unit := ⟨fp, .copy 0⟩
    let rd (fp : List Nat) : Access Nat Nat .unit := ⟨fp, .read .weak (.feed .tmem) (.num 0)⟩
    ([([0], [0]), ([1], [0, 1]), ([0, 1], [1]), ([0, 1], [2, 1])].all fun (w, r) => piped (.tcCp true) (m128 64) (cp w) (rd r)) ∧
    piped (.tcCp true) (m128 64) (cp [0]) (rd [1]) = false ∧
    piped (.tcCp false) (m128 64) (cp [0]) (rd [1]) = true ∧
    piped (m128 64) (.tcCp true) (rd [0]) (cp [1]) = true) := by decide

/-- Which copies meet a block-scaled MMA's scale factors on the steps: an MMA of N = 256 with scale_A at column 256 and
scale_B, eight columns, at 264, against `.32x128b.warpx4` copies to columns 256, 260, 264, 268 and 272, each as whether
every unit writes a cell of scale_A's read and of scale_B's. The copy to 268, FlashInfer's second for a scale_B, meets it
off its address; the copies to 260 and 272 meet neither. Wrong readings separated: the copy's address among the operands'
(268 none); a copy of any address before the MMA. -/
theorem scale_copies_meet :
    ((mxMma .mxf8f6f4 0 1 0 0).bind fun x => do
      let rs ← (envM (mma64 [] 0)).mmaReads { x with n := 256, scales := x.scales.map ({ · with b := 264 }) }
      [256, 260, 264, 268, 272].mapM fun d => do
        let i : Instr (Fin 3) := .tcCp .s32x128b (.imm d) 0 (.imm descA)
        let (r, _) ← Instr.step (envM i) {} .all .all i
        pure (((rs.filter (·.2 == .tmem)).map fun (fp, _) =>
          r.unit.all fun u => u.any fun a => (a.op matches .copy _) && a.fp.any fp.contains))) =
      some [[true, false], [false, false], [false, true], [false, true], [false, false]] := by native_decide

/-- `tcgen05.st` before `ld` or `st`, `ld` before `st`, no premise (S:41191–41195); within one thread (D-C4: another
thread of the warp, here 16, is no pair, `first_head_pipe_requires_same_tmem_lane_issuer`). -/
theorem pipe_ld_st : piped .tcSt .tcLd (⟨[0], .write .weak 7⟩) (⟨[0], .read .weak (.feed .tmem) (.num 7)⟩) = true ∧
    piped .tcLd .tcSt (⟨[0], .read .weak (.feed .tmem) (.num 7)⟩) (⟨[0], .write .weak 7⟩) = true ∧
    piped .tcSt .tcLd (⟨[0], .write .weak 7⟩) (⟨[0], .read .weak (.feed .tmem) (.num 7)⟩) 16 = false := by decide

/-- The model's relation itself (`Exec.Pipe`): a copy of cell 1 precedes a later MMA's A read of cells 0 and 1, its
address not the operand's. -/
theorem pipe_copy_shift_model :
    (pipePair (.tcCp true) (m128 64) (⟨[1], .copy 0⟩) ⟨[0, 1], .read .weak (.feed .tmem) (.num 0)⟩).exec.Pipe 3 5 :=
  ⟨2, 4, .tcCp true, m128 64, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨0, 0, 1, 0, 0, _, _, rfl, rfl, .inl (show (0 : Nat) < 1 by decide)⟩, by decide,
    fun _ => ⟨1, List.mem_singleton.2 rfl, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)⟩⟩

/-- And a copy and a later MMA's A read of another cell are no pair. -/
theorem pipe_copy_apart_model : ¬(pipePair (.tcCp true) (m128 64) (⟨[1], .copy 0⟩) aRd).exec.Pipe 3 5 := by
  rintro ⟨i, j, a, b, ⟨hu, hi⟩, -, -, -, hp⟩
  have e3 : (pipePair (.tcCp true) (m128 64) (⟨[1], .copy 0⟩) aRd).exec.ev 3 = .unit 2 ⟨[1], .copy 0⟩ := rfl
  have e2 : (pipePair (.tcCp true) (m128 64) (⟨[1], .copy 0⟩) aRd).exec.ev 2 = .own 0 0 0 (.issue (.tcCp true)) := rfl
  have e5 : (pipePair (.tcCp true) (m128 64) (⟨[1], .copy 0⟩) aRd).exec.ev 5 = .unit 4 aRd := rfl
  simp only [Exec.issueOf, e3, Option.some.injEq] at hu
  subst hu
  simp only [Exec.asyncOp, e2, Option.some.injEq] at hi
  obtain ⟨l, h, h'⟩ := hp hi.symm
  rw [Exec.In, Exec.fp] at h h'
  rw [e3] at h
  rw [e5] at h'
  cases List.mem_singleton.1 h
  cases List.mem_singleton.1 h'

/-! ## The MMA's operands and its accumulator -/

/-- A Tensor Memory address is 32 bits (S:38627–38641, S:44150–44152): D at 8 with offset −8 (`2^32 − 8`, as the
front end decodes `[%r+-8]`) is 0, and so is A in Tensor Memory at 8 with offset −8; a descriptor A is unchanged.
Wrong reading separated: A's sum modulo `2^64` (a check's: `2^32`). -/
theorem mma_addr_wraps :
    let x := (envM (mma64 [] 0)).mmaOf {} .f16 (.imm 8) (2 ^ 32 - 8) (.imm 8) (some (2 ^ 32 - 8)) (.imm descB)
      (.imm idesc64x8) [] none (.imm 0)
    let y := (envM (mma64 [] 0)).mmaOf {} .f16 (.imm 8) 0 (.imm descA) none (.imm descB) (.imm idesc64x8) [] none (.imm 0)
    (x.map fun x => (x.d, x.a), y.map (·.a)) = (some (0, 0), some descA) := by decide

/-- An MMA unit (its issue event 1) reading its accumulator cell (event 2) and writing D there (event 3). -/
def selfFeed : Check.Layout :=
  { locs := 1, tmem := [0], answer := fun _ => none,
    evs := #[.init 0 (.num 0), .own 0 0 0 (.issue (m128 0)), .unit 1 ⟨[0], .read .weak (.feed .acc) (.num 0x3F800000)⟩,
      .unit 1 ⟨[0], .write .weak 0x3F800000⟩] }

/-- An MMA's D write depends on its unit's reads (`Exec.Dep`, D = A·B + D, S:44111–44118), so its C read of its own D
write is thin air (S:7474–7477, `NoThinAir`: `model_admits_accumulator_feedback` admitted it), while
reading the cell's earlier value is not. Wrong reading separated: `Dep` (a copy's source and reads-from
only). -/
theorem mma_no_self_feed :
    Check.Real.ntaB selfFeed.prog ⟨#[[], [], [3], []], #[[0, 3]], []⟩ selfFeed.prog.tabs = false ∧
    Check.Real.ntaB selfFeed.prog ⟨#[[], [], [0], []], #[[0, 3]], []⟩ selfFeed.prog.tabs = true := by decide +kernel

/-- A `cp.async` (issue 2) reading X (location 0, event 3) and zero-filling Z (location 1, event 4), and a bulk copy
(issue 5) reading Z (event 6) into X (event 7) (scrutiny, `ProbeZeroFill`). -/
def zeroFill : Check.Layout :=
  { locs := 2, shared := [1], answer := fun _ => none,
    evs := #[.init 0 (.num 5), .init 1 (.num 7), .own 0 0 0 (.issue .cpAsync), .unit 2 ⟨[0], .read .weak (.feed .src) (.num 0)⟩,
      .unit 2 ⟨[1], .write .weak 0⟩, .own 1 0 0 (.issue .bulkGroup), .unit 5 ⟨[1], .read .weak (.feed .src) (.num 0)⟩, .unit 5 ⟨[0], .copy 6⟩] }

/-- A `cp.async`'s loads and stores "are ordered with respect to each other" (S:7234–7235), its zero fill among its
stores, so its read reading the copy of the fill (4 → 6 → 7 → 3) is thin air. Wrong reading separated: only a copy's or
an MMA's write depending on its unit's reads. -/
theorem zero_fill_follows_read : Check.Real.ntaB zeroFill.prog
    ⟨#[[], [], [], [7], [], [], [4], []], #[[0, 7], [1, 4]], []⟩ zeroFill.prog.tabs = false := by decide +kernel

/-- The model's relations themselves (`Exec.Pipe`, `Exec.NoThinAir`, `Exec.Dep`), where the theorems above decide the
checker's: two MMAs' D writes at one accumulator are a pipelined pair; the MMA reading its own D write as C is thin
air; `cp.async`'s zero fill depends on what it read. -/
theorem pipe_accumulator_model : (pipePair (m128 0) (m128 0) dWr dWr).exec.Pipe 3 5 :=
  ⟨2, 4, m128 0, m128 0, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨0, 0, 1, 0, 0, _, _, rfl, rfl, .inl (show (0 : Nat) < 1 by decide)⟩, by decide, nofun⟩

theorem mma_self_feed_model :
    ¬({ selfFeed.exec with rf := fun w l r => w = 3 ∧ l = 0 ∧ r = 2 } : Exec Check.NatIds Nat).NoThinAir := fun h =>
  h 3 (.tail (.single (.inr (.inr ⟨0, rfl, rfl, rfl⟩))) (.inr (.inl ⟨⟨1, rfl, rfl⟩, by decide, by decide⟩)))

theorem zero_fill_model : zeroFill.exec.Dep 3 4 := .inl ⟨⟨2, rfl, rfl⟩, by decide, by decide⟩

/-! ## A Tensor Memory address's displacement

`[t+k]`'s `k` is a constant byte offset, signed 32-bit (S:5588–5595, `Front.disp`), the same check as `[r+k]`'s and
`[x+k]`'s: within the range it is the 32-bit pattern the step adds to `t` (`Front.tmemOf`); outside it the decode
refuses by name, where it had wrapped it into the range. -/

/-- One thread loading Tensor Memory at `[%r0+k]`, `k` as written. -/
def tmemLd (k : String) : String :=
  s!"expect unseen\nthread 0 0\n  mov.u32 %r0, 0;\n  tcgen05.ld.sync.aligned.32x32b.x1.b32 \{%r1}, [%r0+{k}];\n"

/-- The decoded load's offset, or the decode's message. -/
def tmemOff (k : String) : Except String (Option Nat) := do
  let d := (← Front.readLitmus (tmemLd k)).d
  pure (d.threads.head?.bind fun th => th.env.code.findSome? fun | (_, .tcLd _ _ _ _ o _) => some o | _ => none)

/-- Within the range: the offset itself, up to `2^31 - 1`. -/
theorem tmem_disp_in_range :
    (tmemOff "4").toOption = some (some 4) ∧ (tmemOff "2147483647").toOption = some (some (2 ^ 31 - 1)) := by
  native_decide

/-- Past it, refused by name (it had wrapped to `0` and to `-2^31`). -/
theorem tmem_disp_refused :
    (match tmemOff "4294967296", tmemOff "2147483648" with
      | .error a, .error b => [a, b].all ("refused: an address offset outside the signed 32-bit range".isPrefixOf ·)
      | _, _ => false) = true := by
  native_decide

#print axioms Lachesis.Tmem.tmem_disp_in_range
#print axioms Lachesis.Tmem.tmem_disp_refused

/-! ## Location width (`Space.bits`) and whole-operand `tcgen05` events -/

/-- An MMA unit (issue 2) writing D's first two 32-bit Tensor Memory cells `[0, 1]` as one event (`D[0,0] = 2.0 =
0x40000000`, `D[0,1] = 4.0 = 0x40800000`), and a `tcgen05.ld` unit (issue 4) reading cell `1`, part of D (`S:38618–38619`,
`S:41878–41918`). -/
def mmaLdLayout (v : Nat) : Check.Layout :=
  { locs := 2, tmem := [0, 1], answer := fun _ => none,
    evs := #[.init 0 (.num 0), .init 1 (.num 0),
      .own 0 0 0 (.issue (m128 0)), .unit 2 ⟨[0, 1], .write .weak (0x40000000 + 2 ^ 32 * 0x40800000)⟩,
      .own 0 0 1 (.issue .tcLd), .unit 4 ⟨[1], .read .weak (.feed .tmem) (.num v)⟩] }

/-- The execution of `mmaLdLayout v` in which `tcgen05.ld` reads cell `1` from the MMA's D write (event 3). -/
def mmaLdExec (v : Nat) : Exec Check.NatIds Nat :=
  { (mmaLdLayout v).exec with rf := fun w l r => w = 3 ∧ l = 1 ∧ r = 5 }

/-- The faults found across every admitted realization of `D`. -/
def progFaults (D : Check.Layout) : List String :=
  let P := D.prog
  (P.admittedRuns.flatMap fun (W, F) => Check.Wit.faults P W F).eraseDups

/-- `Space.bits .tmem = 32` (S:38618–38619): `Instr.step` packs `D[0,0] = 2.0` (`0x40000000`) and `D[0,1] = 4.0`
(`0x40800000`, from B's column 1 holding `4.0 = 0x4400` at bit `256`) at bits `0..31` and `32..63` of D's one write, and
both `Check.Real.vals` and `Exec.Returns` give `tcgen05.ld` of cell `1` `0x40800000`, rejecting `0`. Wrong reading
separated: `Space.bits .tmem = 8` (slice 1 of `0x40000000 + 2^32 · 0x40800000` would read bits `8..15` of `D[0,0]`, `0`). -/
theorem mma_ld_part_tmem :
    (outs64 [] 0 [.num 0x3C00, .num (0x4000 + 0x4400 * 2 ^ 256)]).take 2 =
      [some 0x40000000, some 0x40800000] ∧
    let r : Check.Real := ⟨#[[], [], [], [], [], [3]], #[[0, 3], [1, 3]], []⟩
    (Check.Real.vals (mmaLdLayout 0x40800000).prog r)[5]? = some (.num 0x40800000) ∧
    (mmaLdExec 0x40800000).Returns (fun w l => w = 3 ∧ l = 1) [1] (.num 0x40800000) ∧
    ¬(mmaLdExec 0).Returns (fun w l => w = 3 ∧ l = 1) [1] (.num 0) := by
  refine ⟨by native_decide, by native_decide, ?_, ?_⟩
  · refine .inr ⟨⟨0x40800000, rfl, by decide⟩, ?_⟩
    rintro w l ⟨rfl, rfl⟩
    refine ⟨rfl, fun i j x hi hj hx => ?_⟩
    have hi0 : i = 0 := by rcases i with _ | _ <;> simp_all
    have hj1 : j = 1 := by
      change ([0, 1] : List Nat)[j]? = some 1 at hj
      match j with
      | 0 => cases hj
      | 1 => rfl
      | _ + 2 => cases hj
    subst hi0 hj1
    have h32 : ((mmaLdExec 0x40800000).space 1).bits = 32 := by decide
    rw [h32] at hx ⊢
    have hwv : ((mmaLdExec 0x40800000).wv 3).part 32 1 = some 0x40800000 := by decide
    rw [hwv] at hx; cases hx; decide
  · rintro (⟨ho,_⟩ | ⟨_,hpart⟩)
    · cases ho
    have hx := (hpart 3 1 ⟨rfl, rfl⟩).2 0 1 0x40800000 rfl rfl (by decide)
    exact absurd hx (by decide)

/-- Two warps (`block 64`) on one 32-bit `.shared` word `w`: thread 0 initializes `w` to `0x11223344`, synchronizes, and
writes byte `0x99` to `[w+0]`, while thread 32 reads `[w+2..3]` with `ld.shared.u16` (`S:6815`). -/
def sharedWordSide (out : Nat) : String :=
  s!"name byte store on one side of a shared 32-bit word beside a read of the other side\nstatus PTX S:6815, S:7559-7573\nexpect allowed\nblock 64\nlocal .shared .align 4 .u32 w;\ndecl .global .u32 out;\nthread 0 0\n  mov.u32 %r0, 0x11223344;\n  st.shared.u32 [w], %r0;\n  bar.sync 0, 64;\n  mov.u32 %r1, 0x99;\n  st.shared.u8 [w], %r1;\nthread 0 32\n  bar.sync 0, 64;\n  ld.shared.u16 %r2, [w+2];\n  st.global.u32 [out], %r2;\nfinal out = {out}\n"

/-- `Space.bits .shared = 8` (S:6815): `[w+0]` and `[w+2..3]` are disjoint byte footprints (no race), and slices 2 and 3
of `0x11223344` read `0x1122`, not `0`. Wrong readings separated: `Space.bits .shared = 32` (slice 2 of `0x11223344`
would read bits `64..95`, `0`); 32-bit word locations in `.shared` (`[w+0]` and `[w+2]` would race). -/
theorem shared_byte_beside_read :
    summary (sharedWordSide 0x1122) = some ([], true) ∧ summary (sharedWordSide 0) = some ([], false) := by
  native_decide

/-- Two MMAs issued in program order writing footprints `[0]` and `[0, 1]`, parameterized by the first MMA's shape `m`:
at `m = 128` both share accumulator `(0, (128, 16))` with varying `disable-output-lane` masks; at `m = 64` their shapes
`(64, 16)` and `(128, 16)` differ while cell `0` overlaps. -/
def overlapMma (m : Nat) : Check.Layout :=
  { locs := 2, tmem := [0, 1], answer := fun _ => none,
    evs := #[.init 0 (.num 0), .init 1 (.num 0),
      .own 0 0 0 (.issue (.mma 0 (m, 16))), .unit 2 ⟨[0], .write .weak 1⟩,
      .own 0 0 1 (.issue (m128 0)), .unit 4 ⟨[0, 1], .write .weak 2⟩] }

/-- Varying `disable-output-lane` masks at one `(d, shape)` (`m = 128`, footprints `[0]` and `[0, 1]`) are ordered by
`Exec.Pipe` without `SameFp` (S:41177–41181: no race), whereas partially overlapping `D` writes at unequal shapes
(`m = 64` vs `128`, overlapping on cell `0`) are not a pipelined pair and race (`Exec.Race`). Wrong readings separated:
`SameFp` required on `Pipe` (`m = 128` would race); `SameFp` required on `Race` (`m = 64` would not race). -/
theorem mma_partial_overlap_and_varying_mask :
    progFaults (overlapMma 128) = [] ∧ progFaults (overlapMma 64) = ["race"] := by native_decide

/-- Cell `0` (a masked lane) holds `.leftover` and cell `1` (an unmasked lane) holds `.num 0`; an accumulating MMA reads
`fps` as `C` and writes `[1]` as `D`. -/
def maskedLeftoverMma (fps : List Nat) : Check.Layout :=
  { locs := 2, tmem := [0, 1], answer := fun _ => none,
    evs := #[.init 0 .leftover, .init 1 (.num 0),
      .own 0 0 0 (.issue (m128 0)), .unit 2 ⟨fps, .read .weak (.feed .acc) (.num 0)⟩, .unit 2 ⟨[1], .write .weak 0⟩] }

/-- When `disable-output-lane` masks cell `0`, `Env.mmaReads` excludes it from `C` (`fps = [1]`), so its `.leftover`
contents do not fault (`Exec.ReadsLeftover`); reading `fps = [0, 1]` unmasked faults on cell `0`. Wrong reading separated: `C`
read over all `M × N` cells regardless of `disable-output-lane` (S:44171–44180). -/
theorem mma_masked_row_no_leftover :
    progFaults (maskedLeftoverMma [1]) = [] ∧ progFaults (maskedLeftoverMma [0, 1]) = ["leftover"] := by native_decide

end Lachesis.Tmem

#print axioms Lachesis.Tmem.alloc_free
#print axioms Lachesis.Tmem.alloc_next
#print axioms Lachesis.Tmem.alloc_held
#print axioms Lachesis.Tmem.alloc_misaligned
#print axioms Lachesis.Tmem.alloc_waits
#print axioms Lachesis.Tmem.alloc_48
#print axioms Lachesis.Tmem.room_fragmented
#print axioms Lachesis.Tmem.room_full
#print axioms Lachesis.Tmem.alloc_mate
#print axioms Lachesis.Tmem.alloc_absent_no_failure
#print axioms Lachesis.Tmem.alloc_leads
#print axioms Lachesis.Tmem.alloc_ncols_differ
#print axioms Lachesis.Tmem.alloc_after_relinquish
#print axioms Lachesis.Tmem.alloc_grows
#print axioms Lachesis.Tmem.dealloc_held
#print axioms Lachesis.Tmem.dealloc_bad_addr
#print axioms Lachesis.Tmem.dealloc_whole
#print axioms Lachesis.Tmem.cell_grant_free
#print axioms Lachesis.Tmem.dealloc_addr
#print axioms Lachesis.Tmem.fence_step
#print axioms Lachesis.Tmem.alloc_free_clean
#print axioms Lachesis.Tmem.alloc_leak
#print axioms Lachesis.Tmem.alloc_after_relinquish_invalid
#print axioms Lachesis.Tmem.alloc_grows_invalid
#print axioms Lachesis.Tmem.alloc_guards_exits
#print axioms Lachesis.Tmem.dealloc_misaligned_invalid
#print axioms Lachesis.Tmem.dealloc_lanes_one_taddr
#print axioms Lachesis.Tmem.dealloc_taddr_programs
#print axioms Lachesis.Tmem.ld_cell
#print axioms Lachesis.Tmem.st_cell
#print axioms Lachesis.Tmem.wait_kinds
#print axioms Lachesis.Tmem.ld_quarter
#print axioms Lachesis.Tmem.ld_16x256b
#print axioms Lachesis.Tmem.ld_16x32bx2
#print axioms Lachesis.Tmem.ld_16x64b_16x128b
#print axioms Lachesis.Tmem.ld_pack
#print axioms Lachesis.Tmem.ld_taddr_differ
#print axioms Lachesis.Tmem.ld_chunk
#print axioms Lachesis.Tmem.desc_t1057
#print axioms Lachesis.Tmem.idesc_forms
#print axioms Lachesis.Tmem.desc_forms
#print axioms Lachesis.Tmem.mma_d00
#print axioms Lachesis.Tmem.mma_accumulate
#print axioms Lachesis.Tmem.mma_mask
#print axioms Lachesis.Tmem.mma_unmeasured
#print axioms Lachesis.Tmem.cp_words
#print axioms Lachesis.Tmem.cp_shapes
#print axioms Lachesis.Tmem.cp_shapes_more
#print axioms Lachesis.Tmem.pipe_a_then_d
#print axioms Lachesis.Tmem.pipe_accumulator
#print axioms Lachesis.Tmem.pipe_accumulator_other_lane
#print axioms Lachesis.Tmem.cp_columns
#print axioms Lachesis.Tmem.pipe_copy
#print axioms Lachesis.Tmem.scale_copies_meet
#print axioms Lachesis.Tmem.idesc_scaled_forms
#print axioms Lachesis.Tmem.mma_scaled_ids
#print axioms Lachesis.Tmem.mma_scaled_blocks
#print axioms Lachesis.Tmem.mma_tf32
#print axioms Lachesis.Tmem.mma_mxf4
#print axioms Lachesis.Tmem.mma_scaled_id_forms
#print axioms Lachesis.Tmem.pipe_ld_st
#print axioms Lachesis.Tmem.pipe_copy_shift_model
#print axioms Lachesis.Tmem.pipe_copy_apart_model
#print axioms Lachesis.Tmem.mma_addr_wraps
#print axioms Lachesis.Tmem.mma_no_self_feed
#print axioms Lachesis.Tmem.zero_fill_follows_read
#print axioms Lachesis.Tmem.pipe_accumulator_model
#print axioms Lachesis.Tmem.mma_self_feed_model
#print axioms Lachesis.Tmem.zero_fill_model
#print axioms Lachesis.Tmem.mma_ld_part_tmem
#print axioms Lachesis.Tmem.shared_byte_beside_read
#print axioms Lachesis.Tmem.mma_partial_overlap_and_varying_mask
#print axioms Lachesis.Tmem.mma_masked_row_no_leftover
