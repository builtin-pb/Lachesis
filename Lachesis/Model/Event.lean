import Model.Syntax

/-!
# Events

This module defines the one event type that the thread step emits and the memory model reads.

An event (`Event`) is a location's initial value, an action of a thread at some stage of one of its executed
instructions, or an access by the unit that an asynchronous operation's issue started. These are PTX's three kinds of
performer (S:6873–6876, S:7226–7244). The thread step emits a thread's actions (`Ev`) and its units' accesses as one
record (`StepOut`); an execution adds only identities. An event's CTA and cluster are those where it is performed
(`Exec.ctaOf`).

An access (`Access`) is a footprint, the bytes it covers in order of significance, and what it does (`Op`): a read and
where its value goes (`Use`), an `ld.global.nc` read, a write of a number, `mbarrier.init`'s fresh object, a unit's
copy, or a read-modify-write with its update (`Upd`). Its type is indexed by its performer (`Perf`), so a unit cannot
wait and a thread cannot copy. A read carries the value it read, so an execution keeps no separate map of values. Each
fact of an access (`Op.reads`, `Op.writes`, …) is stated once, beside the type, and the execution reads them through
one lookup (`Exec.acc?`).

Updates and conditions are first-order codes (`Upd`, `Cond`), each with one interpretation on the value read
(`Upd.eval`, `Cond.eval`). So events have decidable equality. Object states are values (`Val`), such as an mbarrier's
state or a rendezvous word's arrivals. An object's state has no bytes, which matters to validity and what a read
returns (`Op.defined`, `Exec.Returns`, `Exec.Invalid`). A stopped grant tests room on the allocator states returned
to its updates (`Exec.Blocked`).
-/

namespace Lachesis

set_option linter.unusedSectionVars false

/-! ## Proxies -/

/-- The proxy an access goes through (S:7056–7066): generic, asynchronous, or the tensormap proxy, through which a
tile copy reads its map (S:22297–22300; `Exec.proxy`). -/
inductive Proxy | generic | async | tensormap
  deriving DecidableEq, Repr, Inhabited

/-! ## Identities -/

/-- The identities an execution names, as types: threads, records (a thread's executed instructions), CTAs, clusters
and locations. A location is a byte of memory, or the word of a CTA barrier, of a cluster barrier's round or of a warp
instance. The model compares identities only for equality. `Prog.Launch` decides CTA and cluster
equality to count participants. The checker numbers the identities (`Check.NatIds`). -/
structure Ids where
  Th : Type
  Rec : Type
  Cta : Type
  Clu : Type
  Loc : Type
  [inhCta : Inhabited Cta]

attribute [instance] Ids.inhCta


/-! ## Values -/

/-- An mbarrier object's state (S:28987–29027): the expected arrival count, the current phase, the pending arrivals and
the tx-count. -/
structure MbState where
  count : Nat
  phase : Nat
  pending : Nat
  tx : Int
  deriving DecidableEq, Repr, Hashable

/-- A fresh object's state, as `mbarrier.init` with count `cnt` leaves it (S:29122–29130). -/
def MbState.fresh (cnt : Nat) : MbState := ⟨cnt, 0, cnt, 0⟩

/-- `dArr` arrivals and `dTx` transactions. The phase completes when the pending arrivals and the tx-count both reach
zero (S:28996–29002), and the next phase expects the full count again (S:29008–29015). -/
def MbState.step (dArr : Nat) (dTx : Int) (s : MbState) : MbState :=
  let pend := s.pending - dArr
  let tx := s.tx + dTx
  if pend == 0 && tx == 0 then ⟨s.count, s.phase + 1, s.count, 0⟩ else ⟨s.count, s.phase, pend, tx⟩


/-- A CTA barrier's state: the results of its completed phases, in order (`done`; their number is the phase,
`BarState.phase`); the current phase's arrivals counted in threads (a warp counts 32, `weight`); the form those arrivals
named (`form`: their thread count, 0 where they omitted it, and their reduction, `none` for `.sync` and `.arrive`); and
their reduction so far (`acc`). A phase's result is its reduction, 0 for a phase of `.sync` and `.arrive`. The form and
the reduction are read only once the phase has an arrival, and a completed phase resets them. -/
structure BarState where
  done : List Nat
  arrived : Nat
  form : Nat × Option AluOp
  acc : Nat
  deriving DecidableEq, Repr

/-- The barrier's phase: the number of its completed phases. -/
def BarState.phase (s : BarState) : Nat := s.done.length

/-- An arrival of weight `w` that names form `k` (`BarState.form`) and contributes predicate `x` (1 or 0, and 0 for
`.sync` and `.arrive`), at a phase of `n` threads (`Env.barCount`). The phase's reduction is the first arrival's `x`,
then `k`'s operation of it and each later arrival's: "The c predicate (or its complement) from all threads ... are
combined using the specified reduction operator" (S:26724–26732). Each lane arrives with its own predicate (`weight`),
so a reduction counts the threads that execute it, not 32 for each warp (T894: `.popc` over 33 threads gave 33). The
phase completes when its arrivals reach `n` (S:26702–26710), and its reduction becomes its result, which every wait of
the phase reads (S:26725–26727, `Val.result`). The barrier then "is reinitialized so that it can be immediately reused"
(S:26709–26710); on hardware, the count, operation and accumulator reset at each completion (T896, T900).

The arrival has no result where an earlier arrival of the phase named another form. For the count: an omitted count
beside a given one included, even from the same threads. Different forms must share "the same barrier name and thread
count" (S:26739–26740), and PTX gives no other case. On the B300 every such phase raised an illegal instruction,
whichever form came first, with the given count equal to the CTA's size; in separate phases the two forms completed
(T1509). For the reduction: "barrier{.cta}.red should not be intermixed with barrier{.cta}.sync or barrier{.cta}.arrive
using the same active barrier. Execution in this case is unpredictable" (S:26749–26750); in separate phases they mix
(T896). The update is undefined there (`Op.defined`): a fault, or a hang where a wait of the phase is then never
answered.

Departure from PTX (choice, stricter): D-REDOP. A phase's `.red` arrivals name one operation: an arrival naming another
is undefined. PTX lets different warps execute "different forms of the barrier{.cta} instruction using the same barrier
name and thread count" (S:26739–26740), and gives no result for two operations: the predicates are combined "using the
specified reduction operator" (S:26724–26725). PTX: S:26724–26725, S:26739–26740. Basis: Shortcut: one reduction in the
state, its operation in the phase's form. No production or proved kernel mixes two (`fi-moe-finalize-small-batch` runs
one `.red.or`), and no record runs two in one phase (T896 and T900 run each in a phase of its own). Tests:
`litmus/collectives/bar-red-or-beside-and-same-phase` (unseen).

Premise of its callers (`Instr.step`): arrivals at one word that name one `k` name one `n`, which is `k`'s count itself
or, for 0, the CTA's size (`Env.barCount`; one size per CTA, `Prog.Launch`). -/
def BarState.arrive (k : Nat × Option AluOp) (x n w : Nat) (s : BarState) : Option BarState :=
  if s.arrived = 0 ∨ s.form = k then
    let a := if s.arrived = 0 then x else k.2.elim x (·.apply [s.acc, x])
    some (if n ≤ s.arrived + w then ⟨s.done ++ [a], 0, (0, none), 0⟩ else ⟨s.done, s.arrived + w, k, a⟩)
  else none

/-- A tx-count within its valid range, ±(2^20 − 1) (S:28813–28846). -/
def MbState.txOk (tx : Int) : Bool := decide (tx.natAbs < 2 ^ 20)


/-- A CTA's Tensor Memory allocator (S:41445–41512). `sizes` gives, for each of the `allocUnits` units, the size in
units of the allocation that starts there, or 0 if none; unit `u` is columns `32u … 32u + 31` of every lane. `cap` is
the most units the next allocation may take: all of them at launch, the last allocation's size after it ("should not
increase between any two allocations", S:41469–41470), and 0 once the CTA has relinquished the right to allocate
(S:41509–41512). -/
structure TmemState where
  sizes : List Nat
  cap : Nat
  deriving DecidableEq, Repr

/-- At launch: no allocation, and every unit allowed (`allocUnits`, S:41467–41468). -/
def TmemState.init : TmemState := ⟨List.replicate allocUnits 0, allocUnits⟩

/-- Units `b … b + k − 1` of a CTA's `allocUnits` (S:41467–41468). -/
def tmemUnits (b k : Nat) : BitVec allocUnits := BitVec.ofNat allocUnits ((2 ^ k - 1) * 2 ^ b)

/-- The units of the `allocUnits` (S:41467–41468) that no allocation holds. -/
def TmemState.free (t : TmemState) : BitVec allocUnits :=
  ~~~t.sizes.zipIdx.foldl (fun h (k, b) => h ||| tmemUnits b k) 0#allocUnits

/-- Units `b … b + k − 1` lie within the `allocUnits` and are free, and `b` is a multiple of `k`.

Departure from PTX (choice, looser): D-TA. A grant is size-aligned: an allocation of `k` units starts at a multiple of
`k`, so it blocks until some aligned range is free. PTX says when the allocation blocks, not where it lies: it "blocks
if the requested amount of Tensor Memory is not available and unblocks as soon as the requested amount of Tensor Memory
becomes available" (S:41445–41451). A CTA's allocation sizes never increase (S:41469–41470), and a free ends one
allocation whole (`Upd.eval`), so any `k` free units include a free aligned range. Blocking thus agrees with the text;
only the grants an unaligned allocator could make are not admitted. PTX: S:41445–41451. Basis: the B300 granted an
`N`-column request exactly when some `N`-aligned range was free, never at a misaligned hole (T737, T739, T759, T677,
T717, T735). -/
def TmemState.fits (t : TmemState) (b k : Nat) : Bool :=
  b % k == 0 && b + k ≤ allocUnits && (t.free &&& tmemUnits b k) == tmemUnits b k

/-- The allocator holds an allocation of `k` units at address `c`, its first column at lane 0 (S:38627–38641), so that
its first unit is `c / unitCols` (S:41467–41468). This is what a deallocation of `k` units at `c` frees ("taddr must
point to a previous Tensor Memory allocation", S:41454–41455; `Upd.eval`). -/
def TmemState.holds (t : TmemState) (c k : Nat) : Bool := c % unitCols == 0 && t.sizes[c / unitCols]? == some k

/-- What a location holds.

* `num`: data, a number.
* `leftover`: leftover contents. These are storage nothing initialized (`.shared` and `.local`, S:2915, S:4177–4179),
  what `mbarrier.inval` left (S:29201–29204), or what a Tensor Memory allocation grants (S:41445–41451). A read of
  leftover contents returns some number (`Exec.Returns`) and is a fault (`Exec.ReadsLeftover`).
* `mbar`: an mbarrier's state (S:28987–29027).
* `arrived`: the arrivals at a cluster barrier's round or at a warp instance (S:26909–26917, S:17324–17326).
* `bar`: a CTA barrier's state (S:26702–26710).
* `tmem`: a Tensor Memory allocator's state (S:41445–41512).
* `wg`: a warpgroup's `setmaxnreg` round: the round's line, and the warpgroup's threads that joined it, one bit each by
  index modulo 128. Between rounds it holds line 0 and no thread (S:46453–46457).
* `unheld`: a Tensor Memory cell that no allocation holds. Tensor Memory "is dynamically allocated", and "When a column
  is allocated, all 128 lanes of the column are allocated" (S:38652–38656). So only an allocation's grant is defined on
  such a cell (`Upd.eval`), and a Tensor Memory access of it is undefined (`Exec.Invalid`). Every cell starts unheld
  (the launch's initial values, `Front.Loc.init`), and a free leaves its cells unheld. -/
inductive Val
  | num (n : Nat)
  | leftover
  | mbar (s : MbState)
  | arrived (n : Nat)
  | bar (s : BarState)
  | tmem (s : TmemState)
  | wg (line done : Nat)
  | unheld
  deriving DecidableEq, Repr, Inhabited

/-- An object's state: only object operations are defined on it (S:28747–28750). -/
def Val.obj (v : Val) : Bool := v matches .mbar _ | .arrived _ | .bar _ | .tmem _ | .wg .. | .unheld

/-- An object's state in which PTX does not let a kernel end (`Exec.Leak`). One is an allocator still holding a unit:
"All of the Tensor Memory that was allocated using tcgen05.alloc instruction in a kernel, must be explicitly deallocated
using tcgen05.dealloc before the kernel exits" (S:41464–41465). The other is a warpgroup's `setmaxnreg` round that some
of its threads never joined: "If a setmaxnreg instruction is not executed by all warps in the warpgroup, then the
behavior is undefined" (S:46456–46457). -/
def Val.owed : Val → Bool
  | .tmem t => t.free != BitVec.allOnes allocUnits
  | .wg _ a => a != 0
  | _ => false

/-- Whether base `b` is a valid choice for an allocation of `k` units that reads `v`: the range must fit the allocator's
state (D-TA). On any other value the step can name any base. The allocator's wait cannot answer on that
value (`Cond.eval`, `Exec.WaitsSatisfied`). An unheld cell receives a grant without that wait
(`Upd.eval`, `Instr.step`). -/
def Val.fits : Val → Nat → Nat → Bool
  | .tmem t, b, k => t.fits b k
  | _, _, _ => true

/-- A grant can return when one base fits every allocator (S:41445–41451, S:41000–41007, T648, T658).
A value of the wrong sort gives no room, just as it cannot answer the individual wait (`Cond.eval`).
This tests progress. The step instead has to name a base even on an undefined access (`Val.fits`). -/
def Val.commonRoom (vs : List Val) (k : Nat) : Bool :=
  (List.range allocUnits).any fun b => vs.all fun
    | .tmem t => t.fits b k
    | _ => false

/-- An mbarrier's or a CTA barrier's current phase (0 for any other value). -/
def Val.phase : Val → Nat
  | .mbar s => s.phase
  | .bar s => s.phase
  | _ => 0

/-- A CTA barrier's result of phase `p` (`BarState.done`): what a `.red` wait for phase `p` writes, whichever later
state it reads, since each completion only appends ("Once the barrier count is reached, the final value is written to
the destination register in all threads waiting at the barrier", S:26725–26727). Where phase `p` has not completed no
wait returns, so no run reads the 0 given there, nor the 0 given for a value of another sort, where the wait is
undefined (`Cond.eval`). -/
def Val.result (p : Nat) : Val → Nat
  | .bar s => s.done.getD p 0
  | _ => 0

/-- Slice `i` of `w` bits of a value, counting from the least significant, if the value is a number. Bytes are 8 bits
(S:6815) and Tensor Memory cells 32 bits (S:38618–38619). An object's state and leftover contents have no slices. -/
def Val.part : Val → Nat → Nat → Option Nat | .num n, w, i => some (bits n (w * i) w) | _, _, _ => none

/-! ## Typed operands -/

/-- An `mbarrier.init` count: in [1, 2^20 − 1] (S:29127–29130). -/
abbrev MbCount := {n : Nat // 0 < n ∧ n < 2 ^ 20}

/-- `atom`'s and `red`'s operation with its operands (S:27533–27543): a register computation on the old value and `b`
(`add`, `and`, `or`, `xor`, `min`, `max`), `exch`, `cas` (the one with two operands), `inc` or `dec`. -/
inductive AtomUpd
  | alu (o : AluOp) (b : Nat)
  | exch (b : Nat)
  | cas (b c : Nat)
  | inc (b : Nat)
  | dec (b : Nat)
  deriving DecidableEq, Repr

/-- The value written over old value `x` (S:27537–27543). -/
def AtomUpd.apply : AtomUpd → Nat → Nat
  | .alu o b, x => o.apply [x, b]
  | .exch b, _ => b
  | .cas b c, x => if x = b then c else x
  | .inc b, x => if x ≥ b then 0 else x + 1
  | .dec b, x => if x = 0 ∨ x > b then b else x - 1

/-! ## Codes -/

/-- A condition that a read tests or waits for.

* `parity odd`: the mbarrier's phase of parity `odd` is complete, so the current phase has the other parity
  (S:29895–29914).
* `reached k`: a rendezvous word, a cluster barrier round's or a warp instance's, has `k` arrivals. `k` is the number of
  participants the launch gives, every one of which must arrive (S:26702–26706, S:26909–26917, S:17324–17326); an exit
  arrives nowhere (D-EX at `Step.syncEvs`).
* `past p`: the CTA barrier's phase `p` is complete (S:26702–26716).
* `cmp c w sg n back`: a recognized polling loop exits, its branch back not taken. The loop's `setp.c` compares the
  value read with `n` on `w` bits, signed when `sg` (S:15697–15784), and its result differs from `back`, the result on
  which the branch is taken (S:26343–26353).
* `room k`: there is room for an allocation of `k` units (`tcgen05.alloc` "blocks if the requested amount of Tensor
  Memory is not available", S:41445–41451).
* `relinquished`: the CTA has relinquished its right to allocate, so its allocator's bound is 0 (S:41509–41512;
  `TmemState`).
* `freed c k`: the allocation of `k` units at address `c` is freed, so the allocator no longer holds it
  (`TmemState.holds`). A deallocation ends the allocation it names (S:41452–41455, `Upd.eval`). -/
inductive Cond
  | parity (odd : Bool)
  | reached (k : Nat)
  | past (p : Nat)
  | cmp (c : Cmp) (w : Nat) (sg : Bool) (n : Nat) (back : Bool)
  | room (k : Nat)
  | relinquished
  | freed (c k : Nat)
  deriving DecidableEq, Repr

/-- A condition on an object's state. -/
def Cond.obj (c : Cond) : Bool := !(c matches .cmp ..)

/-- The condition's one interpretation on a value. None where the condition is undefined on it (S:28747–28750): an
mbarrier query of a location holding no initialized mbarrier, or a data test of an object's state. The allocator counts
as relinquished where its bound is 0, which only a relinquish leaves (S:41509–41512); this rests on a premise of the
thread step, that an allocation's `k` is positive (`nUnits`). A read of leftover contents returns a number
(`Exec.Returns`), so a loop's exit is tested on a number.

Departure from PTX (choice, looser): D-FP. A parity test answers on any initialized object by the parity of its phase.
So on a fresh object (phase 0, no phase complete), parity 1 answers true. PTX's parity names "either the current phase
or the immediately preceding phase", and the waits are "valid only for" those two (S:29900–29914); a fresh object has no
preceding phase. PTX: S:29895–29914. Basis: the machines answer this way (T1411, T772). Tests:
`litmus/mbarrier/fresh-parity-zero-debt` (allowed). -/
def Cond.eval : Cond → Val → Option Bool
  | .parity odd, .mbar s => some (s.phase % 2 != (if odd then 1 else 0))
  | .reached k, .arrived n => some (decide (k ≤ n))
  | .past p, .bar s => some (decide (p < s.phase))
  | .cmp c w sg n back, .num x => some (c.on w sg x n != back)
  | .room k, .tmem t => some (Val.commonRoom [.tmem t] k)
  | .relinquished, .tmem t => some (decide (t.cap = 0))
  | .freed c k, .tmem t => some (!t.holds c k)
  | _, _ => none

/-- An update that a read-modify-write makes, by a thread or a unit.

Data updates:
* `atom u k`: `atom`'s and `red`'s update of the `k`-byte value (S:27533–27543), and a bulk reduction's update of one
  element (S:21477–21478).
* `cas b c k stay`: a compare-and-swap loop's first attempt, `cas b c` on the `k`-byte value, or, where the loop leaves
  on the value read (`stay`), a write-back of that value. The loop's last attempt is `atom`'s `cas`.

Object updates:
* `mb arr tx`: an mbarrier step (`mbStep`) of `arr` arrivals and transaction delta `tx`. `mbarrier.arrive`, with or
  without `.expect_tx`, is an expect-tx of `tx` transactions followed by an arrive-on of count `n`, `.mb n tx`
  (S:28935–28961; with `.expect_tx` the count is 1, S:29452–29469). `mbarrier.expect_tx` is `.mb 0 tx`
  (S:28944–28946). A complete-tx, whether a bulk copy's (S:21281–21285, S:21326–21328) or the thread's
  `mbarrier.complete_tx` (S:29370–29377), is `.mb 0 (-tx)`. An arrive-on by `tcgen05.commit` or
  `cp.async.mbarrier.arrive` (S:45145–45148, S:7236–7239, S:29751–29756) is `.mb 1 0`.
* `mbInc`: the increment of the pending count that `cp.async.mbarrier.arrive` makes without `.noinc`
  (S:29758–29764).
* `inval`: `mbarrier.inval`, which ends the object and leaves its location's contents leftover (S:29201–29209).
* `rendezvousArrive`: an arrival at a cluster barrier's round or at a warp instance (S:26909–26917, S:17324–17326).
* `bar k x n w`: a CTA barrier arrival of weight `w` naming form `k` and contributing predicate `x`, at a phase of `n`
  threads (`BarState.arrive`).
* `alloc b k`, `dealloc c k`, `relinquish`: the Tensor Memory allocator's three operations, `tcgen05.alloc` of `k` units
  at unit `b` (S:41445–41451), `tcgen05.dealloc` of `k` units at address `c` (S:41452–41455) and
  `tcgen05.relinquish_alloc_permit` (S:41509–41512). The first two also update the cells they cover, granting and
  freeing them.
* `wg x b m`: a thread's `setmaxnreg` at line `x`, as bit `b` of its warpgroup's threads `m` that the launch holds
  (`Instr.setmaxnreg`). -/
inductive Upd
  | atom (u : AtomUpd) (k : Nat)
  | cas (b c k : Nat) (stay : Cond)
  | mb (arr : Nat) (tx : Int)
  | mbInc
  | inval
  | rendezvousArrive
  | bar (k : Nat × Option AluOp) (x n w : Nat)
  | alloc (b k : Nat)
  | dealloc (c k : Nat)
  | relinquish
  | wg (x b m : Nat)
  deriving DecidableEq, Repr

namespace Upd

/-- The update is a step of an object's history. `mbarrier.inval` is not: it ends the object (S:29197–29209), as
`mbarrier.init`, which is no update, begins one. -/
def obj (u : Upd) : Bool := !(u matches .atom .. | .cas .. | .inval)

/-- An mbarrier step of `dArr` arrivals and `dTx` transactions. It is defined on an object where the arrivals are
pending and both the delta and the resulting tx-count are in range (S:28813–28846); on hardware, an arrive past zero
while transactions were awaited faulted the launch (T348).

Departure from PTX (choice, stricter): D180. The transaction delta of `mbarrier.expect_tx`, `mbarrier.complete_tx`,
`mbarrier.arrive.expect_tx` or a bulk copy's `mbarrier::complete_tx::bytes` completion must itself lie in ±(2^20 − 1)
(`MbState.txOk dTx`), as must the resulting tx-count. PTX's Table 43 bounds only the tx-count, and the count operand is
an unsigned 32-bit integer. PTX: S:28840–28844, S:29289, S:29372, S:29467, S:21281–21283. Basis: on the B300 and the
H200, a launch failed when it contained an `expect_tx` of 2·(2^20 − 1) − 1 from a tx-count of −(2^20 − 1), or a
`complete_tx` of 2·(2^20 − 1) − 1 from +(2^20 − 1) (T1144). The stricter bound changes no verdict on the production
kernels studied. None uses `mbarrier.complete_tx`. Of the nine that pass a register transaction operand, eight load a
constant of at most 32,768. The ninth, PyTorch's TMA scatter-add kernel, runs one `arrive.expect_tx` and one bulk copy
per phase from tx-count 0, where the bound on the resulting count already rejects an operand of 2^20 or more. The proved
asynchronous-copy kernel changes the tx-count by 16.

Departure from PTX (choice, stricter): D-TXP. A delta that takes a positive tx-count below zero is undefined. PTX
performs a bulk copy's complete-tx as one operation on the bytes copied (S:21281–21283) and lets the tx-count run
negative (S:28813–28846). PTX: S:21281–21283, S:28996–29002. Basis: the B300 applies a copy's complete-tx in pieces as
its bytes land. So a phase with no arrival pending completes mid-copy, where the tx-count passes zero, and the rest of
the copy lands in the next phase: with a 256-byte copy under an `arrive.expect_tx` of 128, phase 0 completed before the
copy ended in 4,397 to 4,608 of 9,472 trials per configuration (T1318). The pieces and the single update agree unless
the count passes zero from above. In each production kernel studied, a phase carries one `expect_tx` of the bytes its
copies deliver and no `mbarrier.complete_tx`. The count is then at most zero until that expect, and within `[0, E]`
after it, so a copy drives it below zero only from zero or less, never from above, in whatever order the expect and the
copies' completions come. Tests: `litmus/open-faults/t1318-piecewise-complete-tx-midcopy-phase0-allowed`. -/
def mbStep (dArr : Nat) (dTx : Int) : Val → Option Val
  | .mbar s => if dArr ≤ s.pending ∧ MbState.txOk dTx ∧ MbState.txOk (s.tx + dTx) ∧ (s.tx ≤ 0 ∨ 0 ≤ s.tx + dTx) then
      some (.mbar (s.step dArr dTx)) else none
  | _ => none

/-- The update's one interpretation on the value read. None where the update is undefined on it (S:28747–28750).

* A read of leftover contents returns a number (`Exec.Returns`), so a data update is defined on whatever it reads.
* The pending count's increment counts as one transaction (D-CPTX, `Instr.cpArrive`). It is defined only where the
  count it reads plus 1 stays within 2^20 − 1 (S:28834–28838, S:29761–29764: "should not exceed the limit … Otherwise,
  the behavior is undefined").
* An allocation takes its units, and its size bounds the next allocation (`cap`). It is undefined past the bound: after
  the CTA relinquished the right to allocate ("it is illegal for a CTA to perform tcgen05.alloc after any of its
  constituent threads execute tcgen05.relinquish_alloc_permit", S:41509–41512), or when it is larger than the CTA's
  last allocation ("should not increase", S:41469–41470). PTX ISA 9.5, newer than the text cited here, states it
  outright: "Increasing the number of columns between two allocations results in undefined behavior"
  (`litmus/tcgen05/alloc-larger-after-smaller-is-bad`). Premise of the thread step: the units fit what the allocation
  read (`Val.fits`, the step's choice). On a cell that no allocation holds, the allocation is the cell's grant and
  leaves leftover contents: neither PTX (S:41445–41451, S:38652–38656) nor the machine gives a new allocation's columns
  a value (D-LO, `Exec.ReadsLeftover`).
* A deallocation of `k` units at address `c` is defined on the allocator only where it holds an allocation of `k` units
  at `c` (`TmemState.holds`, S:41454–41455), and it ends that allocation. Premise of the thread step: `k` is positive
  (`nUnits`). On a cell holding data, the deallocation is the cell's free and leaves the cell unheld.
* Relinquishing keeps every allocation (S:41509–41512).
* A thread's `setmaxnreg` joins its warpgroup's open round, or opens one. The round closes once every thread of the
  warpgroup that the launch holds has joined it. The update is undefined where the round is open at another line ("The
  same setmaxnreg instruction must be executed by all warps in a warpgroup", S:46453–46454), or where the thread has
  joined it already ("all warps in the warpgroup must synchronize explicitly before executing subsequent setmaxnreg
  instructions", S:46454–46456).

Departure from PTX (choice, stricter): D-TD. A deallocation names one allocation whole: its `nCols` is the allocation's.
Freeing part of an allocation, or two adjacent allocations at once, is undefined. PTX asks only that `taddr` "point to a
previous Tensor Memory allocation" (S:41454–41455), and gives `nCols` as "the number of columns to be allocated or
de-allocated" (S:41467–41468). PTX: S:41452–41468. Basis: simplicity. A free ends one allocation, so the allocator's
state is its allocations, and aligned grants (D-TA) agree with the text everywhere. Code compiled by ptxas traps on a
free of columns its CTA never allocated (T725). In every production kernel studied, each `tcgen05.dealloc` frees its own
allocation with its `tcgen05.alloc`'s `nCols` (64, 256 or 512 columns, in Triton, CUTLASS and FlashAttention 4 kernels),
and the proved hand-off kernel frees its own 32 columns the same way (`Proofs/Small/MmaHandoff/Kernel.lean`).

Departure from PTX (choice, stricter): D-AB. The allocator's blocking orders no memory. A grant and a free are weak
accesses of their cells, so a warp granted columns that another warp freed must synchronize with that free; otherwise
the two race, or the grant meets the old contents. PTX has an allocation wait until its columns are "available for
allocation" and asks nothing more. PTX: S:41445–41455. Basis: one rule then gives a cell's contents, its use after a
free, and a leak. In every production kernel studied, each CTA allocates once. On a B300 (ptxas 13.3), such a hand-off
between warps trapped in the allocation check that ptxas inserts (T1470), while two warps allocating in turn ran clean
(T053). Tests: `litmus/tcgen05/alloc-256-after-other-warp-free-of-512`, `alloc-512-after-other-warp-free-of-512-clean`.
-/
def eval : Upd → Val → Option Val
  | .atom u k, .num x => some (.num (u.apply (x % 2 ^ (8 * k)) % 2 ^ (8 * k)))
  | .cas b c k stay, .num x =>
    let x' := x % 2 ^ (8 * k)
    some (.num (if stay.eval (.num x') = some true then x' else AtomUpd.apply (.cas b c) x'))
  | .mb a tx, v => mbStep a tx v
  | .mbInc, .mbar s => if s.pending + 1 < 2 ^ 20 then mbStep 0 1 (.mbar s) else none
  | .inval, .mbar _ => some .leftover
  | .rendezvousArrive, .arrived n => some (.arrived (n + 1))
  | .bar k x n w, .bar s => (s.arrive k x n w).map .bar
  | .alloc b k, .tmem t => if k ≤ t.cap then some (.tmem ⟨t.sizes.set b k, k⟩) else none
  | .alloc _ _, .unheld => some .leftover
  | .dealloc c k, .tmem t => if t.holds c k then some (.tmem { t with sizes := t.sizes.set (c / unitCols) 0 }) else none
  | .dealloc _ _, .num _ => some .unheld
  | .relinquish, .tmem t => some (.tmem { t with cap := 0 })
  | .wg x b m, .wg y a => if (a = 0 ∨ y = x) ∧ ¬a.testBit b then
      some (if a ||| 2 ^ b = m then .wg 0 0 else .wg x (a ||| 2 ^ b)) else none
  | _, _ => none

end Upd

/-! ## The event type -/

/-- Who performs an access (S:7219–7244): a thread, in program order, or the unit that an asynchronous operation's issue
started, "not part of the program order". An initial value has neither performer (`Event.init`). -/
inductive Perf | thread | unit
  deriving DecidableEq, Repr

/-- Where the value a read returns goes, by performer: to the thread's registers (`ret`); to a one-shot query's answer
(`test`, S:29940–29947); to the condition the thread waits for (`wait`: a recognized loop, a barrier wait, an
allocation); or to its unit's operand `o` (`feed`; PTX keys pipelines by operand, S:41167–41194). -/
inductive Use : Perf → Type
  | ret : Use .thread
  | test (c : Cond) : Use .thread
  | wait (c : Cond) : Use .thread
  | feed (o : AsyncOperand) : Use .unit
  deriving DecidableEq, Repr

/-- What an access does to its footprint (S:6829–6830), by performer, with its strength (S:6929–6958).

* `read`: a read, where its value goes, and the value it read.
* `nc`: a thread's `ld.global.nc` read, which causality does not order (S:6801–6803, `Exec.IsNc`); a program that writes
  its data is faulty (`Exec.NcWritten`).
* `write`: a write of a number.
* `fresh`: a thread's `mbarrier.init`, a weak write of a fresh object (S:28747–28750).
* `copy src`: a unit's copy of what its read `src` read, an asynchronous operation's work (S:7226–7244).
* `rmw`: a read-modify-write, with its update, where the value read goes (`none` for nowhere: `red`, an arrival, a
  completion's signal) and the value read. A bulk reduction's update is atomic at its `.sem.scope` (S:21600–21603).

`R` names another event: a position in the record's unit list, or an event of an execution. -/
inductive Op (R : Type) : Perf → Type
  | read {p : Perf} (s : Strength Rd) (u : Use p) (v : Val) : Op R p
  | nc (v : Val) : Op R .thread
  | write {p : Perf} (s : Strength Wr) (n : Nat) : Op R p
  | fresh (cnt : MbCount) : Op R .thread
  | copy (src : R) : Op R .unit
  | rmw {p : Perf} (s : Strength (Rd × Wr)) (u : Upd) (b : Option (Use p)) (v : Val) : Op R p
  deriving DecidableEq, Repr

/-- **A memory access** (S:6829–6830) by a thread or a unit (`p`): the bytes it accesses, in order of significance, and
what it does. -/
structure Access (L R : Type) (p : Perf) where
  fp : List L
  op : Op R p
  deriving DecidableEq, Repr

/-! ## Facts of one access, read off what it does -/

namespace Op

variable {R : Type} {p : Perf} (a : Op R p)

/-- A write: a store, `mbarrier.init`'s fresh object, a copy, and every read-modify-write, including a compare-and-swap
that fails.

Departure from PTX (choice, both): D-CAS. A failing `atom.cas` writes the value it read. `atom`'s semantics assigns
`*a = cas(r, s, t) = (r == s) ? t : r` on every `cas` (S:27535–27543), but Table 20 counts "atomic operations if they
result in a write" (S:6910–6913), and a failed `cas` "leaves the value at location a unchanged" (S:27279–27280).
Looser: the failed `cas` heads release patterns, relays observation order (`Exec.Obs`) and takes part in
read-modify-write atomicity (`Exec.ScPerLoc`). Stricter: it conflicts as a write with a weak access of its bytes. PTX:
S:6910–6913, S:27279–27280. Basis: the simpler reading, with no condition on the value read, of text that points both
ways. No machine separates the two readings (T1049). ptxas emits a compare-and-swap's release fence before it, whatever
its outcome (for a failing `atom.acq_rel.gpu.cas`, `MEMBAR.ALL.GPU` before `ATOMG.E.CAS`, T272), so no run shows the
race the other reading predicts. Tests: `litmus/memory/failed-cas-release-relays-obs-race` (looser: an acquire `add` on
the flag reads a failed release CAS's write, so the weak data accesses before the one and after the other do not race;
the model finds no fault, the literal text a race) and `litmus/memory/failed-atom-cas-concurrent-plain-load-races`
(stricter: `bad [race]`, clean under the literal text). -/
def writes : Bool := a matches .write .. | .fresh _ | .copy _ | .rmw ..

/-- The value it read. -/
@[simp] def rv? : Option Val := match a with
  | .read _ _ v | .nc v | .rmw _ _ _ v => some v
  | _ => none

def reads : Bool := a.rv?.isSome

/-- The scope of a strong access. -/
def scope? : Option Scope := match a with
  | .read (.strong _ s) .. | .write (.strong _ s) _ | .rmw (.strong _ s) .. => some s
  | _ => none

def acq : Bool := a matches .read (.strong .acquire _) .. | .rmw (.strong (.acquire, _) _) ..

def rel : Bool := a matches .write (.strong .release _) _ | .rmw (.strong (_, .release) _) ..

/-- The access is a step of an object's history: a test, wait or update whose code concerns an object (`Cond.obj`,
`Upd.obj`). -/
def obj : Bool := match a with
  | .read _ (.test c) _ | .read _ (.wait c) _ => c.obj
  | .rmw _ u _ _ => u.obj
  | _ => false

/-- The access blocks: it returns only on a value its condition holds of (`Exec.WaitsSatisfied`). -/
def blocks : Bool := a matches .read _ (.wait _) _ | .rmw _ _ (some (.wait _)) _

/-- An mbarrier query (PTX gives a `.relaxed` one no ordering, S:29944–29947). -/
def query : Bool := a matches .read _ (.test (.parity _)) _ | .read _ (.wait (.parity _)) _

/-- Which reads can support an acquire pattern, given its strength and order (`Exec.AcqPattern`).
Table 20's read operations are "All variants of ld instruction and atom
instruction (but not red instruction)" (S:6905–6908): a thread's read, and an `atom` read-modify-write (an atomic or
compare-and-swap update) that returns what it read. The read of an object's acquire operation counts too: an mbarrier
query (S:7176–7178; `Exec.HeadsAcquire` lets only a retry loop's wait head a pattern), and a barrier's wait, with
which an arrival synchronizes (S:7273–7276).

A unit's operand read is weak (`Instr.step`), so it cannot form the pattern. Exclude:
* an `ld.global.nc` read, to which the memory consistency model does not apply (S:6801–6803);
* any other read-modify-write: `red`, whose read heads no acquire pattern (S:7199–7202); an arrival at an mbarrier or
  a barrier (`bar.arrive` is only a source of the barrier's synchronization, S:7273–7274); and `mbarrier.inval`.

An arrive's token is an opaque state (S:29480–29483) that only a query reads for ordering, so an arrive returning a
token is not a read operation either. S:7151 makes `mbarrier.arrive.release` a release operation, a write side
(`Exec.RelPattern`); S:7176 makes the query the object's acquire operation; S:7186's strong reads are `ld` and `atom`;
and a `.relaxed` arrive "does not provide any memory ordering semantics" (S:29493–29494). -/
def readOp : Bool := match a with
  | .read .. => true
  | .rmw _ u (some _) _ => !u.obj
  | _ => false

/-- The read answers true on what it read. A value returned to the thread always does; a test or a wait does when its
condition holds of the value (only a true answer acquires, S:29940–29947). -/
def answers : Bool := match a with
  | .read _ (.test c) v | .read _ (.wait c) v | .rmw _ _ (some (.wait c)) v => c.eval v == some true
  | _ => true

/-- The access is defined on what it read (S:28747–28750, S:28813–28846). A value returned to the thread or fed to an
operand must be data, not an object's state, and a map read must give a map the copy can use (`AsyncOperand.map`). A
condition and an update must be defined on the value. A blocking update has already answered true to its condition
(`Exec.WaitsSatisfied`). -/
def defined : Bool := match a with
  | .read _ (.test c) v | .read _ (.wait c) v => (c.eval v).isSome
  | .read _ (.feed (.map _ ok)) _ => ok
  | .read _ _ v | .nc v => !v.obj
  | .rmw _ u _ v => (u.eval v).isSome
  | _ => true

/-- The operand its read feeds (PTX's pipelined pairs, S:41163–41194; `Exec.Pipe`). -/
def operand? : Option AsyncOperand := match a with
  | .read _ (.feed o) _ => some o
  | _ => none

/-- The access with the value it read set to `v`; an access that reads nothing is unchanged. -/
def withVal (v : Val) : Op R p := match a with
  | .read s u _ => .read s u v
  | .nc _ => .nc v
  | .rmw s u b _ => .rmw s u b v
  | o => o

/-- The access with its reference to another event renamed. -/
def mapR {R' : Type} (f : R → R') : Op R' p := match a with
  | .read s u v => .read s u v
  | .nc v => .nc v
  | .write s n => .write s n
  | .fresh c => .fresh c
  | .copy s => .copy (f s)
  | .rmw s u b v => .rmw s u b v

end Op

/-- A completion's signal on the mbarrier at `fp` (S:7226–7244), through the generic proxy (S:21285, S:21586, S:45135):
the update `u` of the object, having read `v`, as a release at cluster scope. PTX states the release for the bulk
copies' and `red.async`'s `complete_tx` (S:21326–21328, S:28156–28157); for an arrive-on and `st.async`'s complete-tx
it is D-CR's (`Exec.rel`). -/
def Access.signal {L R : Type} (fp : List L) (u : Upd) (v : Val) : Access L R .unit :=
  ⟨fp, .rmw (.strong (.relaxed, .release) .cluster) u none v⟩

/-- **What a thread's executed instruction contributes.** Each event is an access (with `Empty` references, since a
thread copies nothing), a fence, the issue of an asynchronous operation, a group commit, a completion wait, a lane's
meeting, or the thread's exit. A meeting at its warp's instance `m` (`Env.meet`) carries the lane's offer and the
instance it reads; it exchanges offers and waits for nothing, since the instance's word does the waiting
(`Step.syncEvs`). The exit (S:1666–1669) performs no access and arrives nowhere (S:6910–6917; D-EX at `Step.syncEvs`).
A register-only instruction contributes no event. -/
inductive Ev (L : Type)
  | acc (a : Access L Empty .thread)
  | fence (f : Fence)
  | issue (c : AsyncOp)
  | commitGroup (bulk : Bool)
  | asyncWait (d : AsyncWait)
  | meet (m : L) (o : Offer) (i : Offers)
  | exit
  deriving DecidableEq

/-- The locations a thread's event accesses: an access's footprint, or a meeting's instance. -/
def Ev.fp {L : Type} : Ev L → List L
  | .acc a => a.fp
  | .meet m .. => [m]
  | _ => []

/-- **An event of an execution**: location `l`'s initial value (S:6873–6876; leftover contents where nothing initialized
it); event `e` of thread `t` at stage `k` of its record `r` (events of one stage are unordered); or access `a` of the
unit that the issuing event `i` started (S:7226–7244). -/
inductive Event (I : Ids) (E : Type)
  | init (l : I.Loc) (v : Val)
  | own (t : I.Th) (r : I.Rec) (k : Nat) (e : Ev I.Loc)
  | unit (i : E) (a : Access I.Loc E .unit)

/-- **What a thread step emits**: its own events, stage by stage, and the accesses of each unit its issues start, one
list per issue. The `u`th list is the unit of stage 0's `u`th event, and a copy names its source by its position in its
unit's list. Work that lands at several CTAs is one unit per destination (a multicast copy, S:21295–21297; a multicast
`try_cancel`, S:30362–30365). -/
structure StepOut (L : Type) where
  own : List (List (Ev L))
  unit : List (List (Access L Nat .unit)) := []
  deriving DecidableEq

end Lachesis
