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

/-- The proxy an access goes through (S:7056–7066): generic, asynchronous, the tensormap proxy, through which a tile copy
reads its map (S:22297–22300), or the texture proxy, `ld.global.nc`'s (`Exec.proxy`). -/
inductive Proxy | generic | async | tensormap | texture
  deriving DecidableEq, Repr, Inhabited

/-! ## Identities -/

/-- **What the host program fixes about its launches**, PTX's kernel grids (S:7032–7040), beside each launch's own
layout: the launch each cluster belongs to, by number; the device each launch runs on; and each launch's prerequisite
launches (S:1712–1713), of two kinds: those that complete before it starts (`prereqs`; S:7284–7300), and those that may
still be in flight then, it being let start once they run `griddepcontrol.launch_dependents` (`inFlight`; S:28635–28639),
which its `griddepcontrol.wait` waits for (S:28645–28647). Launches are numbered in the order the host makes them, so a
prerequisite is an earlier one. What may be in flight when a launch starts is so for the launches after it too, as a task
of a stream follows all before it (S:7284–7292): a launch after it comes after those as well, and one that may start
before it ends may start before they do. The front ends admit no other host (`Front.Launches.Admits`), such as a graph
whose node follows only the launch that started early. By default there is one launch, on one device, with no
prerequisite.

The host also maps memory, and may map one memory at several addresses, "aliases" (S:6841–6843): a peer's buffer at the
address the peer gave it and at this rank's own. So a location a thread names is a byte at one of its addresses, and
`mapped` gives the byte itself and the number of the address; `none` by default, each byte at one address. Only global
memory has several. -/
structure HostProgram (Clu L : Type) where
  launch : Clu → Nat := fun _ => 0
  device : Nat → Nat := fun _ => 0
  prereqs : Nat → List Nat := fun _ => []
  inFlight : Nat → List Nat := fun _ => []
  mapped : Option (L → L × Nat) := none

/-- The number of the address through which an access of footprint `fp` names its bytes, its first byte's, as an access
names consecutive addresses, within one mapping; `none` where each byte has one address. -/
def HostProgram.address {Clu L : Type} (h : HostProgram Clu L) (fp : List L) : Option Nat :=
  h.mapped.bind fun f => fp.head?.map (f · |>.2)

/-- The identities an execution names, as types: threads, records (a thread's executed instructions), CTAs, clusters and
locations; and the launches they belong to (`HostProgram`), by default one. A location is a byte of memory, or the word
of a CTA barrier, of a cluster barrier's round or of a warp instance. The model compares identities only for equality.
`Prog.Launch` decides CTA and cluster equality to count participants. The checker numbers the identities
(`Check.NatIds`). -/
structure Ids where
  Th : Type
  Rec : Type
  Cta : Type
  Clu : Type
  Loc : Type
  host : HostProgram Clu Loc := {}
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
  b % k == 0 && b + k ≤ allocUnits &&
    t.sizes.zipIdx.all (fun (size, base) => min (b + k) (base + size) ≤ max b base)

/-- The allocator holds an allocation of `k` units at address `c`, its first column at lane 0 (S:38627–38641), so that
its first unit is `c / unitCols` (S:41467–41468). This is what a deallocation of `k` units at `c` frees ("taddr must
point to a previous Tensor Memory allocation", S:41454–41455; `Upd.eval`). -/
def TmemState.holds (t : TmemState) (c k : Nat) : Bool := c % unitCols == 0 && t.sizes[c / unitCols]? == some k

/-- What a location holds.

* `num`: data, a number.
* `leftover`: leftover contents. These are storage nothing initialized (`.shared` and `.local`, S:2915, S:4177–4179),
  what `mbarrier.inval` left (S:29201–29204), or what a Tensor Memory allocation grants (S:41445–41451). A read of
  leftover contents returns some number (`Exec.Returns`), and in `.local` and Tensor Memory it is a fault
  (`Exec.ReadsLeftover`).
* `mbar`: an mbarrier's state (S:28987–29027).
* `arrived`: the arrivals at a cluster barrier's round or at a warp instance (S:26909–26917, S:17324–17326).
* `bar`: a CTA barrier's state (S:26702–26710).
* `tmem`: the Tensor Memory allocators that one allocation takes from (S:41445–41512), a CTA's own, or both of a pair's,
  the even CTA's first (`Env.alloc`).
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
  | tmem (ts : List TmemState)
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
  | .tmem ts => ts.any (·.sizes.any (· != 0))
  | .wg _ a => a != 0
  | _ => false

/-- Units `b … b + k − 1` are free in every one of the allocators (`TmemState.fits`): an allocation takes one range in
them all (S:41000–41007, T761, T765). A value of another sort has no room. -/
def Val.fits (b k : Nat) : Val → Bool
  | .tmem ts => ts.all (·.fits b k)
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

/-- The value written over old value `x`, on operands `xs` as many as the operation has (`AtomOp.arity`, S:27537–27543). -/
def AtomOp.apply : AtomOp → Nat → List Nat → Nat
  | .alu o, x, ys => o.apply (x :: ys)
  | .exch, _, [b] => b
  | .cas, x, [b, c] => if x = b then c else x
  | .inc, x, [b] => if x ≥ b then 0 else x + 1
  | .dec, x, [b] => if x = 0 ∨ x > b then b else x - 1
  | _, x, _ => x

/-! ## Codes -/

/-- A condition that a read tests or waits for.

* `parity odd`: the mbarrier's phase of parity `odd` is complete, so the current phase has the other parity
  (S:29895–29914).
* `reached k`: a rendezvous word, a cluster barrier round's or a warp instance's, has `k` arrivals. `k` is the number of
  participants the launch gives, every one of which must arrive (S:26702–26706, S:26909–26917, S:17324–17326); an exit
  arrives nowhere (D-EX at `Step.syncEvs`).
* `past p`: the CTA barrier's phase `p` is complete (S:26702–26716).
* `exits body p back`: a recognized polling loop exits, its branch back not taken: run on the value read, in register 0,
  `body`, closed at the loop's start (`closeBody`), leaves in `p` a truth value other than `back`, the one on which the
  branch is taken (S:26343–26353).
* `room k`: an allocation of `k` units fits at some base (`Val.fits`, D-TA; `tcgen05.alloc` "blocks if the requested
  amount of Tensor Memory is not available", S:41445–41451). The B300 withheld a paired grant where the two CTAs had
  only complementary holes (T648, T658).
* `relinquished i`: the `i`-th CTA has relinquished its right to allocate, so its allocator's bound is 0
  (S:41509–41512; `TmemState`).
* `freed i c k`: the `i`-th CTA's allocation of `k` units at address `c` is freed, so its allocator no longer holds it
  (`TmemState.holds`). A deallocation ends the allocation it names (S:41452–41455, `Upd.eval`). -/
inductive Cond
  | parity (odd : Bool)
  | reached (k : Nat)
  | past (p : Nat)
  | exits (body : LoopBody Nat) (p : Nat) (back : Bool)
  | room (k : Nat)
  | relinquished (i : Nat)
  | freed (i c k : Nat)
  deriving DecidableEq, Repr

/-- A condition on an object's state. -/
def Cond.obj (c : Cond) : Bool := !(c matches .exits ..)

/-- One comparison of the value read with `n`, on `w` bits, signed when `sg` (`setp`, S:15697–15784). -/
def Cond.cmp (c : Cmp) (w : Nat) (sg : Bool) (n : Nat) (back : Bool) : Cond :=
  .exits [(.setp c w sg, 1, [.reg 0, .imm n])] 1 back

/-- The exit of a loop started at `s`: its poll puts a value in `d`, its body runs on it, and its branch back, `@p bra`
(`pos`) or `@!p bra`, is not taken. -/
def Cond.loop {R L : Type} [DecidableEq R] (env : Env R L) (s : TState R) (d : R) (body : LoopBody R) (p : R)
    (pos : Bool) : Option Cond := do
  pure (.exits (← closeBody env s [d] body) ((d :: body.map (·.2.1)).idxOf p) pos)

/-- The condition's one interpretation on a value. None where the condition is undefined on it (S:28747–28750): an
mbarrier query of a location holding no initialized mbarrier, a data test of an object's state, or a loop whose body is
undefined on the value (`runBody`). The allocator counts as relinquished where its bound is 0, which only a relinquish
leaves (S:41509–41512); this rests on a premise of the thread step, that an allocation's `k` is positive (`nUnits`). A
read of leftover contents returns a number (`Exec.Returns`), so a loop's exit is tested on a number.

Departure from PTX (choice, looser): D-FP. A parity test answers on any initialized object by the parity of its phase.
So on a fresh object (phase 0, no phase complete), parity 1 answers true. PTX's parity names "either the current phase
or the immediately preceding phase", and the waits are "valid only for" those two (S:29900–29914); a fresh object has no
preceding phase. And a wait on a state, an arrive's token, answers by the parity its bit 63 holds (`Phase.state`), a
state from another object or from no arrive included, where PTX has the state name the phase it was returned in
(S:29895–29898; within PTX's window the parity names the phase exactly). PTX: S:29895–29914. Basis: the machines answer
this way: parity (T1411, T772), and states, which name no phase, on the B300 and the H200 (T1404, T1417;
`hardware/ledger/decided.md`, F-mbarrier-10). Tests: `litmus/mbarrier/fresh-parity-zero-debt` (allowed). -/
def Cond.eval : Cond → Val → Option Bool
  | .parity odd, .mbar s => some (s.phase % 2 != (if odd then 1 else 0))
  | .reached k, .arrived n => some (decide (k ≤ n))
  | .past p, .bar s => some (decide (p < s.phase))
  | .exits body p back, .num x =>
    ((runBody closedVal (TState.set {} 0 x) body).bind (·.regs p)).map fun v => (v != 0) != back
  | .room k, v@(.tmem _) => some ((List.range allocUnits).any (v.fits · k))
  | .relinquished i, .tmem ts => ts[i]?.map (·.cap == 0)
  | .freed i c k, .tmem ts => ts[i]?.map (!·.holds c k)
  | _, _ => none

/-- An update that a read-modify-write makes, by a thread or a unit.

Data updates:
* `atom o xs k`: `atom`'s and `red`'s update of the `k`-byte value by `o` with operands `xs` (S:27533–27543), and a bulk
  reduction's update of one element (S:21477–21478).
* `cas xs k stay`: a compare-and-swap loop's first attempt, `cas` with operands `xs` on the `k`-byte value, or, where
  the loop leaves on the value read (`stay`), a write-back of that value. The loop's last attempt is `atom`'s `cas`.

Object updates:
* `mb arr tx`: an mbarrier step (`mbStep`) of `arr` arrivals and transaction delta `tx`. `mbarrier.arrive`, with or
  without `.expect_tx`, is an expect-tx of `tx` transactions followed by an arrive-on of count `n`, `.mb n tx`
  (S:28935–28961; with `.expect_tx` the count is 1, S:29452–29469). `mbarrier.expect_tx` is `.mb 0 tx`
  (S:28944–28946). A complete-tx, whether a bulk copy's (S:21281–21285, S:21326–21328) or the thread's
  `mbarrier.complete_tx` (S:29370–29377), is `.mb 0 (-tx)`. An arrive-on by `tcgen05.commit` or
  `cp.async.mbarrier.arrive` (S:45145–45148, S:7236–7239, S:29751–29756) is `.mb 1 0`.
* `mbInc`: the transaction that `cp.async.mbarrier.arrive` counts without `.noinc`, where PTX increments the pending
  count (S:29758–29764; D-CPTX, `Instr.cpArrive`).
* `inval`: `mbarrier.inval`, which ends the object and leaves its location's contents leftover (S:29201–29209).
* `rendezvousArrive`: an arrival at a cluster barrier's round or at a warp instance (S:26909–26917, S:17324–17326).
* `bar k x n w`: a CTA barrier arrival of weight `w` naming form `k` and contributing predicate `x`, at a phase of `n`
  threads (`BarState.arrive`).
* `alloc b k`, `dealloc i c k`, `relinquish i`: the Tensor Memory allocators' three operations, `tcgen05.alloc` of `k`
  units at unit `b` in all of them (S:41445–41451), and in the `i`-th CTA's `tcgen05.dealloc` of `k` units at address `c`
  (S:41452–41455) and `tcgen05.relinquish_alloc_permit` (S:41509–41512). The first two also update the cells they cover, granting and
  freeing them.
* `wg x b m`: a thread's `setmaxnreg` at line `x`, as bit `b` of its warpgroup's threads `m` that the launch holds
  (`Instr.setmaxnreg`). -/
inductive Upd
  | atom (o : AtomOp) (xs : List Nat) (k : Nat)
  | cas (xs : List Nat) (k : Nat) (stay : Cond)
  | mb (arr : Nat) (tx : Int)
  | mbInc
  | inval
  | rendezvousArrive
  | bar (k : Nat × Option AluOp) (x n w : Nat)
  | alloc (b k : Nat)
  | dealloc (i c k : Nat)
  | relinquish (i : Nat)
  | wg (x b m : Nat)
  deriving DecidableEq, Repr

namespace Upd

/-- The update is a step of an object's history. `mbarrier.inval` is not: it ends the object (S:29197–29209), as
`mbarrier.init`, which is no update, begins one. -/
def obj (u : Upd) : Bool := !(u matches .atom .. | .cas .. | .inval)

/-- An mbarrier step of `dArr` arrivals and `dTx` transactions. It is defined on an object where the arrivals are
pending and both the delta and the resulting tx-count are in range (S:28813–28846); on hardware, an arrive past zero
while transactions were awaited faulted the launch (T348).

Departure from PTX (stricter): D-TXP. A transaction delta is undefined where the machines do not apply it as PTX's one
addition: outside ±(2^20 − 1) (`MbState.txOk dTx`), or taking a positive tx-count below zero and leaving no arrival
pending. First, PTX's Table 43 bounds only the tx-count, and the count operand is an unsigned 32-bit integer
(S:28840–28844, S:29289, S:29372, S:29467); on the B300 and the H200, a launch failed when it contained an `expect_tx`
of 2·(2^20 − 1) − 1 from a tx-count of −(2^20 − 1), or a `complete_tx` of as much from +(2^20 − 1) (T1144). The
production kernels' largest is 77,824. Second, PTX performs a bulk copy's complete-tx as one operation on the bytes
copied (S:21281–21283) and lets the tx-count run negative (S:28813–28846). PTX: S:21281–21283, S:28840–28844,
S:28996–29002, S:29289, S:29372, S:29467. Basis: the B300 applies a copy's complete-tx in pieces as its bytes land. So a
phase with no arrival pending completes mid-copy, where the tx-count passes zero, and the rest of the copy lands in the
next phase: with a 256-byte copy under an `arrive.expect_tx` of 128, phase 0 completed before the copy ended in 4,397 to
4,608 of 9,472 trials per configuration (T1318). A pending arrival holds the phase open whatever the count passes: of 27
million phases whose count passed zero from above, none ended early with an arrival pending, and 31 % did without it
(T1770). Within the counts' ranges, a complete-tx is defined exactly where its pieces leave what the whole leaves
(`Tests/Mbar.lean`, `defined_iff_pieces_agree`), and where a phase can end mid-copy, the whole updates in the order that
lands the copy last are bad (`copies_last_bad`). In each production kernel that completes transactions, a phase carries
one `expect_tx`, of the bytes its copies deliver, and no `mbarrier.complete_tx`. The count is then at most zero until
that expect, and within `[0, E]` after it, so no copy takes it below zero from above. FlashInfer's Mega MoE has two
warps announce their own bytes in one phase, each by its arrival. The later one's copies may land before its
announcement and take the count, for a tile of 240 rows, from 16,384 to −512 while its arrival is pending. Tests:
`litmus/open-faults/t1318-piecewise-complete-tx-midcopy-phase0-allowed`,
`litmus/mbarrier/two-announcements-later-copy-lands-first-clean`, `copy-past-count-plain-arrival-first-bad`. -/
def mbStep (dArr : Nat) (dTx : Int) : Val → Option Val
  | .mbar s => if dArr ≤ s.pending ∧ MbState.txOk dTx ∧ MbState.txOk (s.tx + dTx) ∧
      (s.tx ≤ 0 ∨ 0 ≤ s.tx + dTx ∨ dArr < s.pending) then
      some (.mbar (s.step dArr dTx)) else none
  | _ => none

/-- The update's one interpretation on the value read. None where the update is undefined on it (S:28747–28750).

* A read of leftover contents returns a number (`Exec.Returns`), so a data update is defined on whatever it reads, but
  for a compare-and-swap loop's on a number its test is undefined on.
* The pending count's increment counts as one transaction (D-CPTX, `Instr.cpArrive`). It is defined only where the
  count it reads plus 1 stays within 2^20 − 1 (S:28834–28838, S:29761–29764: "should not exceed the limit … Otherwise,
  the behavior is undefined").
* An allocation takes its units, and its size bounds the next allocation (`cap`). It is undefined past the bound: after
  the CTA relinquished the right to allocate ("it is illegal for a CTA to perform tcgen05.alloc after any of its
  constituent threads execute tcgen05.relinquish_alloc_permit", S:41509–41512), or when it is larger than the CTA's
  last allocation ("should not increase", S:41469–41470). PTX ISA 9.5, newer than the text cited here, states it
  outright: "Increasing the number of columns between two allocations results in undefined behavior"
  (`litmus/tcgen05/alloc-larger-after-smaller-is-bad`). Premise of the thread step: the units fit what the allocation
  read (`Val.fits`). On a cell that no allocation holds, the allocation is the cell's grant and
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
and the proved hand-off kernel frees its own 32 columns the same way (`Proofs/Small/MmaHandoff/Kernel.lean` of the first release).

The allocator's blocking orders no memory between one warp's free and another's grant (D-TL, at `Step.tcStep`). Tests:
`litmus/tcgen05/alloc-256-after-other-warp-free-of-512`, `alloc-512-after-other-warp-free-of-512-clean`.
-/
def eval : Upd → Val → Option Val
  | .atom o xs k, .num x => some (.num (o.apply (x % 2 ^ (8 * k)) xs % 2 ^ (8 * k)))
  | .cas xs k stay, .num x =>
    let x' := x % 2 ^ (8 * k)
    (stay.eval (.num x')).map fun leaves => .num (if leaves then x' else AtomOp.apply .cas x' xs)
  | .mb a tx, v => mbStep a tx v
  | .mbInc, .mbar s => if s.pending + 1 < 2 ^ 20 then mbStep 0 1 (.mbar s) else none
  | .inval, .mbar _ => some .leftover
  | .rendezvousArrive, .arrived n => some (.arrived (n + 1))
  | .bar k x n w, .bar s => (s.arrive k x n w).map .bar
  | .alloc b k, .tmem ts => if ts.all (k ≤ ·.cap) then some (.tmem (ts.map fun t => ⟨t.sizes.set b k, k⟩)) else none
  | .alloc _ _, .unheld => some .leftover
  | .dealloc i c k, .tmem ts => if ts[i]?.any (·.holds c k) then
      some (.tmem (ts.modify i fun t => { t with sizes := t.sizes.set (c / unitCols) 0 })) else none
  | .dealloc .., .num _ => some .unheld
  | .relinquish i, .tmem ts => some (.tmem (ts.modify i ({ · with cap := 0 })))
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
or a loop's first attempt (`test`, S:29940–29947); to the condition the thread waits for (`wait`: a recognized loop, a
barrier wait, an allocation); or to its unit's operand `o` (`feed`; PTX keys pipelines by operand, S:41167–41194). -/
inductive Use : Perf → Type
  | ret : Use .thread
  | test (c : Cond) : Use .thread
  | wait (c : Cond) : Use .thread
  | feed (o : AsyncOperand) : Use .unit
  deriving DecidableEq, Repr

/-- What an access does to its footprint (S:6829–6830), by performer, with its strength (S:6929–6958).

* `read`: a read, where its value goes, and the value it read.
* `nc`: a thread's `ld.global.nc` read, a weak read in the texture proxy (S:6802, S:7059; D-NC, `Exec.proxy`).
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
* an `ld.global.nc` read, which is weak (`Op.nc`);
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
operand must be data, not an object's state. A condition and an update must be defined on the value. A blocking update has already answered true to its condition
(`Exec.WaitsSatisfied`). -/
def defined : Bool := match a with
  | .read _ (.test c) v | .read _ (.wait c) v => (c.eval v).isSome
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
thread copies nothing), a fence, the issue of an asynchronous operation, a group commit, a `launch_dependents`, which
says whether it was its CTA's first, a completion wait, a lane's meeting, or the thread's exit. A meeting at its warp's instance `m` (`Env.meet`) carries the lane's offer and the
instance it reads; it exchanges offers and waits for nothing, since the instance's word does the waiting
(`Step.syncEvs`). The exit (S:1666–1669) performs no access and arrives nowhere (S:6910–6917; D-EX at `Step.syncEvs`).
A line that fails issues `fail` last (`Fails`): an execution that has one is wrong (`Exec.Failed`).
A register-only instruction contributes no event. -/
inductive Ev (L : Type)
  | acc (a : Access L Empty .thread)
  | fence (f : Fence)
  | issue (c : AsyncOp)
  | commitGroup (bulk : Bool)
  | launchDependents (first : Bool)
  | asyncWait (d : AsyncWait)
  | meet (m : L) (o : Offer) (i : Offers)
  | exit
  | fail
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
