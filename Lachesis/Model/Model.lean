import Model.Event
import Mathlib.Logic.Relation

/-!
# The memory model

An execution (`Exec`) is a single structure: the events of one run, with reads-from, coherence and the Fence-SC order
as fields. Program order, synchronization, causality and time are definitions over it, and identities are types
(`Ids`), as in TensorLean's `PTXGraph`. Definitions read what an access does through one lookup (`acc?`), whoever
performs it; a few, such as `ScFence`, match the event itself.

**Causality** is PTX's causality order over base causality (`BaseCause`): the transitive closure of program order and
synchronization. Some of PTX's orders are only for some operations: a restricted fence orders its class, a completion the
work it completes. So each step says which operation it carries (`Carries`), and an operation precedes what the steps
carrying it reach, from itself or from its completion (`BaseCause`). Program order leaves out the pairs the model leaves unordered for `tcgen05`
(`CausalPo`). Its fences carry `tcgen05` operations to and from ordinary synchronization, a `tcgen05.commit`'s
arrive-on is a release, and `tcgen05` has a synchronization of its own (`TcSync`): its fences compose with morally
strong accesses a waiting read observes, relaxed ones included, to order one thread's Tensor Memory accesses before
another's. Proxy preservation (`ProxyPreserved`) keeps it between two generic accesses and within one proxy and CTA; any
other access crosses to the generic proxy, or from it, by a proxy fence in its own CTA or its own completion, and two
addresses of one location are as two proxies, crossed by a `fence.proxy.alias`. The end of a launch crosses for all its
work, into a launch that waited for it.

**Memory is bytes.** PTX's unit of storage is the byte (S:6815), and a memory instruction acts on every byte of its
location, the range from its address to its data type's size (S:6819–6830). So a location (`Ids.Loc`) is one byte,
and an access's footprint (`Exec.fp`) is the bytes it covers, least significant first (D-LE). Reads-from is per byte
(S:7389–7390). Single-copy atomicity (S:7419–7427), which sequential consistency per location gives (`ScPerLoc`), keeps
a read atomic with a write from mixing that write's bytes with older ones. Coherence (`co`, S:7373–7377) orders overlapping writes; D-TOT makes it total on them.
Objects such as mbarriers are locations too, so reads-from and coherence order their steps.

**Judgments.** An execution is `Admitted` when it is well formed, answers each blocking access and satisfies PTX's
axioms; for No Thin Air what a wait holds is a dependency, so nothing waits for itself (`NoThinAir`). It is `Faulty`
when something it does goes wrong (`Wrong`: a race, a read of private memory nobody wrote, an undefined access, among others) or
an obligation at its end is unmet (a remote access outside its CTA's lifetime, Tensor Memory left allocated). `HangAt`
states where an execution can stop for good with a thread not ended.

Departure from PTX (premise, looser): D-LE. Bytes are little-endian: a value's `i`th byte holds its bits `8i … 8i+7`
(`Val.part`) and lies at the access's address plus `i` (`Env.bytes`). So a read of part of a wider write returns the
bits of that significance. PTX: S:6815–6830 (bytes, addresses and locations, with no byte order). Basis: the GPUs are
little-endian (T1155).
-/

namespace Lachesis

set_option linter.unusedSectionVars false

/-- The event with its references to events renamed. -/
def Event.mapE {I : Ids} {E E' : Type} (f : E → E') : Event I E → Event I E'
  | .init l v => .init l v
  | .own t r k e => .own t r k e
  | .unit i a => .unit (f i) ⟨a.fp, a.op.mapR f⟩

/-! ## The execution -/

/-- An execution: its events, each thread's run as an order on its records, reads-from per byte, coherence, the
Fence-SC order, and the layout: each thread's CTA, each CTA's cluster, each location's space and home CTA, and what
each `try_cancel` response says. -/
structure Exec (I : Ids) (E : Type) where
  ev : E → Event I E
  /-- A thread's run: `ro r r'` when record `r` comes before record `r'`. -/
  ro : I.Rec → I.Rec → Prop
  /-- `rf w l r`: `r` returns byte `l` from `w` (S:7389–7390). -/
  rf : E → I.Loc → E → Prop
  /-- `co a b`: write `a` precedes overlapping write `b` in coherence order (S:7373–7377). -/
  co : E → E → Prop
  /-- `sc a b`: `fence.sc` `a` precedes `fence.sc` `b` in the Fence-SC order, "determined at runtime" (S:7261–7262). -/
  sc : E → E → Prop
  /-- Each thread's CTA and each CTA's cluster. -/
  cta : I.Th → I.Cta
  clu : I.Cta → I.Clu
  space : I.Loc → Space
  /-- The CTA whose shared memory holds a location. -/
  home : I.Loc → I.Cta
  /-- What a `try_cancel`'s response says (`Prog.answer`): `none`, no response of this launch; `some none`, the request
  failed; `some (some c)`, it cancelled cluster `c`. -/
  answer : Nat → Option (Option I.Clu)

namespace Exec

variable {I : Ids} {E : Type} (G : Exec I E)

/-! ## Events

Objects are locations. An mbarrier is its bytes (`Env.mbar`); a CTA barrier's word, a cluster barrier round's word, a
warp collective's instance and a Tensor Memory cell are one location each. The front end's loads, stores and atomics
name variables' bytes, never one of these words. An object's state is not a number: its bytes carry no byte value, and
a read of any of them returns the state (`Returns`). Only `Returns` and `Invalid` ask whether a written value is an
object's state (`Val.obj`). A rendezvous, a barrier's or a warp collective's, is a word its participants' arrivals
count and its returns wait on. Arrivals are read-modify-writes in coherence order (`RmwAfterSource`, `ScPerLoc`), a return is a blocking
read that answers true (`WaitsSatisfied`), and a hang is a wait whose condition fails on the last count (`HangAt`).
There is no separate rendezvous relation.

A Tensor Memory access (`tcgen05.ld`, `st`, `cp`, `mma`) is its thread's unit work: a `ld` or `st` is one access per
register's cell, a `cp` or `mma` one access per operand over its cells. A CTA's Tensor Memory allocator, or a pair's
two together, is one location (`Env.alloc`) whose state is an object's (`TmemState`: each allocation's units and the bound on the next).
`tcgen05.alloc` makes a blocking read-modify-write of it, which waits for room and takes units the thread step chooses
among the free size-aligned ranges (D-TA). `dealloc` and `relinquish_alloc_permit` are read-modify-writes too. The
allocator's state is no data and its operations are weak, so they order no memory; in program order they are
synchronous `tcgen05` events (`tcgen05`), an allocation's address store an ordinary one, and a paired grant is carried
to the peer CTA's lane that performs it too (`Joins`). A
grant and a free are also accesses of the cells they cover (`Step.tcStep`, `Env.span`): a
cell no allocation holds is an object's state (`Val.unheld`), a grant leaves leftover contents, and a free leaves the
cells unheld. So the general rules decide the allocator's consequences: a Tensor Memory access of an unheld cell is
`Invalid`, a read of a fresh grant is `ReadsLeftover`, a grant or free that no order separates from a data access of
its cells is a `Race`, an allocator operation PTX leaves undefined is `Invalid` (`Upd.eval`), and memory held at the end
is a `Leak`. Grants and frees of one footprint are atomic with each other (`AtomicWith`).
-/

/-- The access an event performs, a thread's or an asynchronous unit's; its bytes are `fp`. -/
def acc? (e : E) : Option (Σ p, Op E p) := match G.ev e with
  | .own _ _ _ (.acc a) => some ⟨.thread, a.op.mapR Empty.elim⟩
  | .unit _ a => some ⟨.unit, a.op⟩
  | _ => none

/-- The footprint: an access's bytes, least significant first, whichever of their addresses it names them by
(`HostProgram.mapped`); a meeting's instance; an initial value's location. -/
def fp (e : E) : List I.Loc := match G.ev e with
  | .init l _ => [l]
  | .own _ _ _ x => match I.host.mapped with | none => x.fp | some f => x.fp.map (f · |>.1)
  | .unit _ a => match I.host.mapped with | none => a.fp | some f => a.fp.map (f · |>.1)

/-- The number of the address by which an event names its bytes, as a byte may have several (`HostProgram.address`). -/
def address (e : E) : Option Nat := match G.ev e with
  | .init .. => none
  | .own _ _ _ x => I.host.address x.fp
  | .unit _ a => I.host.address a.fp

/-- `e`'s footprint holds location `l`. -/
def In (e : E) (l : I.Loc) : Prop := l ∈ G.fp e
/-- Two events overlap: their footprints share a location (S:6836–6837). -/
def Overlap (a b : E) : Prop := ∃ l, G.In a l ∧ G.In b l
/-- Two events overlap completely: their footprints hold the same locations (S:6837–6838). -/
def SameFp (a b : E) : Prop := ∀ l, G.In a l ↔ G.In b l

def Reads (e : E) : Prop := (G.acc? e).any (·.2.reads)

/-- A write: an initial value (S:6873–6876) or an access that writes. -/
def Writes (e : E) : Prop := match G.ev e with
  | .init .. => True
  | _ => (G.acc? e).any (·.2.writes)

def IsMemOp (e : E) : Prop := G.Reads e ∨ G.Writes e
def IsInit (e : E) : Prop := ∃ l v, G.ev e = .init l v
def IsThread (e : E) : Prop := ∃ t r k x, G.ev e = .own t r k x

/-- The issue that started the unit performing `e`. -/
def issueOf (e : E) : Option E := match G.ev e with
  | .unit i _ => some i
  | _ => none

/-- What issuing event `i` started. -/
def asyncOp (i : E) : Option AsyncOp := match G.ev i with
  | .own _ _ _ (.issue c) => some c
  | _ => none

/-- The thread on whose behalf `e` acts: its own, or its unit's issuer's. -/
def thOf (e : E) : Option I.Th := match G.ev e with
  | .own t .. => some t
  | .unit i _ => match G.ev i with
    | .own t .. => some t
    | _ => none
  | .init .. => none

/-- The CTA where an event is performed. A unit's access to shared memory is performed in the CTA whose shared memory
holds its bytes (`home` of its first shared byte). Any other event is performed in its thread's CTA; a unit's access
to global or Tensor Memory, in its issuer's. An initial value is performed in its location's home. Reading the first
shared byte suffices by a premise of the front end: an access's shared bytes lie in one CTA's shared memory, since each
byte is placed in the CTA its address names (`Vars.locateIn`), and one access could reach two CTAs only if a CTA's
variables filled its whole 2^24-byte part of the window (`ctaSharedWindow`).

A unit's access has no executing thread. A completion's signal "is triggered by the system on the mbarrier object"
(S:45132–45134; the complete-tx likewise, S:21326–21328), and a copy's bytes land in the memory its destination names.
Yet the scope rule names "the thread executing the other operation" (S:7103–7104), and proxy preservation an access
"performed ... by the same thread block" (S:7350–7351). Where the text is this thin, the model reads such an access
liberally, as performed in the CTA whose shared memory it reaches. So a wait on an mbarrier, always its own CTA's
(S:29863–29875), covers the signal at any scope. Once the phase completes, "all threads participating in that mbarrier
object can access the result of the asynchronous operations" (S:20688–20691), the waiting CTA's own asynchronous reads
of the bytes included (`ProxyPreserved`). Global memory has no CTA, so an access there stays its issuer's.

A signal carries its unit's own accesses or the work it reports (`AloneBefore`), never its issuer's earlier instructions
(S:7240–7244), which reach no signal in base causality. The CTA a unit acts for, which lifetimes read, is
`originCta`. A unit's read, write or copy is never strong (`strong`); a bulk reduction's strong read-modify-writes are
global, so they stay their issuer's, as does a `red.async`'s `.release` one, while its `.relaxed.cluster` one, at
cluster scope, has the same cluster wherever it is performed. Of a unit's shared-memory events, only its signal's
place matters to moral strength.

On the B300 the records agree with this reading. A peer's bulk copy read after the receiver's `.acquire.cta` or default
wait loop was never stale, where a read after the issue alone was stale in nearly every tile (T1475). Paired MMAs and
`tcgen05.ld`s after a default wait on a peer's multicast copy or commit saw no stale cell (T649, T947), and a
`tcgen05.commit.cta_group::1` routed to a peer CTA's barrier was seen by an `.acquire.cta` wait there (T1479, D-CR).

Departure from PTX (looser): D-PLACE. A peer CTA's bulk copy into this CTA's shared memory counts as performed by this
CTA, as does a paired MMA's read of this CTA's bytes issued in its peer. Proxy preservation's same-block clause
(S:7350–7351) then orders the copy after this CTA's own asynchronous read of the same bytes, or the paired read, that
base causality orders before it (`ProxyPreserved`). PTX states this order for a read after a
write (S:20688–20691), not for a write after a read: if "the same thread block" means the issuing CTA, the two
accesses race (S:7116–7119). Global and Tensor Memory accesses stay with the issuing CTA. PTX: S:7350–7351. Basis:
hardware. On the B300 and the H200, a peer's bulk copy that overwrote bytes this CTA's bulk store had read, after
`cp.async.bulk.wait_group.read 0` and a cluster-scope release the peer acquired, with no proxy fence between, never
reached the stored data (0 of 24,576 and 0 of 23,040 trials, T5015). With `.read 1`, which waits for no group there,
it reached the stored data in every trial. On the B300, after a paired MMA's multicast commit was waited for, a
multicast bulk refill by a CTA outside the pair (T1032), the odd CTA's own bulk refill (T676) and each CTA's tensor
refill of the other's operand (T1840) never reached the operand the MMAs read, where refills started at the MMAs' issue
did. Tests:
`litmus/async/bulk-store-read-0-handback-dsmem-overwrite-not-in-copy`,
`litmus/async/bulk-store-read-1-handback-dsmem-overwrite-reaches`. -/
def ctaOf (e : E) : I.Cta := match G.ev e, G.thOf e with
  | .unit _ a, some t => ((a.fp.find? (G.space · = .shared)).map G.home).getD (G.cta t)
  | _, some t => G.cta t
  | .init l _, none => G.home l
  | _, none => default

def cluOf (e : E) : I.Clu := G.clu (G.ctaOf e)

/-- The launch, and the device, on which an event is performed (S:7032–7034). -/
def launchAt (e : E) : Nat := I.host.launch (G.cluOf e)
def deviceOf (e : E) : Nat := I.host.device (G.launchAt e)

/-- The CTA on whose behalf `y` acts: its own, or for a unit's event its issue's. -/
def originCta (y : E) : I.Cta := match G.ev y with
  | .unit i _ => G.ctaOf i
  | _ => G.ctaOf y

/-- The value an event read (`num 0` where it reads nothing). -/
def rv (e : E) : Val := ((G.acc? e).bind (·.2.rv?)).getD (.num 0)

/-- The scope of a strong operation or of a fence of the release and acquire patterns; `none` for every other event.
An access's scope is its strength's, and a completion's signal has cluster scope (S:21326–21328, S:29490–29491, D-CR).
A restricted fence is at cluster scope (S:26983–26998, S:27056–27058). -/
def scope? (e : E) : Option Scope := match G.ev e with
  | .own _ _ _ (.fence (.thread _ s)) => some s
  | .own _ _ _ (.fence (.restricted _)) => some .cluster
  | _ => (G.acc? e).bind (·.2.scope?)

/-- A strong operation or a fence of the release and acquire patterns (`scope?`). -/
def strong (e : E) : Bool := (G.scope? e).isSome

/-- An event with release semantics, which can head a release pattern (S:7147–7170): a release access; a release,
acquire-release or `fence.sc` memory fence (S:6937); a restricted release (`Restrict`), the uni-directional proxy
release among them, which synchronizes as "fences with .release or .acquire semantics do", unlike a bi-directional
proxy fence (S:27092–27094); or a completion's signal, either a `complete_tx`, which releases at cluster scope
(S:21326–21328), or an arrive-on (D-CR).

Departure from PTX (looser): D-CR. The arrive-on a completion signals, and `st.async`'s complete-tx, are releases at
cluster scope (`scope?`). So an acquiring wait that reads one synchronizes with it, and through the completion
(`AloneBefore`) it carries the work the unit tracks. It does not carry the issuer's earlier
instructions (S:7240–7244): those reach the waiter only through a release pattern before the issue, a release fence
followed by the signal, and never through a `cp.async.mbarrier.arrive`'s signal (`RelPattern`, S:7162–7165). PTX gives a
`tcgen05.commit`'s arrive-on only its scope (S:45145–45148), a `cp.async.mbarrier.arrive`'s neither (S:29751–29756), and
`st.async`'s complete-tx no semantics (S:18602–18607, S:18615), where an `mbarrier.arrive` releases by default
(S:29488–29491) and the bulk copies' and `red.async`'s complete-tx release at `.cluster` scope (S:21326–21328,
S:28156–28157). PTX: S:45145–45148, S:29751–29756, S:18602–18607. Basis: hardware, provisional: one B300, with ptxas
12.9 and 13.3. A peer CTA's `st.async` stores, read after the receiver's `.cta` wait loop (default, `.acquire.cta`,
`.relaxed.cta` then `fence.acquire.cta`; T1477) or its `.relaxed.cluster` or `.acquire.cluster` loop (T1680, 2- and
16-CTA clusters), were never stale, while reads behind a signal sent before the stores were, under network contention at
the landing's edge; the stores land before the complete-tx, so these zeros may reflect delay rather than order. The
issuer's weak global store before its `st.async` was read stale after an `.acquire.cluster` wait (T1680, 10 of
280,800,000 reads). A reader that acquired the commit's barrier directly, through a release-acquire relay, or through a
commit routed to a peer CTA's barrier, at cluster scope or with an `.acquire.cta` wait there, never read the tracked
MMA's write stale (T1463, T1479). The commit arrives at or after the MMA's completion, so these zeros may reflect delay
rather than order. The records also show what the arrive-on does not carry: an empty routed commit did not publish its
issuer's earlier stores (T1463), and with `tcgen05.fence::after_thread_sync` before the commit it neither published
the issuer's weak or `.relaxed.gpu` stores nor ordered its `.relaxed.gpu` loads before the waiter's later store
(T1548), as a release composed with the fence's order (S:41264–41265) would (`AloneBefore`). For
`cp.async.mbarrier.arrive`, an acquiring wait's true answer is PTX's own order on the copies the CTA's participating
threads requested before it (S:29963–29965), so the departure there is the cluster scope alone. Open: the records test
commits only.

Departure from PTX (choice, looser): D-SC. `fence.sc`, and `membar`, which the front end reads as it (`Front.membar`),
is both a release and an acquire fence of the patterns, here and in `acq`. The patterns name "a release or
acquire-release memory fence" (S:7157–7160) and "an acquire memory fence" (S:7184–7186), and Table 20 lists `fence.sc`
beside `fence.acq_rel` (S:6937), but PTX never says whether `fence.sc`, the stronger fence (S:27036–27044,
S:7651–7660), is one. PTX: S:7157–7160, S:7184–7186, S:6937. Basis: the PTX Writers Guide to Interoperability, which
PTX names (S:1605–1607), gives the atomics ABI
(docs.nvidia.com/cuda/ptx-writers-guide-to-interoperability/atomic-abi.html). It maps C++'s `seq_cst` fence, itself a
release and an acquire fence, to `fence.sc`, and a `seq_cst` store to `fence.sc; st.relaxed`, and calls the mapping
proven correct. That needs `fence.sc` to head both patterns. T1577 tested each half on the B300 at GPU scope. Tests:
`litmus/fences/lone-fence-sc-gpu-release-pattern-mp-clean` (the release half: the model forbids the stale load, which
the narrow reading admits) and `litmus/fences/lone-fence-sc-with-release-store-races` (the acquire half: the model
finds no fault, where on the narrow reading the two weak accesses race). -/
def rel (e : E) : Bool := match G.ev e with
  | .own _ _ _ (.fence (.thread o _)) => o != .acquire
  | .own _ _ _ (.fence (.restricted c)) => !(c matches .sharedCluster _)
  | _ => (G.acc? e).any (·.2.rel)

/-- An event with acquire semantics, which can end an acquire pattern (S:7174–7202): an acquire access, an
acquire, acquire-release or `fence.sc` memory fence (S:6937; `fence.sc` by D-SC, at `rel`), or a restricted acquire
(`Restrict`). -/
def acq (e : E) : Bool := match G.ev e with
  | .own _ _ _ (.fence (.thread o _)) => o != .release
  | .own _ _ _ (.fence (.restricted c)) => (c matches .sharedCluster _)
  | _ => (G.acc? e).any (·.2.acq)

/-- A `fence.sc`, which the Fence-SC order relates (S:7261–7262). -/
def ScFence (e : E) : Prop := ∃ t r k s, G.ev e = .own t r k (.fence (.thread .sc s))

/-- A step of an object's one history (`Op.obj`). -/
def obj (e : E) : Bool := (G.acc? e).any (·.2.obj)

/-- A blocking access (`Op.blocks`). -/
def blocks (e : E) : Bool := (G.acc? e).any (·.2.blocks)

/-- A read-modify-write's update. -/
def upd? (e : E) : Option Upd := match G.acc? e with
  | some ⟨_, .rmw _ u _ _⟩ => some u
  | _ => none

/-- The operand a unit's read feeds (`Op.operand?`). -/
def operand? (e : E) : Option AsyncOperand := (G.acc? e).bind (·.2.operand?)

/-- `u` is the work of the unit issue `i` started, and `i` issued `c`. -/
def Issued (u i : E) (c : AsyncOp) : Prop := G.issueOf u = some i ∧ G.asyncOp i = some c

/-- Two events of one unit: the work of one issue at one destination, so a multicast has one unit per destination.
Where each event is performed is `ctaOf`'s: a copy's source read at its issuer, its write and signal where they land. -/
def SameUnit (a b : E) : Prop := ∃ i, G.issueOf a = some i ∧ G.issueOf b = some i

/-- An event's proxy. A body access of an asynchronous-proxy operation is in the asynchronous proxy unless it
touches Tensor Memory; every other event is generic (S:7056–7066). An mbarrier signal reaches its object through the
generic proxy (S:45135). PTX names the asynchronous proxy for a `tcgen05.mma`'s and a `tcgen05.cp`'s shared-memory
accesses (S:41415–41416), not for their Tensor Memory accesses, and memory operations use the generic method "unless
otherwise specified" (S:7055–7057). So a Tensor Memory access shares one proxy with the allocator's grants and frees,
which are accesses of the cells too (`Step.tcStep`). A tile copy's read of a map in memory is in the tensormap proxy
(S:22297–22300; `AsyncOperand.map`). An `ld.global.nc` is a texture access (S:6802), another method than the generic one
(S:7059).

Departure from PTX (choice, both): D-NC. An `ld.global.nc` reads through a proxy that only a launch's start and end
cross: what reaches its launch's start is ordered before it (`ProxyFence`), and it is ordered before what the end of its
launch reaches (`Surfaces`, `MadeVisible`). A write of its bytes ordered neither way races with it (`Race`), its own
launch's included. PTX puts the load outside its memory model (S:6801–6803), and lets it "cache in non-coherent
read-only cache" (S:18106–18107). So the race is stricter: PTX calls no such program faulty. The order is looser: the starts and
ends of launches cross every proxy but the tensormap's (S:7284–7316), but in a model that "does not apply" to the load.
PTX: S:6801–6803, S:18104–18107. Basis: hardware. Where an SM had cached the line before another launch's write, a load of
a launch started after that one ended never read the old value, in a stream, after an event or in a graph (T664, T874:
B300, H200, A100; bulk writes, T699, T714: B300, H200), where a load after a flag alone always did. Nothing inside a
launch orders the load, as ptxas moves it: before a `griddepcontrol.wait` of its own thread (T1870: 587,853 of 588,000
loads old on the B300, plain ones never), a CTA barrier or an acquire (T132), and after a later release store (T074). A
wait does tell its launch that another has ended, that one's loads included. Not run: a start early towards one launch
that the host orders after the writer, which the B300's driver only made once that launch had ended (T1871; where the
running launch had waited for the writer, 0 of 147,000 old, B300); launches on two devices, memory of a peer device, a
write only heard of before the start. Tests:
`litmus/launches/*nc-load*`, `litmus/memory/nc-*`. -/
def proxy (e : E) : Proxy := match G.ev e with
  | .own _ _ _ (.acc ⟨_, .nc _⟩) => .texture
  | .unit i a =>
    if a.op.operand? matches some (.map ..) then .tensormap
    else if !a.op.obj && (G.asyncOp i).any AsyncOp.asyncProxy && a.fp.all (G.space · != .tmem) then .async else .generic
  | _ => .generic

/-- The value a write writes: its number, a fresh object, its update of what it read, or what its source read. Where
the update is undefined, it is what the write read, and the access is `Invalid`. -/
def wv (w : E) : Val := match G.ev w, G.acc? w with
  | .init _ v, _ => v
  | _, some ⟨_, .write _ n⟩ => .num n
  | _, some ⟨_, .fresh c⟩ => .mbar (MbState.fresh c.1)
  | _, some ⟨_, .rmw _ u _ v⟩ => (u.eval v).getD v
  | _, some ⟨_, .copy s⟩ => G.rv s
  | _, _ => .num 0

/-- `v` is a value that a read of footprint `fp` can return when it reads each location `l` from a write `w` with
`src w l` (S:7389–7390).
* If it reads an object's state, it returns one such state. The state has no bytes, and only the object's operations
  are defined on it (S:28749–28750), so any other access that reads it is undefined (`Invalid`).
* Otherwise it returns a number below 2 to the footprint's total width. A location holds `Space.bits` bits: a byte 8,
  memory being a sequence of bytes (S:6815–6817); a Tensor Memory cell 32 (S:38618–38619), since a Tensor Memory
  address names a 32-bit cell, not bytes (S:38617–38640). Each slice (`Val.part`) it reads from a number is that
  number's slice, placed at the location's own significance in the read. So an MMA's operand may read a copy's bytes at
  another significance, or one byte twice (`Env.mmaReads`).

Slice `i` lies at bit `w·i` for the slice width `w`. This agrees with the total width because every footprint the
front end and the steps build has one slice width: all bytes or all Tensor Memory cells, an MMA reading each operand
separately (`Env.mmaReads`). Leftover contents are some number (S:4177–4179; T651 saw an unwritten shared load return
a leftover word) and give no slice, so a location read from them may hold any slice, each read its own (D-LO). A read of
them returns a number, never an object's state; in `.local` and Tensor Memory it is a fault (`ReadsLeftover`). -/
def Returns (src : E → I.Loc → Prop) (fp : List I.Loc) (v : Val) : Prop :=
  (v.obj ∧ ∃ w l, src w l ∧ v = G.wv w) ∨
  (∃ n, v = .num n ∧ n < 2 ^ (fp.map fun l => (G.space l).bits).sum) ∧
    ∀ w l, src w l → (G.wv w).obj = false ∧ ∀ i j x, fp[i]? = some l → (G.fp w)[j]? = some l →
      (G.wv w).part (G.space l).bits j = some x → v.part (G.space l).bits i = some x

/-- Program order (S:7219–7223): a thread's events in the order of their records, within one record by stage. -/
def po (a b : E) : Prop :=
  ∃ t r r' k k' x y, G.ev a = .own t r k x ∧ G.ev b = .own t r' k' y ∧ (G.ro r r' ∨ (r = r' ∧ k < k'))

/-! ## Launches (S:7282–7316, S:28628–28653) -/

/-- Thread `t`'s launch, by number (`HostProgram.launch`). -/
def launchOf (t : I.Th) : Nat := I.host.launch (G.clu (G.cta t))

/-- Thread `t`'s launch is a prerequisite of thread `t'`'s (`HostProgram.prereqs`). -/
def Prereq (t t' : I.Th) : Prop := G.launchOf t ∈ I.host.prereqs (G.launchOf t')

/-- `w` starts its thread, in a launch with prerequisites (`Front.startAfter`). -/
def IsStart (w : E) : Prop := ∃ t r k, G.ev w = .own t r k (.asyncWait .start)

/-- Thread `t`'s launch may be in flight when thread `t'`'s starts (`HostProgram.inFlight`). -/
def InFlight (t t' : I.Th) : Prop := G.launchOf t ∈ I.host.inFlight (G.launchOf t')

/-- `w` waits for the launch of thread `t` to complete: it starts a launch after that one (`Prereq`), or is a
`griddepcontrol.wait` and that one is a prerequisite that may be in flight: the thread waits "until all prerequisite
grids in flight have completed and all the memory operations from the prerequisite grids are performed and made visible
to the current grid" (S:28645–28647). -/
def WaitsFor (w : E) (t : I.Th) : Prop := ∃ t', G.thOf w = some t' ∧
  (G.IsStart w ∧ G.Prereq t t' ∨ (∃ t r k, G.ev w = .own t r k (.asyncWait .grid)) ∧ G.InFlight t t')

/-- `u` is the work, a thread's or a unit's, of a launch `w` waits for. -/
def AfterGrid (u w : E) : Prop := ∃ t, G.thOf u = some t ∧ G.WaitsFor w t

/-- Among the events `D`, thread `t` has ended: it exited, or a request cancelled its cluster (S:30336–30337). -/
def Ended (D : E → Prop) (t : I.Th) : Prop := ∃ e, D e ∧ ((∃ r k, G.ev e = .own t r k .exit) ∨
  ∃ t' q k r, G.ev e = .own t' q k (.issue (.tryCancel r)) ∧ G.answer r = some (some (G.clu (G.cta t))))

/-- `g` runs `griddepcontrol.launch_dependents`, as its CTA's first invocation or as a repeated one, which has "no additional
side effects past that of the first invocation" (S:28639–28640). PTX leaves open which of a CTA's threads comes first: the
step picks it, and any may be. Nothing keeps the picks to one: in some executions several of a CTA's invocations are the
first, even two of one thread. In these only more is ordered (`LetsStart`) than where one of them alone is, an execution
judged too, so no program becomes clean by them. -/
def Triggers (first : Bool) (g : E) : Prop := ∃ t r k, G.ev g = .own t r k (.launchDependents first)

/-- Among the events `D`, the CTA of thread `t` lets the launches start that may start before its own ends: they "can be
scheduled as soon as all other CTAs in the grid issue the same instruction or have completed" (S:28635–28637). One of its
invocations was the first, or it ran none and `t` has ended.

Departure from PTX (choice, stricter): D-PDL. Any invocation of a CTA may be the first, one that follows another through
a barrier too, and several at once (`Triggers`). And a launch let start early is ordered after one in flight only by a fence before such an invocation
(`LetsStart`), not by that one's end where it had ended first, as a task is after the one before it in a stream. Nor
does the start wait in execution precedence (`Before`) for what lets it happen, that invocation or the end of a CTA that
runs none: a run is admitted in which a CTA reads what the dependent stores and only then invokes it or ends. PTX:
S:28635–28643, S:7286. Basis: simplicity; and hardware for the end: on the B300 a launch so started read the reductions
of an ended one short in 88 to 95 % of its blocks (T893). -/
def LetsGo (D : E → Prop) (t : I.Th) : Prop := (∃ g, D g ∧ G.Triggers true g ∧ G.ctaOf g = G.cta t) ∨
  G.Ended D t ∧ ∀ g, D g → G.Triggers false g → G.ctaOf g ≠ G.cta t

/-! ## Scope, moral strength, observation -/

/-- `a` is strong with "a scope that includes the thread executing the other operation" `b` (S:7102–7104),
at the places where the events are performed (`ctaOf`). -/
def ScopeIncludes (a b : E) : Prop := match G.scope? a with
  | some .cta => G.ctaOf a = G.ctaOf b
  | some .cluster => G.cluOf a = G.cluOf b
  | some .gpu => G.deviceOf a = G.deviceOf b
  | some .sys => True
  | none => False

def SameThread (a b : E) : Prop := ∃ t r k x r' k' y, G.ev a = .own t r k x ∧ G.ev b = .own t r' k' y

/-- Morally strong (S:7099–7108). Moral strength needs complete overlap (S:7108), so two accesses that overlap
partially are never morally strong, and a data race between them is PTX's mixed-size data race (S:7124–7129), a
`Race` like any other. "Both operations are performed via the same proxy" (S:7106), and "using distinct virtual addresses
behaves as if using different proxies" (S:7049–7061), so two memory operations of one location at two of its addresses
(`address`) are not morally strong, even within one thread, but for two threads' at `.sys`.

Departure from PTX (choice, looser): D-VA. Two threads' `.sys` operations of one location at two of its addresses are
morally strong. So a flag that one device writes at its address and another polls at its own synchronizes; the data
behind it, named at two addresses, still needs `fence.proxy.alias` (S:7353–7354, `ProxyPreserved`), and one thread's own
operations at two addresses, those of its asynchronous operations among them (`thOf`), are neither morally strong nor one
pattern (`RelPattern`). PTX: S:7099–7108 make the two
race, where S:7075–7094 have a `.sys` modification become observable "even if these used distinct memory addresses",
which promises no order. Basis: on two B300s over NVLink, in one process and in two, such a flag was always seen and its
data never stale, against 4–10 % stale without the release and 90–95 % without the acquire, and every kernel studied that
runs on several devices polls so (T1740). The record does not separate the order from a delay on the writer's side; it
tests neither a chain through a third thread nor `fence.sc` at two addresses, and cannot tell for a bulk copy as the
reader. One thread's own two accesses pass each other there, and `.gpu` and narrower operations stay a race. Tests:
`litmus/launches/mp-aliased-flag-only-sys`, `one-thread-aliased-store-then-load-stale`, `aliased-acquire-pattern-races`,
`mp-aliased-flag-sys-store-gpu-poll-races`, `one-thread-aliased-bulk-reductions-race`. -/
def MorallyStrong (a b : E) : Prop :=
  (G.SameThread a b ∨ G.ScopeIncludes a b ∧ G.ScopeIncludes b a) ∧
    G.proxy a = G.proxy b ∧ (G.IsMemOp a → G.IsMemOp b → G.SameFp a b ∧
      (G.address a = G.address b ∨ G.thOf a ≠ G.thOf b ∧ G.scope? a = some .sys ∧ G.scope? b = some .sys))

/-- Atomic with each other: morally strong, or two steps of one object's word (`Upd.obj`, `Cond.obj`), whether a
barrier's, a warp collective instance's, a CTA's Tensor Memory allocator's or an mbarrier's. PTX gives a rendezvous
word no scope: its arrivals are steps of the barrier's or the collective's single state (S:26702–26722,
S:26909–26937). Nor does it give the allocator one: its instructions take and free the CTA's columns with no `.sem` or
scope (S:41444–41455). For an mbarrier's word this is a departure.

Departure from PTX (looser): D-C1. An mbarrier word's steps are atomic with each other whatever their scopes and
places. So arrivals of mixed scopes, local or remote, on one mbarrier never race (`Race`). None is lost and
no read of the word is torn (`ScPerLoc`). A wait reads the count they leave. With program order the steps are
sequentially consistent (`ScPerLoc`): a thread's step never reads a state older than one its earlier step read or
wrote, so a thread whose wait saw a phase complete never answers a later query from before it. The steps form one
history, which an acquiring wait observes back to each step morally strong with it (`Obs`: PTX's phase rule,
S:29956–29969, and D-OBJ); the scopes bound only that synchronization. `mbarrier.inval`, which ends the object, is
not a step (`Upd.obj`); `cp.async.mbarrier.arrive`'s transaction (`Upd.mbInc`) is. PTX: S:7116–7119, S:7429–7436,
S:7538–7542 (a race, atomicity and sequential consistency per location rest on moral strength); S:29496–29499 (an
arrive's scope). Basis: hardware. On the B300 and the H200, `.cta`- and
`.cluster`-scoped arrivals, release and relaxed, remote, local and own-window, racing with `expect_tx` and
`complete_tx` on one word never left a phase stuck, early or drifted, while control runs caught every skipped or
duplicated update (T745). Multicast `complete_tx` and `red.async` arrivals on the B300 and the H200 (T810),
`tcgen05.commit` arrivals on the B300 (T810, T826), and `cp.async.mbarrier.arrive`'s transaction racing other warps'
and peer CTAs' arrivals on the B300 (T1507) lost no count. One thread's later query never answered from an older
phase than its earlier one, test and try, token and parity, relaxed and acquire, `.cta` and `.cluster` (B300, H200,
A100; T408, T444, T521, T600, T748, T755, T758, T771), nor after a peer CTA's `.release.cta` arrive completed the
phase (B300 and H200, T748; at production stress on the B300, T1650). No record races an `mbarrier.inval`. Tests:
`litmus/mbarrier/cp-async-weak-tx-vs-peer-arrive-races`, `litmus/mbarrier/inval-after-remote-cta-arrive-races`,
`litmus/mbarrier/inval-after-cp-async-weak-tx-relaxed-races`. -/
def AtomicWith (a b : E) : Prop := G.MorallyStrong a b ∨ (G.obj a ∧ G.obj b ∧ G.SameFp a b)

/-- `r` "reads the value written by" `w` (S:7254): all the bytes it reads are `w`'s. A read that mixes `w`'s bytes with
a later write's observes neither. -/
def ReadsFrom (w r : E) : Prop := (∃ l, G.rf w l r) ∧ ∀ l, G.In r l → G.rf w l r

/-- One hop of observation order (S:7247–7257): `r` reads from `w`, the two morally strong. The relay `Z` of a longer
chain is any event that reads and writes, an object's step (an mbarrier or barrier arrival) included: a reading of PTX's
"atomic operation" (S:7256). Test: `litmus/memory/flag-half-overwritten-weakly-then-acquired-races`. -/
def Hop (w r : E) : Prop := G.ReadsFrom w r ∧ G.MorallyStrong w r

/-- Observation order: a chain of hops (S:7247–7257), or, on one object's word, an earlier step of the word's history
that is morally strong with `r`. The history is the word's reads-from through its steps, whatever their scopes and
places (`AtomicWith`, D-C1), so a word initialized again starts a new history (`mbarrier.init` reads nothing).

This is the mbarrier's own rule. An acquiring wait that observes a phase complete sees every memory access requested
before a releasing arrival "during the completed phase by the participating threads of the CTA", and the work of every
`cp.async` and `cp.async.bulk` the phase tracked (S:29956–29969; "all threads participating in that mbarrier object can
access the result of the asynchronous operations", S:20688–20691), whatever the scopes of the arrivals between. The
participating threads are read liberally: every arriving thread, a remote one through `.shared::cluster` included, as
the phase counts it. The arrival's scope and the wait's still bound the rule, since they name the threads that
"directly observe" the arrival's effect or that the wait "can directly synchronize" (S:29496–29497, S:29949–29950):
the two must be morally strong. A CTA barrier's word is one history too, its arrivals releasing and its waits
acquiring at CTA scope (`Step.barEvs`, D-OBJ). Off an object's word, an `AtomicWith` step is a `Hop`, so there the
second disjunct adds nothing.

Departure from PTX (choice, looser): D-OBJ. The history does not stop at a phase's end, an mbarrier's or a CTA
barrier's, where PTX's phase rules name only the completed phase. A release arrival of an earlier phase reaches a wait
through arrivals whose scope misses it; so does a later phase's, when the wait reads past the phase it observes. For a
CTA barrier, PTX performs a thread's prior accesses when the phase it joined completes, and the barrier is then
"reinitialized" (S:26709–26716), but names "the same barrier" and no phase where an arrival synchronizes with a wait
(S:7273–7274). PTX: S:29956–29961, S:26709–26716. Basis: one rule for every object's word, and hardware, on the B300. A
wait in phase 1 after a release arrival in phase 0 never read stale data (0 of 3,200,000 trials, where a relaxed control
was stale in every trial, T083). A wait on phase 1 that a phase-0 release reached only through a relaxed phase-1 arrival
whose scope misses the releaser never read stale data either (0 of 74 million trials, T1460), but ptxas drains the
releaser's stores before its arrive, so these zeros show compiled order, not hardware's. Open: no record tests a later
phase's release reaching a wait on an earlier one. A store before round A's `barrier.arrive` was never read stale after
round B's `barrier.sync` (0 of 19.4 million trials per configuration, T1468), though the record cannot tell the arrive's
order from the relay's. Open for the barrier: `litmus/collectives/counted-barrier-later-phase-does-not-publish` (unseen;
judged clean), and in `Tests/Ends.lean`, `war_phase_publishes` and `lifetime_phase_hidden` (a peer-lifetime fault
hidden, S:1666–1669, T734). Tests: `litmus/mbarrier/mbarrier-phase1-acquire-after-phase0-release`,
`litmus/mbarrier/cross-phase-relaxed-relay-scope-miss-dsmem`. -/
def Obs (w r : E) : Prop :=
  Relation.TransGen G.Hop w r ∨
    Relation.TransGen (fun a b => G.ReadsFrom a b ∧ G.AtomicWith a b) w r ∧ G.MorallyStrong w r

/-! ## Completion -/

def IsCommitGroup (bulk : Bool) (c : E) : Prop := ∃ t r k, G.ev c = .own t r k (.commitGroup bulk)

/-- At least this many matching commits strictly between `j` and `b` in program order. A wait that allows the
newest `k` groups to remain pending reports an operation if there are at least `k + 1` such commits. The first
commits the operation and the rest put its group outside those `k` (S:20663–20672, S:21031–21034, S:23078–23081). -/
def CommitsBetween (bulk : Bool) (j b : E) : Nat → Prop
  | 0 => G.po j b
  | k + 1 => ∃ c, G.po j c ∧ G.IsCommitGroup bulk c ∧ CommitsBetween bulk c b k

/-- Event `b`, another instruction's completion, reports access `a`, which `j` issued as `c` (S:23070–23099,
S:42137–42141, S:45128–45135, S:7233–7239). A group wait reports the accesses of the groups it completes, its `.read`
form only the reads that feed an operand. A bulk group's wait reports a tile copy's read of its map (the tensormap
proxy's one access, `proxy`) even where the copy itself completes on an mbarrier, and nothing else of such a copy: in
PTX's table of `cp.async.bulk.tensor`'s completion mechanisms, a load's mbarrier is "Needed for completion of entire
Async operation" and the bulk async-group "optionally can be used for the completion of reading of the tensormap object"
(S:22339–22374). This is a reading, against a commit's own text, which batches the instructions
that "use bulk_group based completion mechanism" (S:23035–23038). CUTLASS's grouped GEMM and CuTe's `TensorMapManager`
wait so for the maps of such loads, by `.read`, and on the B300 a group wait returned while the tiles were still landing
and no map was read late (T1830). A `tcgen05.wait::ld` or `::st` reports its thread's earlier `tcgen05.ld`s
or `tcgen05.st`s; a commit's or `cp.async.mbarrier.arrive`'s unit reports what it tracks, by its signal:
an arrive-on, or the complete-tx that the form without `.noinc` makes (D-CPTX, `Instr.cpArrive`). The units
of a `.commit` and a `.cpArrive` have only signals (`Instr.step`). -/
def TrackedByArm (a j : E) (c : AsyncOp) (b : E) : Prop := match G.ev b with
  | .own _ _ _ (.asyncWait (.group bulk k)) =>
    (if bulk then c = .bulkGroup ∨ G.proxy a = .tensormap else c = .cpAsync) ∧ G.CommitsBetween bulk j b (k + 1)
  | .own _ _ _ (.asyncWait (.groupRead k)) => (c = .bulkGroup ∨ G.proxy a = .tensormap) ∧ G.CommitsBetween true j b (k + 1) ∧ (G.operand? a).isSome
  | .own _ _ _ (.asyncWait (.tc store)) => G.po j b ∧ c = (if store then .tcSt else .tcLd)
  | .unit i _ => G.po j i ∧
      ((G.asyncOp i = some .commit ∧ c.committed) ∨ (G.asyncOp i = some .cpArrive ∧ c = .cpAsync))
  | _ => False

/-- Event `s` completes access `a`: the signal of `a`'s own unit, or another instruction's completion that reports
it (`TrackedByArm`) (S:7237–7244, S:21326–21328). A unit's work on an object (`obj`) is a signal, its other work
an access. An observed completion makes no access final: a fill's writes and a
later refill are ordered for coherence and races only by causality (`Cause`), as any two writes are. -/
def CompletedBy (a s : E) : Prop :=
  G.obj a = false ∧ ((G.SameUnit a s ∧ G.obj s) ∨ ∃ j c, G.Issued a j c ∧ G.TrackedByArm a j c s)

/-- PTX's pipelined pairs (S:41163–41197). Each pair is an earlier instruction's Tensor Memory operand and a later
one's, keyed by each unit's issue and access (`some o` for a read of operand `o`, `none` for a write), with the premise
PTX states of the two instructions, read off their issues (`AsyncOp.mma`, `AsyncOp.tcCp`; a copy's common address is
`Pipe`'s). A kernel's `.cta_group` is
one (S:41557; `Env.pair`, `Front.kernelGroup`), so "same N" always holds. The pairs:
* an MMA's A and metadata reads (`AsyncOperand.tmem`: an A in Tensor Memory, a block-scaled MMA's scale factors)
  before a later MMA's D write or a copy's write (S:41171, S:41173), with no premise;
* an MMA's C read (`AsyncOperand.acc`) before a later MMA's D write, and an MMA's D write before a later MMA's D write
  or C read, with the same accumulator address and shape, including layout (S:41177–41181, S:42865–42891);
* a copy's write before a later MMA's A and metadata reads (S:41183, "same N and address"; S:41185, "same N" for a
  `.4x256b` copy), the address premise at `Pipe`;
* `tcgen05.st` before `tcgen05.ld` or `st`, and `ld` before `st` (S:41191–41195), with no premise.

An MMA's or copy's shared-memory reads (`AsyncOperand.src`) are in no pair (S:41411–41413). `pipes` has no shift
(`Front/Table.lean`'s `tcgen05.shift` entry refuses it by name, `Front.tc` the other tcgen05 subfeatures). -/
def pipes : AsyncOp × Option AsyncOperand → AsyncOp × Option AsyncOperand → Bool
  | (.mma .., some .tmem), (.mma .., none) | (.mma .., some .tmem), (.tcCp _, none)
  | (.tcCp _, none), (.mma .., some .tmem)
  | (.tcSt, none), (.tcLd, some .tmem) | (.tcSt, none), (.tcSt, none) | (.tcLd, some .tmem), (.tcSt, none) => true
  | (.mma d s w, some .acc), (.mma d' s' w', none) | (.mma d s w, none), (.mma d' s' w', some .acc)
  | (.mma d s w, none), (.mma d' s' w', none) => d == d' && s == s' && w == w'
  | _, _ => false

/-- PTX's pipelined pairs, within one thread (D-C4): the pair orders the two operations' accesses of their Tensor
Memory operands (`pipes`) "in the same order as the instructions that issued them" (S:41166–41168). None of the
issues paired by `pipes` emits a signal (`step`), so every access of either is a body access. The pairs compose,
so the order reaches accesses of cells the two do not share: a copy precedes a later accumulating MMA's C read through
an MMA that reads the copy as A and one that writes that accumulator (S:41183, S:41171, S:41179).

A copy and a later MMA's A or metadata read are at the "same … address" (S:41183) where the read takes a cell the copy
writes (`Overlap`). This is a reading: a Tensor Memory address names one cell (S:38627–38641), an operand spans many,
and PTX does not say which are compared. Comparing first cells alone would leave out the second `.32x128b` copy of a
scale_B eight columns wide. On the B300 a copy off the operand's first address landed before its own thread's next MMA
read those cells, as A, scale_A and scale_B, in every trial, while another warp's MMA issued as soon after read the old
ones (T1730: each copy shape but `.4x256b` and each kind that reads A or scales there, though not every pairing of
them; one CTA and paired). Untested: a pair's copy behind MMAs still queued, where the other warp's MMA read no old
cell either, and what such a copy precedes only through that read, a later MMA's or copy's write.

Departure from PTX (stricter): D-C4. A pair is pipelined only within one thread, its issues in program order
(`po`), where PTX pairs instructions "from the same warp" (S:41165–41168) and "The asynchronous tcgen05 instructions
that are ordered across threads in the same warp also form a tcgen05 pipeline" (S:41258–41259). PTX: S:41165–41168,
S:41258–41259. Cost: PTX's canonical pattern 3, pipelined instructions of different threads in one warp
(S:41323–41342), is not ordered. Basis: simplicity. PTX's reading would add an issue order between a warp's threads,
which the model draws nowhere else. -/
def Pipe (x y : E) : Prop :=
  ∃ i j a b, G.Issued x i a ∧ G.Issued y j b ∧ G.po i j ∧
    pipes (a, G.operand? x) (b, G.operand? y) ∧ (a = .tcCp true → G.Overlap x y)

/-! ## Synchronization -/

/-- Given a write `w` (in `Sync` it starts an `Obs`, so it writes by `WF.rf_wf`), `x` heads a release pattern on it
(S:7147–7170). A pattern's two accesses name the location by one address, as two are two proxies (S:7051–7053): one
thread's accesses at two pass each other (T1740). A releasing event that does not write is a fence. Before an
asynchronous operation's issue it heads a pattern on its strong write (S:7162–7165), except for a
`cp.async.mbarrier.arrive`'s signal, in either spelling. PTX orders that arrive-on after the thread's prior `cp.async`
operations, "but not to those of any other instruction issued by the thread" (S:7237–7240, S:29751–29756). So the signal
publishes only the copies it completes (`CompletedBy`, S:29963–29965; D-CR). -/
def RelPattern (x w : E) : Prop :=
  G.rel x ∧ (x = w ∨ G.strong w ∧
    (G.po x w ∧ (¬G.Writes x ∨ G.SameFp x w ∧ G.address x = G.address w) ∨
      ¬G.Writes x ∧ ∃ i, G.issueOf w = some i ∧ G.asyncOp i ≠ some .cpArrive ∧ G.po x i))

/-- A read operation that can head an acquire pattern (S:7172–7202, S:29940–29947). An mbarrier query can do
so only as a recognized retry loop's wait, relaxed or acquiring. `Instr.step` emits `.test` only for one-shot queries
and loops' first attempts (D-Q1, at `Instr.test`). Every blocking read answers true in an admitted execution
(`WaitsSatisfied`). -/
def HeadsAcquire (r : E) : Prop := ∃ a ∈ G.acc? r, a.2.readOp ∧ (a.2.query → a.2.blocks)

/-- `y` ends an acquire pattern on read `r` (S:7174–7202). An acquiring event that does not read is a fence, and one
that reads names the location by `r`'s address (`RelPattern`; `litmus/launches/aliased-acquire-pattern-races`).

PTX's third form observes the completion of an asynchronous operation's strong read, then runs an acquire fence
(S:7188–7194). Only the strong bulk copies (`cp.async.bulk.relaxed.scope`) make such a read, and they are refused by name
(`Front/Async.lean`), so no program reaches it: a unit's operand reads are weak (`Instr.step`), and its strong reads, a
completion signal's and a reduction's (S:7199–7202), return no value and head no pattern (`Op.readOp`). -/
def AcqPattern (r y : E) : Prop :=
  G.HeadsAcquire r ∧ G.acq y ∧
  (r = y ∨ G.strong r ∧ G.po r y ∧ (¬G.Reads y ∨ G.HeadsAcquire y ∧ G.SameFp y r ∧ G.address y = G.address r))

/-- Synchronization (S:7265–7280): a `fence.sc` before another in the Fence-SC order (S:7270–7271), or a release
pattern whose write precedes a read of an acquire pattern in observation order (S:7278–7280). -/
def Sync (x y : E) : Prop :=
  (G.sc x y ∨ ∃ w r, G.RelPattern x w ∧ G.Obs w r ∧ G.AcqPattern r y) ∧ G.MorallyStrong x y ∧ x ≠ y

/-- "A release fence preceeding a griddepcontrol.launch_dependents in program-order synchronizes with the start of a
dependent grid" where "the fence scope is gpu", the launches of one device sharing a "memory synchronization domain"
(`HostProgram`), "or if the fence scope is sys" (S:28640–28643): `u` is the fence, before its CTA's first invocation, the
one that has the effect (`Triggers`), and `v` starts a launch that may start before `u`'s ends. So where several threads
of a CTA call, what is before a fence of each caller is before the start, whichever comes first. A dependent is every
launch that `u`'s may be in flight for, with another between too, as `griddepcontrol.wait` counts them (`HostProgram`;
T2052). -/
def LetsStart (u v : E) : Prop := G.rel u ∧ ¬G.Writes u ∧ G.ScopeIncludes u v ∧ G.IsStart v ∧
  ∃ g t t', G.po u g ∧ G.Triggers true g ∧ G.thOf u = some t ∧ G.thOf v = some t' ∧ G.InFlight t t'

/-- `u` synchronizes with `w`, which starts a launch, in one of two ways; two launches with neither are ordered only by
their own accesses.
* `u` is a release fence before the call that lets the launch start early (`LetsStart`).
* `u` is the work of a launch that completes first, a thread's or a unit's: "Completion of a task enqueued in a CUDA
  stream synchronizes with the start of the following task", and of a graph's node with its dependents', the end of all
  its threads with its end and its start with the start of all its threads (S:7284–7300).

Three readings. A unit's work counts though no thread waited for the unit (looser): PTX has the "Completion of a task"
synchronize (S:7286), but of a kernel's end it names the threads alone (S:7295–7296), and a thread "must explicitly
wait" to use a copy's result (S:20644). In one stream no bulk store whose thread exited right after its commit was read
stale by a later launch, on the B300 and the H200 (T699, T714); no record has the later launch on another device. Where
other prerequisites are still in flight (`InFlight`), the start is no less one towards those that completed before
(S:7284–7292 with S:28645). On the B300 a kernel started early towards one never read as old what an earlier one had
heard (0 of 5.5 billion lines, 59 % without that earlier one; T1810), but a kernel's start empties the L1s there, so the
run does not tell this order from a weaker one. And an early start crosses proxies and addresses as any other does
(`ProxyFence`, `Across`): what reaches it goes on by "Start of a CUDA kernel synchronizes with start of all threads in
the kernel" (S:7294–7295), one of the mechanisms that "also participate in proxy-preserved base causality order"
(S:7313–7316), though the fence that reaches it is not. On the B300 neither the started launch (T2053) nor the one that
let it start and then heard from it (T2054) read an old value at another address. -/
def Starts (u w : E) : Prop := G.AfterGrid u w ∧ G.IsStart w ∨ G.LetsStart u w

/-! ## What waits for what (time)

Execution precedence is the model's own (D-TIME, at `Before`). These definitions state what PTX's waiting instructions
wait for. Each part cites PTX's text, or the hardware records of an order PTX does not grant, or says it rests on
neither. What a wait holds is a dependency for No Thin Air (`NoThinAir`), so nothing waits for itself. -/

/-- Among thread events (`Enables` uses this under `po`), a wait blocks (`blocks`) or reports a completion
(`CompletedBy`), as in a group wait (S:21031–21034, S:23078–23081) or a `tcgen05.wait` (S:42137–42141), or that of
prerequisite launches (`AfterGrid`). The blocking events are:
* a wait loop's answering query: "Suspended thread resumes execution when the specified phase completes"
  (S:29886–29889); in a loop on a word, its last read (`Instr.spin`, `Instr.casSpin`);
* a rendezvous' wait, a barrier's (S:26712–26716, S:26910–26915) or a warp collective's (S:17324–17326,
  S:26852–26853; `Step.syncEvs`);
* an allocation's read-modify-write of its allocator, which "blocks if the requested amount of Tensor Memory is not
  available" (S:41445–41451);
* a paired allocator instruction's read of the pair's allocators, for the peer's operation (S:40995–41007,
  `Env.peerWait`) or, for an allocation, of the pair's hand-over byte (`Instr.step`'s `.alloc`). -/
def IsWait (a : E) : Prop := G.blocks a ∨ ∃ x, G.CompletedBy x a ∨ G.AfterGrid x a

/-- A thread's exit. -/
def IsExit (e : E) : Prop := ∃ t r k, G.ev e = .own t r k .exit

/-- An effect: a write, an object step, an issue or the thread's exit. A waited event that does not acquire holds
its thread's later effects (`Enables`'s first arm). No PTX text names the class. It is what a quiet wait loop holds:
the later object steps and asynchronous issues, with later writes, and the exit, which ends the thread (S:26586) and
with it the CTA's lifetime when it is the CTA's last (`InLifetime`). A later read that does not block starts no step
of `Before`, so holding it too would change only what `BaseOrBefore`'s readers see. -/
def Effect (b : E) : Prop := G.Writes b ∨ G.obj b ∨ (∃ u, G.issueOf u = some b) ∨ G.IsExit b

/-- A write that reads nothing. A weak one to memory the wait does not read is what a wait loop that does not acquire
leaves unheld (`Enables`'s first arm): ptxas issues a plain global store after a `.relaxed` wait loop with a runtime
trip count before the loop's exit test (T1201). The model leaves such writes unheld in every space. -/
def WriteOnly (b : E) : Prop := G.Writes b ∧ ¬G.Reads b

/-- What waits for what, one step of execution precedence, the model's own (D-TIME, at `Before`):
1. A waited thread event holds its thread's later events. An acquiring one holds all of them: a barrier's wait, as
   "no new memory access is requested by this thread before the barrier completes" (S:26712–26716), and an acquiring
   wait loop (S:7196–7197, read for time), as compiled: in the code ptxas emits for the B300, the A100 and the
   H200, acquire loads and acquire or acq_rel read-modify-writes complete before the next instruction (T144, T279).
   Any other holds its later effects (`Effect`), except that a read does not hold a weak plain write (`WriteOnly`) to
   other memory. One to the memory the wait reads it holds: program order is causal, and a read returns no
   overlapping write causally after it (S:7569–7574), so that write never answers the wait, and no run shows it done
   first (a barrier initialized again after a relaxed loop on it, T622). For a group wait, a `tcgen05.wait`, a
   `griddepcontrol.wait` or a blocked
   `tcgen05.alloc` this is a reading of PTX's "wait" and "blocks" (`IsWait`); for a wait loop that does not acquire it
   is a choice (below).
2. An issue precedes its operation's events, which the instruction performs (S:7226–7228).
3. An access other than a read-modify-write precedes its completion (`CompletedBy`; S:7237–7244, S:21326–21328,
   S:23083–23093; D-RC).
4. A launch's work precedes what waits for the launch (`AfterGrid`).

A rendezvous adds nothing here: its return is a blocking read of its word (`Step.syncEvs`), which returns after the
arrivals it counts (`Dep`, `ScPerLoc`).

One clause is a choice of its own within D-TIME, looser: a quiet wait, a spin or retry loop's exit on its predicate
when its query does not acquire, holds the lasting effects after it. What this forbids is an order machines have not
refuted. PTX's `.relaxed` query orders nothing (S:29944–29947), but the loop's exit is a control dependency of what
follows it (S:7474–7477, S:7526–7531). Compiled code keeps such effects behind the loop for every ptxas, effect and
loop spelling, on the B300 and the H200, except a plain global store to another word (T1201, `WriteOnly`); `tcgen05`
successors were checked on the B300 only (`hardware/index/query-loops-tcgen05.md`). This is compiled order, and
hardware's own order is untested, so the basis is provisional.

Departure from PTX (choice, stricter): D-RC. A completion does not wait in time for a read-modify-write it reports, a
bulk reduction's element, where `cp.async.bulk.wait_group` waits for "Writing to their respective destination
locations". PTX: S:23083–23093. Basis: on the B300, a peer's store, relayed with relaxed accesses after the issuer's
`wait_group 0`, took effect before the reduction (T1086). Tests:
`litmus/proxies/global-bulk-reduction-wait-relaxed-relay-peer-store-lands-first`. -/
def Enables (a b : E) : Prop :=
  (G.IsWait a ∧ G.po a b ∧ (G.acq a ∨ (G.Effect b ∧ (¬G.Reads a ∨ ¬G.WriteOnly b ∨ G.strong b ∨ G.Overlap a b)))) ∨
  G.issueOf b = some a ∨ (G.CompletedBy a b ∧ ¬(G.Reads a ∧ G.Writes a)) ∨ G.AfterGrid a b

/-- A read depends on each write it reads from, and an asynchronous operation's writes on all it reads: an MMA computes
D = A·B + D from its operands (S:44111–44118), a reduction's elements their updates from its source, and a tile copy's
map "specifies the properties of the tensor copy operation" (S:22297–22300), its bytes among them, so a copy's write
cannot supply the map that places it. "The loads and stores performed as part of a cp.async are ordered with respect to
each other" (S:7234–7235), its zero fill among them. A unit's read-modify-writes, its reduction's elements and its
signal, depend on its reads as its writes do, and not on each other. A unit's read is one event, so an element that
needs only its own source bytes waits for the whole read, as a copy's bytes do (D-NTA). -/
def Dep (a b : E) : Prop := (G.SameUnit a b ∧ ¬G.Writes a ∧ G.Writes b) ∨ ∃ l, G.rf a l b

/-- Execution precedence: the transitive closure of the steps above, what waits hold (`Enables`) and what values depend on
(`Dep`). It decides lifetime, through `BaseOrBefore`; that nothing precedes itself is No Thin Air (`NoThinAir`).

A value is written before anything reads it or is computed from it, whether or not the reader waits. So an access also
precedes what depends on it through reads that wait for nothing (`InLifetime`).

Departure from PTX (choice, looser): D-TIME. Execution precedence (`Enables`, `Dep`, `Before`) is the model's own. PTX
defines no such relation; its "execution ordering" instructions (S:41254–41265) order `tcgen05` operations, which
causality states through `CausalPo`. PTX states what each waiting instruction waits for (barriers S:26700–26716,
`mbarrier.try_wait` S:29882–29891, completions S:7236–7244), when some accesses are performed (an overlapping
read-modify-write wholly before another, S:7133–7137; none after an acquiring wait before the participants' releasing
arrive, S:29971–29974), and that a peer CTA's shared memory outlives an access to it (S:1666–1669). It does not state
that a value is returned after it is written. Which event waits for which, and what a later event may not overtake, are
the model's choice; a plain store that a relaxed wait does not hold may overtake it (T1201). They are read through
`BaseOrBefore`, whose doc names its readers, and by `NoThinAir` as dependencies (D-NTA). The choice is looser where
execution precedence orders a pair `BaseOrBefore` asks about. PTX: S:1666–1669, S:7133–7137, S:7236–7244,
S:23083–23093, S:26700–26716, S:29882–29891, S:29944–29947, S:29971–29974, S:41254–41265. Basis: what the machines run
(T1201; T734's lifetime runs, at `InLifetime`). -/
def Before : E → E → Prop := Relation.TransGen fun a b => G.Enables a b ∨ G.Dep a b

/-! ## Causality (S:7325–7366) -/

/-- An event of a `tcgen05` instruction (S:41108–41146): the issue of `tcgen05.mma`, `.cp`, `.ld`, `.st` or `.commit`,
a `tcgen05` completion wait, one of the two fences, or a read-modify-write of the allocator's instructions
(`tcgen05.alloc`, `dealloc`, `relinquish_alloc_permit`, synchronous by PTX's table, S:41126–41146), of its allocator or of
the cells it grants or frees. Every other event is ordinary, a bulk copy's issue included. So is an allocation's
address store: the allocator's instructions "that access shared memory maintain same-address ordering with respect to
non-tcgen05 instructions" (S:41123–41124), and that store "is treated as a weak memory operation" (S:41571–41572), to
which "the standard memory consistency model synchronization mechanisms also apply" (S:41248–41250): in program order
with the thread's ordinary instructions, a barrier among them. So are the warp's rendezvous (D-TL) and a paired
operation's hand-over and wait (`Step`'s `.alloc`, `Env.peerWait`), readings of the instruction's blocking. -/
def tcgen05 (e : E) : Bool := match G.ev e with
  | .own _ _ _ (.issue c) => c.tcgen05
  | .own _ _ _ (.asyncWait (.tc _)) | .own _ _ _ (.fence .tcBefore) | .own _ _ _ (.fence .tcAfter) =>
    true
  | .own _ _ _ (.acc ⟨_, .rmw _ u _ _⟩) => (u matches .alloc .. | .dealloc .. | .relinquish _)
  | _ => false

/-- A step of Tensor Memory's allocator, the one access a `tcgen05` instruction makes itself: a read-modify-write of the
allocator's word, or of the cells it grants or frees (`tcgen05`). -/
def allocator (e : E) : Bool := G.tcgen05 e && (G.acc? e).isSome

/-- `tcgen05.fence::before_thread_sync`, or a `tcgen05.commit`'s arrive-on, which performs one implicitly
(S:41314–41315): the example puts the commit in the place of "tcgen05.fence::before_thread_sync; mbarrier::arrive"
(S:41318–41320). -/
def tcBeforeFence (e : E) : Bool :=
  (G.ev e matches .own _ _ _ (.fence .tcBefore)) || (G.issueOf e).bind G.asyncOp == some .commit

/-- `tcgen05.fence::after_thread_sync`. -/
def tcAfterFence (e : E) : Bool := G.ev e matches .own _ _ _ (.fence .tcAfter)

/-- **Program order that causality counts** stays among ordinary instructions (S:7219–7223) or among `tcgen05`
instructions (S:41120–41121), crossing between them only out of the before-fence or into the after-fence (D-ORD,
S:41255–41265). Both fences are synchronous `tcgen05` instructions (S:41142). A step of the allocator follows its
thread's earlier instructions of both kinds and passes nothing on, itself alone preceding the later ones (`AloneBefore`):
the allocator's instructions are synchronous `tcgen05` instructions, ordered with the others (S:41118–41146). With
ordinary instructions PTX gives them same-address order alone (S:41123–41124); the rest is read as follows. For
the free the order is PTX's: "it suffices to ensure that there are no concurrent Tensor Memory accesses from the Peer CTA", and
warps "can immediately exit" after it (S:41030–41033), its example freeing after a cluster barrier with no `tcgen05` fence
(Table 56). For the allocation it is a choice, beside its same-address order and its synchronization mechanisms
(S:41248–41250). Without it, a warp allocating all the columns after
another warp's free and its release-acquire flag is undefined (`litmus/tcgen05/alloc-two-warps-in-turn-clean`,
`bad [invalid]`), and a grant reaches another warp only through the before-fence, which `c76-conv-clc` lacks after its
allocation (K:c76-conv-clc:1225).

The issue of an asynchronous `tcgen05` operation is in this order. Its operand reads have no way back to the issue. In a
program their only possible steps are pipeline edges (`Pipe`) to another weak `tcgen05` access. A completion
(`CompletedBy`) carries the work (S:41115–41116, S:7229–7230, S:7237–7244).

The before-fence orders what it takes in "before all subsequent tcgen05 and the execution ordering operations"
(S:41261–41262). So a completion wait carries the operations it reports to a later ordinary instruction, a thread
synchronization among them, only through the before-fence, as PTX's pattern has the producer "explicitly wait for the
instructions' completion before synchronizing" and fence between (S:41343–41361). PTX's sentence names the
asynchronous operations before the before-fence; the model reads it for what reaches the fence, an operation through
its completion (S:41345–41346; T831, `litmus/tcgen05/before-fence-leaves-mma-operand-reads-pending`, `allowed`).

The after-fence orders the asynchronous `tcgen05` operations after it after every prior `tcgen05` and
execution-ordering operation (S:41264–41265). What it so takes in is "prior to" a later before-fence (S:41261–41262),
as PTX's composed example relays a completed MMA through a middle thread's after-fence and before-fence ("completion
is guaranteed", S:41376–41395). It passes nothing on to a later ordinary instruction
(`litmus/tcgen05/fence-wrong-direction-producer-after-sync-2lane-bad`, `bad`).

A commit's issue, like the thread's other `tcgen05` instructions but the before-fence, passes nothing on to its later
ordinary instructions (`Tests/Passes.lean`, `ldRows`); its arrive-on releases what it tracks (`CompletedBy`, D-CR). The
commit is "an asynchronous instruction" by its own text (S:45127–45133), though PTX's table of categories lists it among
the synchronous ones (S:41126–41146).

Departure from PTX (stricter): D-ORD. Program order crosses between a thread's `tcgen05` and ordinary
instructions only through the fence for its direction. Inward, an ordinary instruction passes nothing on to a later
asynchronous `tcgen05` operation except through the after-fence, where PTX orders a thread's generic writes, then
`fence.proxy.async`, before its own MMA's or `tcgen05.cp`'s shared-memory read (S:41415–41421). Nor does it pass
anything on to a later commit or synchronous one (a completion wait, the before-fence), where base causality's program
order would (S:7331); otherwise an ordinary write, a commit, then an MMA would pass around the after-fence. Outward, a
synchronous `tcgen05` instruction other than the before-fence, a completion wait above all, passes nothing on to a
later ordinary instruction, where program order carries what a completion reports (S:7331, S:7237–7244). The allocator's
steps alone are ordered with both kinds, and pass nothing from one to the other. PTX: S:41415–41421, S:7331,
S:41115–41116 (the asynchronous operations S:7228–7230 orders after their thread's prior instructions include no
`tcgen05` one), S:41255–41265. Basis: simplicity; no hardware record calls for it. A rule on the two instructions'
kinds cannot keep a thread's own fenced writes and leave out what an acquiring wait received from other threads, such
as an observed commit's MMA, an acquiring wait, then the waiter's MMA with no after-fence, an order PTX does not give
(S:41264–41265). So the rule passes neither. PTX's literal rule is the same size but grants that order, and a rule
keeping a thread's own fenced writes while refusing it needs at least one more clause. The outward half mirrors the
inward one, one fence per direction. An MMA or `tcgen05.cp` thus needs the after-fence to be ordered after its thread's
ordinary instructions: all 276 such sites in the kernels examined have it, though the upstream code lacks it at many of
them. The outward half is stricter than every record: a completed `tcgen05.ld` handed back with no before-fence was
never overtaken (0 of 4.8e10 trials, T1508). Its `bad` test follows PTX's pattern, whose examples fence between the
completed wait and the synchronization (S:41349–41353, S:41384–41389), the before-fence a "code motion fence for prior
tcgen05 instructions" (S:45058–45060), though S:41261–41262 names only asynchronous operations before the fence and
S:7331 gives the wait program order. Tests:
`litmus/tcgen05/fence-wrong-direction-producer-after-sync-2lane-bad` (`bad`); `unseen`:
`litmus/tcgen05/ld-wait-ld-release-acquire-cta-flag-no-before-fence-st`,
`litmus/tcgen05/ld-wait-ld-relaxed-shared-flag-no-before-fence-st`,
`litmus/tcgen05/ld-wait-ld-bar-sync-dealloc-no-tcgen05-fence`. -/
def CausalPo (u v : E) : Prop :=
  G.po u v ∧ G.allocator u = false ∧
    (G.tcgen05 u = G.tcgen05 v ∨ G.tcBeforeFence u ∨ G.tcAfterFence v ∨ G.allocator v)

/-- An `mbarrier.init`. -/
def IsMbarInit (x : E) : Prop := ∃ t r k fp c, G.ev x = .own t r k (.acc ⟨fp, .fresh c⟩)

/-- `x` is one of the operations `f`'s synchronization orders: every operation, where `f` is no restricted fence. The
classes of the restricted fences:
* `fence.mbarrier_init`: an `mbarrier.init` "executed by the same thread" (S:27046–27048);
* `.sync_restrict::shared::cta`: an operation "performed on objects in .shared::cta", each byte it accesses in the
  fence's CTA's shared memory, an mbarrier's operations and a completion's signal on one among them, as the paragraph
  names "mbarrier objects in .shared::cta state space" (S:27048–27050);
* `.sync_restrict::shared::cluster`: an operation "performed on objects in .shared::cluster", each byte in the shared
  memory of a CTA of the fence's cluster (S:27052–27054, D-RACQ).

Departure from PTX (choice, both): D-RACQ. PTX says only that "the effect of the fence only applies to operations
performed on objects in .shared::cluster state space" (S:27052–27054). The model reads a restricted acquire's class, as
the restricted release's, on the operations the synchronization carries: acquired, a completion's signal carries none of
its unit's accesses outside the class. Stricter than a plain acquire: a global store before the release stays unordered
with the acquiring thread's later accesses, as on the B300, where the acquire compiles to no instruction (T992) or a
scoreboard-waiting `NOP` (T1670) and a global reload after it read the releaser's store stale in 5,180,000 of 5,920,000
hand-offs, an anchor read of its shared store never stale (T836). Looser than the other reading of the text, which orders
only the acquiring thread's later operations on `.shared::cluster` objects: a carried shared write is ordered before every
later operation of the acquiring thread, so a release after the acquire carries it on to a plain acquire
(`litmus/fences/restricted-acquire-relayed-by-global-release-shared-store-races`, `bad` by that reading, clean here), or
to a second restricted one (`litmus/fences/two-restricted-acquires-relay-shared-store-not-overwritten`, likewise).
The production kernels' hand-off is ordered: a peer CTA's `st.async` completing on the CTA's mbarrier (`Instr.stAsync`,
its signal a release by D-CR), a `.relaxed.cluster` wait loop, the restricted acquire, then loads of the stored words.
PTX: S:27052–27054, S:7325–7341. Basis: hardware, T836, T992, T1670 and T1680 (B300). Tests:
`litmus/fences/restricted-acquire-cluster-anchor-then-global-reload-stale`,
`litmus/proxies/remote-restricted-proxy-release-relaxed-arrive-refill-held` (the CLC hand-back's pair with relaxed
cluster-scope arrive and wait: clean), `Tests/StAsync.lean`,
`litmus/fences/restricted-release-own-mbarrier-arrive-peer-inval-clean`,
`litmus/fences/restricted-acquire-peer-mbarrier-arrive-then-inval-clean` (an arrive in the class: clean),
`litmus/fences/restricted-acquire-bulk-fill-wait-then-load-tile-clean` (a completion's signal in it: clean). -/
def Restricts (f x : E) : Prop := match G.ev f with
  | .own _ _ _ (.fence (.restricted .mbarInit)) => G.IsMbarInit x ∧ G.po x f
  | .own _ _ _ (.fence (.restricted (.sharedCta _))) =>
    G.IsMemOp x ∧ ∀ l, G.In x l → G.space l = .shared ∧ G.home l = G.ctaOf f
  | .own _ _ _ (.fence (.restricted (.sharedCluster _))) =>
    G.IsMemOp x ∧ ∀ l, G.In x l → G.space l = .shared ∧ G.clu (G.home l) = G.cluOf f
  | _ => True

/-- **`tcgen05`'s synchronization**, from a before-fence `u` to an after-fence `v`. The fences "compose with execution
ordering instructions, like morally strong ld/st/atom instructions, mbarrier instruction, barrier instructions and so
on, to establish an ordering between the tcgen05 operations across threads" (S:41254–41257): `u` precedes a write `w`
(S:41261–41262), or is one, as a `tcgen05.commit`'s arrive-on is; a read `r` observes `w` (`Obs`, each of its steps
morally strong, S:7252–7256) and precedes `v` (S:41264–41265). PTX names morally strong accesses, not release and
acquire patterns, and its canonical patterns' arrives and waits are relaxed (S:41348–41395). `r` waits (`blocks`): a
retry loop's query, a spin loop's load or a barrier's wait, so the operations after `v` are issued after `r` returns
(`Enables`); a query outside a loop orders nothing (D-Q1). A commit's arrive-on hands on only what the commit tracks:
its thread's completed `tcgen05.ld` or `tcgen05.st` reaches no after-fence through it, even past an explicit
before-fence (stricter, by D-ORD), where an `mbarrier.arrive` after that fence hands it on.

What it orders is any `tcgen05` instruction's Tensor Memory access (`Carries`), a grant's or a free's among them. That is
a reading: S:41254–41257 says "the tcgen05 operations across threads", and the allocator's instructions are such, ordered
with the fences in their own thread (S:41118–41121); but the two sentences on what each fence orders name only
"asynchronous" ones (S:41261–41265). So a warp's stores follow another warp's grant, and a grant another warp's free,
through a relaxed flag between the two fences. On the B300 no store overtook a contended grant so handed
over (0 of 42,624,000 trials a row, T1751), nor in the twin without the before-fence: compiled order, which does not
separate the two. No record tries a free. Tests:
`litmus/tcgen05/relaxed-flag-handoff-grant-fences-other-warp-st-clean`,
`litmus/tcgen05/relaxed-flag-handoff-free-fences-other-warp-alloc-clean`. -/
def TcSync (u v : E) : Prop :=
  G.tcBeforeFence u ∧ G.tcAfterFence v ∧
    ∃ w r, (u = w ∨ G.po u w) ∧ G.Obs w r ∧ G.blocks r ∧ G.po r v

/-- `s` follows, in the lane that performs the allocation of grant `x` with `x`'s thread, that lane's observation (`Hop`) of a
later write of `x`'s own step.
With `.cta_group::2` "one warp from each of the peer CTAs must collectively perform the allocation" (S:41551–41553), the
first "could block until the second warp in the Peer CTA also performs the operation" (S:41002–41007): the even CTA's
lane grants both CTAs' cells, and the odd CTA's lane, which performs the allocation too, observes the base the grant's
step hands over (`Step`'s `.alloc`), the one write of the step another thread observes (`c`). So the grant is ordered
before the odd lane's later instructions as its own allocator step would be: before every later instruction (`s`); a
paired free is each CTA's own. In `x`'s own thread program order already orders such an `s`. The grant is carried alone
(`AloneBefore`): the allocator's instructions keep only same-address order with other instructions (S:41123–41124) and
its store is weak (S:41571–41572), so what precedes the grant, and what follows its step, reaches the odd CTA only
through synchronization (`Tests/Pair.lean`, `alloc_store_race`, `alloc_grant_step_only`). A one-CTA allocation's step
has no write another thread observes: its warp-mates wait at weak words, so they are ordered after the grant only
through synchronization (D-TL, at `Step.tcStep`). -/
def Joins (x s : E) : Prop :=
  (G.upd? x).any (· matches .alloc ..) ∧
    ∃ c, G.po c s ∧ ∃ w, G.Hop w c ∧ ∃ t r k k' a b, G.ev x = .own t r k a ∧ G.ev w = .own t r k' b ∧ k < k'

/-- **A step of base causality, from `u` to `v`, that carries operation `x`** (S:7325–7341), one line each:
1. `u` precedes `v` in program order (S:7331), as causality counts it (`CausalPo`);
2. `u` synchronizes with `v` (S:7333), and `x` is of the operations each end orders (`Restricts`): a restricted fence's
   effect "only applies to" its class (S:27046–27054);
3. `u` synchronizes with `v` through `tcgen05`'s fences (`TcSync`), and `x` accesses Tensor Memory: they order "the
   tcgen05 operations across threads" (S:41254–41257), not an ordinary instruction's access, and not `tcgen05`'s
   shared-memory accesses, which "are not subject to the pipelining rules above" (S:41415–41417) and synchronize as
   ordinary memory does;
4. `u` and `v` are pipelined (S:41163–41197);
5. `u` issues `v`, an asynchronous operation being "ordered after prior instructions in the same thread" (S:7229–7230),
   its signal apart: that "is ordered only with respect to the memory operations performed by the same asynchronous
   instruction" (S:7240–7244);
6. `v` starts a launch, and `u` is the work of one that completes first, or a release fence before the call that lets it
   start (`Starts`; S:7284–7300, S:28640–28643).

A step asks which operation it carries only where PTX's text orders some operations and not others. A way from an issue
into its operation's access goes on in two cases: a release operation's write heads its own release pattern ("a release
asynchronous operation that performs a strong write on M", S:7167–7170) and synchronizes, and a pipelined access
precedes the next (4). -/
def Carries (x u v : E) : Prop :=
  G.CausalPo u v ∨
  G.Sync u v ∧ G.Restricts u x ∧ G.Restricts v x ∨
  G.TcSync u v ∧ (∃ l, G.In x l ∧ G.space l = .tmem) ∨
  G.Pipe u v ∨
  G.issueOf v = some u ∧ G.obj v = false ∨
  G.Starts u v

/-- `u` reaches `v` by steps that carry `x`: base causality is "a transitive order" (S:7325, S:7335–7341), and what it
carries across threads is the operation (S:7143–7145, S:7204–7205: "through the transitive nature of causality order"). -/
def Along (x : E) : E → E → Prop := Relation.ReflTransGen (G.Carries x)

/-- What precedes `s` is `x` alone, not what reached `x`: `s` completes `x` (`CompletedBy`, S:7237–7244), performs with
it one paired allocation (`Joins`, S:41551–41553), follows it in program order where `x` is an allocator's step
(`CausalPo`), or waits for the launch of `x`, once it returns "completed", its operations "performed" (`AfterGrid`,
S:28645–28647). A completion carries the work it completes and never what its issuer did before: it "does not
transitively establish ordering with respect to prior instructions from the issuing thread" (S:7240–7244). Going on from
an issue through its operation to a commit's arrive-on (D-CR, at `rel`) would carry the issuer's stores and loads before
the after-fence, which the B300 leaves unordered (T1548,
`litmus/tcgen05/commit-to-peer-after-fence-does-not-carry-issuer-store`, `…-load`). -/
def AloneBefore (x s : E) : Prop := G.CompletedBy x s ∨ G.Joins x s ∨ G.allocator x ∧ G.po x s ∨ G.AfterGrid x s

/-- `x` precedes `y` in base causality order (S:7325–7341): from `x`, or from what it alone precedes (`AloneBefore`), steps
that carry `x` lead to `y`. The relation is reflexive; `ProxyPreserved` requires distinct events. -/
def BaseCause (x y : E) : Prop := ∃ s, Relation.ReflGen G.AloneBefore x s ∧ G.Along x s y

/-- `q` to `f` is a proxy fence of `a`, an access outside the generic proxy: it orders `a`'s proxy with the generic one.

**Where.** `f` is in the CTA that issued `a` (`originCta`) or the one that performs it (`ctaOf`). PTX leaves the place
open: a proxy fence takes "effect within a single thread" and composes "with other forms of synchronization"
(S:27092–27096). NVIDIA's own formal model asks for the access's CTA: "The proxy fence must also be inserted in the same
CTA where the non-generic access is taking place", as "a CTA cannot synchronize a different SM's special-purpose caching"
(Lustig, Cooksey and Giroux, "Mixed-Proxy Extensions for the NVIDIA PTX Memory Consistency Model", ISCA 2022, §5.4, and
its artifact's `proxy_fence_ops`). It treats surfaces, textures and constants; for the asynchronous proxy this is its rule
by analogy. An access there has one CTA, its thread's, and so has an asynchronous access of global memory here. One of a
peer's shared memory has two: its issuer's, which is the paper's, whose `.shared::cluster` window names the peer's memory
(`litmus/proxies/issuer-cluster-proxy-fence-orders-peer-read-before-refill-clean`), and the peer's, where this model
places the access (`ctaOf`, D-PLACE). That the peer's fence counts too is this model's reading, looser than the paper's:
a CTA fences its reads of its own tile and releases, and another refills the tile
(`litmus/proxies/peer-fence-orders-own-read-before-remote-refill-clean`), which the B300 and the H200 never reordered with
the fence and did without it (T465, its arrive at `.cta` scope).

**What.** Each byte `a` accesses is in the state space the fence names: "The memory ordering is limited only to operations
performed on objects in the state space specified. If no state space is specified, then the memory ordering applies on
all state spaces" (S:27100–27102). `.shared::cta` is the fence's own CTA's shared memory (S:3279–3288).

**Which.** `fence.proxy.async`, one event (`q = f`), orders the asynchronous proxy and the generic one both ways
(S:27085–27090). The others are pairs, from the generic proxy only: "A .release proxy fence can form a release sequence
that synchronizes with an acquire sequence that contains a .acquire proxy fence", ordering "a prior memory access
performed via the from-proxykind and a subsequent memory access performed via the to-proxykind" (S:27081–27083,
S:27104–27106). To the asynchronous proxy they are the restricted fences, the release's class holding `a` (`Restricts`);
the acquire, in one of `a`'s CTAs, is then in the cluster of `a`'s bytes, so its class holds `a` too. To the
tensormap proxy, in which a tile copy reads its map (`AsyncOperand.map`), the acquire names that map by its address
(at another address it is another map; its range [a, a+127] holds the map's bytes, S:27068–27070) and the release is a
fence's or `tensormap.cp_fenceproxy`'s of the accesses to that map (D-CFP), on one device: the front end reads both at
`.gpu` alone, whose threads are those "on the same compute device" (S:7032–7034). One half alone orders nothing across
proxies (D-RREL). A launch's start (`IsStart`) orders every proxy but the tensormap's as `fence.proxy.async` does the
asynchronous one, in each CTA of the launch, as each thread has it: CUDA's synchronization participates in the
proxy-preserved order "except for the tensormap-proxy which is not acquired from generic-proxy at CUDA Kernel start"
(S:7313–7316).

Departure from PTX (choice, stricter): D-RREL. A uni-directional fence crosses only in a pair, so a generic access before
a lone release and an asynchronous one after it in its own thread, which PTX orders (S:27081–27083), stay unordered. PTX:
S:27081–27083. Basis: simplicity; PTX's CLC idiom (S:30460–30470) and the hand-offs T815, T816 and T992 hold are pairs;
one production kernel, the edited CUTLASS FP8 GEMM, has `sync_restrict` fences (E-cluster-scope). Tests:
`litmus/proxies/restricted-proxy-release-own-thread-bulk-read-not-stale`,
`litmus/proxies/ring-reader-restricted-proxy-release-bar-sync-holds-reads`,
`litmus/proxies/remote-restricted-thread-release-relaxed-arrive-refill-held`. -/
def ProxyFence (q f a : E) : Prop :=
  G.ctaOf f ∈ [G.ctaOf a, G.originCta a] ∧ match G.ev q, G.ev f with
  | .own _ _ _ (.fence (.proxy _)), .own _ _ _ (.fence (.proxy w)) =>
    q = f ∧ G.proxy a = .async ∧ ∀ l, G.In a l → match w with
      | .generic => True
      | .sp s => G.space l = s ∧ (s = .shared → G.home l = G.ctaOf f)
      | .cluster => G.space l = .shared
  | .own _ _ _ (.fence (.restricted (.sharedCta true))), .own _ _ _ (.fence (.restricted (.sharedCluster true))) =>
    G.proxy a = .async ∧ G.Restricts q a
  | .own _ _ _ (.fence (.tmapRelease b)), .own _ _ _ (.fence (.tmapAcquire m)) =>
    G.deviceOf q = G.deviceOf f ∧ b ∈ [none, some m] ∧ G.operand? a = some (.map m)
  | .own _ _ _ (.asyncWait .start), .own _ _ _ (.asyncWait .start) => q = f ∧ G.proxy a ≠ .tensormap
  | _, _ => False

def IsBulk (x : E) : Prop := ∃ i, G.issueOf x = some i ∧ (G.asyncOp i).any AsyncOp.bulk

/-- From `f` on, which `x` reaches, `x` is ordered as a generic access is: `x` is generic; or `f` is a proxy fence of
`x`; or `f` starts a launch, before which every proxy was released (S:7313–7316); or `x` is an `ld.global.nc` and `f` waits for its launch, whose
end alone completes it, as the load may still be under way when its thread's later release is heard (D-NC, `proxy`); or `x` is a bulk copy's or bulk
reduction's own access and `f` its completion (a `try_cancel` response's too: D-CLCF at `Instr.tryCancel`). A bulk
completion "is followed by an implicit generic-async proxy fence. So the result of the asynchronous operation is made
visible to the generic proxy as soon as its completion is observed" (S:20841–20843). Only the copy's own accesses cross
there, as they are the result the sentence names: a fence at the completion covering every access would order an
unrelated generic write before a later bulk read of it. A peer's generic access after a signal sent by the completion's
observer is ordered too; that reading is open, though never seen broken (T1161;
`litmus/proxies/global-bulk-reduction-wait-release-cluster-relay-no-proxy-fence`, `unseen`).

A `.read` wait (`cp.async.bulk.wait_group.read`) is no such completion: it waits only until the group's operations have
completed "the reading from their source locations" (S:23095–23100), when their writes may still be pending. It orders
the reads it reports (`CompletedBy`), but a generic overwrite of a bulk store's source after it needs a
`fence.proxy.async` on the path between them, which covers the copy's read as it covers any access (S:20837–20839;
`litmus/async/bulk-store-wait-group-read-unfenced-overwrite-races`, and `-repaired` with the fence).

A tile copy's read of its map is complete once anything reports it, a `.read` wait too, which waits for "reading from the
tensormap" (S:23095–23098), so a kernel may then edit the map. No fence could order the two: the tensormap proxy's lead
only into it (S:27013, S:27081–27083), and a completion's implicit one is "generic-async". This is a reading (at a `.read` wait, leaned) of "modifying the source memory location or tensor descriptor … before the
asynchronous operation completes, exhibits undefined behavior" (S:20645–20647): modified later, the descriptor is the
copy's as it was. By that sentence's letter an edit after a `.read` wait still comes too early, as the copy's writes may be
pending; but then `.read` would allow nothing, for a source either, and CUTLASS calls the maps "safe to be modified"
there. On the B300 no copy read an edit made after its completion was seen, or after a group wait of either form, in the
same warp, another or another SM (0 of 14.6 G), where 364 M of 6.1 G read one made after the issue alone (T1830). Tests:
`litmus/proxies/tensormap-reedit-*`. -/
def Surfaces (x f : E) : Prop :=
  G.proxy x = .generic ∨ G.ProxyFence f f x ∨
    (if G.proxy x = .texture then G.AfterGrid x f else G.IsStart f) ∨
    G.IsBulk x ∧ G.CompletedBy x f ∧ (G.proxy x = .tensormap ∨ ∀ t r k n, G.ev f ≠ .own t r k (.asyncWait (.groupRead n)))

/-- `x`, surfaced at `f`, goes on to `e` in the generic proxy, its address becoming `y`'s on the way: they are one, or
the way passes a `fence.proxy.alias`, as "using distinct virtual addresses behaves as if using different proxies"
(S:7051–7053) and "X and Y are aliases and there is an alias proxy fence along the base causality path from X to Y"
(S:7353–7354), or the start of a launch, which crosses proxies (S:7313–7316). The fence acts within its thread, and its
effect composes with synchronization on both sides (S:27089–27096). NVIDIA's formal model has the same rows, the fence
in any CTA between the other two crossings (the paper cited at `ProxyFence`). -/
def Across (x y f e : E) : Prop := G.address x = G.address y ∧ G.Along x f e ∨
  ∃ a, ((∃ t r k, G.ev a = .own t r k (.fence .aliased)) ∨ G.IsStart a) ∧ G.Along x f a ∧ G.Along x a e

/-- Proxy-preserved base causality order (S:7343–7354), an order, so `x ≠ y`: `x` reaches `y`, and either the two are in
one proxy, at one address, and performed in one CTA (S:7350–7351; `ctaOf`), or on its way `x` surfaces in the generic
proxy (`Surfaces`) and goes on to `y`, by a proxy fence of `y` unless `y` is generic (`ProxyFence`). So two generic
accesses need nothing (S:7348), and each end that is not generic crosses in its own CTA, the crossings composing along
the path "with other forms of synchronization" (S:27094–27096). Two asynchronous accesses in different CTAs need both
crossings, as NVIDIA's formal model has it ("Proxy fence for src and dst"; the paper's §5.3: "between non-generic
proxies on different CTAs").

A launch's start is such a crossing on every path that passes it, into and out of the generic proxy, whatever reached
the launches before it (`Starts`): so a launch started after others needs no fence for what they did, and one that only
hears from it needs its own (`litmus/launches/handed-on-by-dependent-then-bulk-load-races`).

PTX's clauses order no other pair in different proxies than aliases (`Across`). So the second case is
a reading of the proxy fences' own text (S:27078–27106), of a bulk copy's implicit fence (S:20841–20843), and of the
paper (at `ProxyFence`). The whole path is `x`'s own (`Along`): a restricted acquire that observes a bulk copy's completion
signal carries on none of the copy's accesses its class leaves out, such as its global reads: the signal alone then reaches
a later access (`litmus/fences/restricted-acquire-bulk-fill-wait-then-overwrite-source-races`) or a later fence
(`litmus/fences/restricted-acquire-carries-signal-not-read-to-proxy-fence-races`), and both race. A peer's bulk copy into this CTA's
shared memory and this CTA's own bulk store of those bytes are both performed in this CTA, a reading, with D-PLACE for
the write after the read.

Departure from PTX (looser): D160. Where two accesses start is no condition. PTX's first two clauses ask that `x` and
`y` be "performed to the same address" (S:7348, S:7350), a memory location's starting address (S:6819–6827). Every
definition that reads this one (`Cause`, for `CohCause` and `Race`) asks only about accesses sharing a byte, so two
base-ordered accesses that overlap at different starting addresses are ordered. PTX: S:7343–7354, S:6819–6827. Basis:
simplicity: one footprint relation, `Overlap`, serves every rule, where the literal reading would make a thread's own
overlapping accesses a mixed-size race. On the B300 such a pair was never seen reordered within one thread (T1542),
though the test's control could detect a reordering only for a store and then a load that hit in L1. Tests:
`litmus/memory/read-overlap-distinct-starts` (a thread's 4-byte store at `x+4`, then its 8-byte load at `x` reading the
initial value: `unseen`; the model forbids it, where the literal reading admits it). -/
def ProxyPreserved (x y : E) : Prop :=
  x ≠ y ∧ (G.BaseCause x y ∧ G.proxy x = G.proxy y ∧ G.ctaOf x = G.ctaOf y ∧ G.address x = G.address y ∨
    ∃ f, G.BaseCause x f ∧ G.Surfaces x f ∧ (G.proxy y = .generic ∧ G.Across x y f y ∨
      ∃ q g, G.ProxyFence q g y ∧ G.Across x y f q ∧ G.Along x q g ∧ G.Along x g y))

/-- An `mbarrier.init` before the signal of an operation issued after it (D-INIT), the one arm of `Cause` PTX does not
give. PTX orders the `init` before the issue it reaches and before the operation's accesses (`Carries`, S:7229–7230);
of the signal it says only that it follows those accesses, with no "ordering with respect to prior instructions from
the issuing thread" (S:7240–7244). So this is an arm of `Cause` and no step of base causality: the `init` is ordered
before the signal and, by it, before nothing else. The object is not named: an `init` of one mbarrier also precedes a
signal on another. That changes nothing, since `Cause` is read only between two accesses that share a byte (`CohCause`,
`Race`).

Departure from PTX (looser): D-INIT. An `mbarrier.init` that reaches an issue precedes its signal. In particular, an
after-fence reached from the `init` orders it before a later `tcgen05.commit`, including when the commit tracks an
intervening MMA. Only the signal is so ordered: on the B300 a one-shot query, which orders nothing (D-Q1), answers true
from the signal of its own thread's later copy or commit (T352, T494, T1413). PTX: S:7237–7244. Basis: hardware,
provisional: compiled order on one B300, hardware's own order untested. A bulk copy right after `init` was credited
to the new object in every trial (18,432 copies, T1407, T1418). After a barrier from the initializing thread, other
warps' and cluster peers' operations never met the bytes from before the `init` (0 of 969,932,800 trials in 244
programs, T1421). In every build the copy or commit waits for the `init` (`hardware/index/mbarrier-lifetime.md`). -/
def MbarInitSignal (x s : E) : Prop :=
  G.IsMbarInit x ∧ G.obj s ∧ ∃ i, G.issueOf s = some i ∧ G.BaseCause x i

/-- `y` follows, in its launch, a `griddepcontrol.wait` for the launch of `x`: the operations it completes
(`AloneBefore`) are also "made visible to the current grid" (S:28645–28647), so to its accesses through every proxy, but
the tensormap's, which not even a start acquires (S:7313–7316), and an `ld.global.nc`'s, which ptxas may issue before
the wait (D-NC, `proxy`), and at every address. The grid's own accesses alone: an arm of `Cause` and no crossing of
`ProxyPreserved`, so nothing composes with it. Another launch that hears from this one needs the fences of its own proxy or address (`litmus/launches/wait-then-flag-third-launch-aliased-load-races`, clean at
one address: `wait-then-flag-third-launch-clean`), and so does this one for what the prerequisite only observed
(`litmus/launches/early-launch-own-store-seen-by-prerequisite-then-aliased-load-races`). -/
def MadeVisible (x y : E) : Prop :=
  G.proxy y ∉ [.tensormap, .texture] ∧ ∃ w, G.AfterGrid x w ∧ G.Along x w y ∧ G.launchAt w = G.launchAt y

/-- Causality order (S:7356–7366): PTX's two clauses (S:7360, S:7362–7363), a `griddepcontrol.wait`'s, and D-INIT. -/
def Cause (x y : E) : Prop :=
  G.ProxyPreserved x y ∨ (∃ z, G.Obs x z ∧ G.ProxyPreserved z y) ∨
    G.MadeVisible x y ∨ G.MbarInitSignal x y

/-- What precedes `y` for a CTA's lifetime (`InLifetime`), an mbarrier phase's window (`UnwaitedPhase`) and a
`try_cancel` issued before a failed response is observed (`RetryCancel`): reaching it (`BaseCause`) or preceding it in
time (`Before`). PTX states none of the three as an order. The disjunction is not closed under composition: `o`
reaching `z` and `z` before `y` give no `BaseOrBefore o y`. That is stricter where `BaseOrBefore` is negated, as in all
three readers, which so find more faults. The relation is reflexive, as `BaseCause` is; its readers ask only about
distinct events. `InLifetime`'s `o` belongs to the home CTA. A remote `y` acts for another CTA (`originCta`), a
`CancelIn` event is a unit's, and neither is an exit. `UnwaitedPhase` compares a query with a read-modify-write
or a signal. `RetryCancel` compares a read with an issue. -/
def BaseOrBefore (x y : E) : Prop := G.BaseCause x y ∨ G.Before x y

/-! ## Admitted executions -/

/-- Well formed:
* each byte a read accesses comes from one write covering it (S:7389–7390; every byte has an initial write,
  S:6873–6876), and the read returns those bytes (`Returns`);
* coherence is an order on overlapping writes (S:7373–7377), each byte's initial write first. It is transitive where a
  chain's ends overlap (`co_trans`), a reading: PTX's order is "transitive" yet relates only overlapping writes, so a
  narrow write, a wide write over it and a narrow write to its other half, ordered so, leave the first and last
  unrelated;
* the Fence-SC order relates only `fence.sc`s (`sc_wf`), every two morally strong ones one way or the other
  (`sc_total`, S:7261–7262, S:27041–27044). PTX's order is "an acyclic partial order" (S:7261). On the pairs `Sync`
  reads, two distinct morally strong fences, it is acyclic by `BaseAcyclic`. Its other pairs, a fence with itself or
  two fences not morally strong, are left free, a reading: no definition reads them.

Departure from PTX (looser): D-TOT. Coherence relates every two overlapping writes (`co_total`), where PTX
leaves two writes in a data race unrelated (S:7375–7377). Through it, `CohCause` states PTX's Coherence axiom
(S:7406–7407). It removes executions PTX admits, so it could hide an outcome or a fault. PTX: S:7373–7377. Basis: an
execution it removes has two overlapping writes neither ordered by causality nor atomic with each other, which is a data
race, and every ordering of the two keeps that race, unless they are two writes of one number (`SameWrite`, D-SAME),
whose orderings differ only in which of them a read takes. Open: no run is known all of whose racy executions it
removes, nor one whose outcome or fault needs reads to take two such writes in turn. A copy's or an MMA's D is one write
over its cells (`Step.Instr.step`), so coherence orders two racing ones whole: an outcome with one last in some of their
common cells and the other last in the rest is not admitted. PTX's vector rule makes a vector access scalar ones
"executed in an unspecified order" (S:6855–6860), and the B300 showed such an outcome in one trial (T944: another warp's
MMA after a spin left a copy's value last in part of the cells). The program races either way, so its race verdict is
unchanged. -/
structure WF : Prop where
  rf_wf : ∀ w l r, G.rf w l r → G.Writes w ∧ G.Reads r ∧ G.In w l ∧ G.In r l
  rf_total : ∀ r l, G.Reads r → G.In r l → ∃ w, G.rf w l r
  rf_unique : ∀ w w' l r, G.rf w l r → G.rf w' l r → w = w'
  rv_wf : ∀ r, G.Reads r → G.Returns (fun w l => G.rf w l r) (G.fp r) (G.rv r)
  co_wf : ∀ a b, G.co a b → G.Writes a ∧ G.Writes b ∧ G.Overlap a b
  co_irrefl : ∀ a, ¬G.co a a
  co_trans : ∀ a b c, G.co a b → G.co b c → G.Overlap a c → G.co a c
  co_total : ∀ a b, G.Writes a → G.Writes b → G.Overlap a b → a ≠ b → G.co a b ∨ G.co b a
  co_init : ∀ a b, G.IsInit a → G.Writes b → G.Overlap a b → a ≠ b → G.co a b
  sc_wf : ∀ a b, G.sc a b → G.ScFence a ∧ G.ScFence b
  sc_total : ∀ a b, G.ScFence a → G.ScFence b → G.MorallyStrong a b → a ≠ b → G.sc a b ∨ G.sc b a

/-- No Thin Air (S:7472–7477): no event precedes itself through dependencies and what waits hold (`Before`). PTX
forbids a value "self-satisfying through chains of instruction dependencies and inter-thread communication"
(S:7474–7477). What a wait holds is read as depending on the wait: a spin's exit is a control dependency of what follows
it, an instruction that blocks and a completion that waits "until" its operations are done (S:23078–23093) hold what
follows them by that order, and an issue holds its operation's events. So nothing waits for itself, no read returns a
write it precedes, and no wait returns a value that
its own hold produces through reads that do not wait (`litmus/memory/lb-relayed-through-two-relaxed-atomics`, forbidden;
`litmus/async/two-bulk-stores-lb-through-group-waits`, forbidden, undecided).

Departure from PTX (both): D-NTA. No value is self-satisfying through reads-from, what an asynchronous operation reads
and what waits hold. Stricter: a thread's other data, address and control dependencies are no edge, so a store whose
value, address or execution depends on a load may precede it unless the load waits and holds it. So the model admits
values that PTX's own load-buffering example with dependencies forbids, where PTX allows only `x == 0 AND y == 0`
(S:7479–7504; `litmus/memory/manual-lb-data-deps`, forbidden, admitted). Cost: no claim holds only because such a
dependency excludes a speculated run. A program PTX keeps race-free that way is judged racy
(`litmus/memory/lb-weak-load-one-shot-nonzero-branch-gate`), and an outcome only No Thin Air forbids is admitted
(`litmus/memory/lb-relaxed-gpu-one-shot-nonzero-branch-gate`). Looser: a bulk operation's write waits for all its
unit's read, where its own bytes would do, so an element of a reduction that lands before the last source byte is read
is not admitted (such a program races, and no record shows the outcome); and what a wait holds is an edge where PTX's
text names an order but no dependency, as from a copy's source read through its completion to what follows the group
wait, and where ptxas drops the dependency it names: a loop that can never repeat is still a wait (D-TIME), and ptxas
may delete it and issue the store after it first (T578). PTX: S:7472–7531, S:23078–23093. Basis: no rule of the model
relies on static analysis of values or dependencies, which would guess at what ptxas keeps. ptxas drops guards and
dependencies PTX's text would count: it deletes a spin made dead by forwarding and issues the later store
unconditionally (T578, T297), and it merges two loads of one word, deleting the guard on their agreement (T604;
`hardware/index/dependencies.md`). Stores ptxas keeps behind the load were never seen to load-buffer (T016, T117,
T879), so the stricter side costs completeness only. What a wait holds is the order compiled code keeps (D-TIME's
basis, at `Enables`), the dead loop aside. -/
def NoThinAir : Prop := ∀ x, ¬G.Before x x

/-- Every blocking access reads a value on which it answers true; for a rendezvous' wait, its word counts every
participant (`Cond.reached`, `Step.syncEvs`). -/
def WaitsSatisfied : Prop := ∀ r, ∀ a ∈ G.acc? r, a.2.blocks → a.2.answers

/-- Every start of a launch and every `griddepcontrol.wait` follows the end of each thread it waits for (S:7284–7300,
S:28645–28647), and a launch starts before one that may be in flight has ended only once that one lets it (`LetsGo`). -/
def GridsEnded : Prop := (∀ w t, G.WaitsFor w t → G.Ended (fun _ => True) t) ∧
  ∀ w t t', G.IsStart w → G.thOf w = some t' → G.InFlight t t' → G.LetsGo (fun _ => True) t

/-- Communication order (S:7384–7398): a write before an overlapping read that returns a byte of it; a write before
an overlapping write after it in coherence; a read before an overlapping write that follows, in coherence, the source
of a byte both access. Like PTX's axioms, it reads coherence at the bytes both access (Causality's "for any byte
accessed by both R and W", S:7576–7577). -/
def Com (a b : E) : Prop :=
  (∃ l, G.rf a l b) ∨ G.co a b ∨ ∃ w l, G.rf w l a ∧ G.In b l ∧ a ≠ b ∧ G.co w b

/-- Coherence and Causality as one condition (S:7404–7408, S:7569–7579): "Relations in communication order cannot
contradict causality order" (S:7571–7572).
`Com`'s reads-from arm gives Causality's first sentence: a read returns no overlapping write causally after it. Its
from-read arm gives the second: no write coherence-before an overlapping write causally before the read. Its coherence
arm gives Coherence, "If a write W precedes an overlapping write W' in causality order, then W must precede W' in
coherence order", which says no more, since coherence relates every two overlapping writes (D-TOT, `WF.co_total`). -/
def CohCause : Prop := ∀ a b, G.Com a b → ¬G.Cause b a

/-- Base causality is an order (S:7325): no event comes back to itself by steps that carry every operation, which program
order, synchronization, pipelines, an issue and a launch's end are, and a step through a restricted fence or `tcgen05`'s
synchronization is not (`Carries`). PTX's axioms do not say that "a transitive order" is irreflexive, so a ring that
carries one class of operations alone is admitted (`litmus/fences/restricted-fences-ring-around-shared-load`). A
completion is no such step (`AloneBefore`): asynchronous operations "are not part of the program order" (S:7229–7230),
and a bulk copy's complete-tx "does not transitively establish ordering with respect to prior instructions from the
issuing thread" (S:7240–7244). So a ring that closes only through completions is left to `NoThinAir` where what a wait
holds (`Enables`) carries it, and admitted where nothing does: `Rows.relay2`'s two bulk copies with a non-blocking
acquire load, and `litmus/async/bulk-copy-complete-tx-acquire-load-cycle` and
`litmus/tcgen05/commit-after-fence-acquire-load-cycle`, whose acquire load does not block, so it holds nothing
(`Rows.orderRows`). With `Sync`'s Fence-SC disjunct, this is also PTX's Fence-SC axiom, "Fence-SC order cannot
contradict causality order" (S:7412–7414), wherever these steps order two fences. They do not where a
`griddepcontrol.wait` stands between: it follows a prerequisite launch's fence alone (`AloneBefore`), so the Fence-SC
order may still put that fence after one past the wait (stricter); PTX says of the wait only that "memory operations"
are performed and visible (S:28645–28647). -/
def BaseAcyclic : Prop := ∀ x, ¬Relation.TransGen (fun u v => ∀ z, G.Carries z u v) x x

/-- A read-modify-write follows in coherence each write it reads.

PTX's atomicity axioms (S:7419–7436) follow from `ScPerLoc`: a read `r` that reads a byte from a write `u` atomic with
it (single-copy, S:7421–7427), or follows `u` in coherence (a read-modify-write, S:7431–7436), and reads another byte
from a write before `u` in coherence, closes a cycle of communication between `r` and `u` (`Exec.Admitted.atomic`,
`Proofs/Kit/Facts.lean`). This rule is no part of them. For a pair atomic with each other, an object's steps included
(D-C1), it follows from `ScPerLoc` too. For any other pair, such as a weak write that a cross-CTA atomic reads,
causality ordering the pair gives it in one order and forbids the other (`CohCause`), and otherwise the two race
(`Race`); so it removes only executions in which they race.

Departure from PTX (looser): D-RMW. PTX admits the executions the rule removes, its atomicity binding a
read-modify-write only to the writes it is morally strong with. PTX: S:7419–7436. Basis: No Thin Air follows no
dependency through a thread's registers (D-NTA), so without the rule an atomic could return a racing store that another
thread makes only on that answer, and a program PTX calls clean would be judged bad by that run (argued by hand, not
decided in Lean). Tests: `litmus/memory/rmw-non-morally-strong-reads-co-later-write` (unseen; the outcome forbidden). -/
def RmwAfterSource : Prop := ∀ w l r, G.rf w l r → G.Writes r → G.co w r

/-- Sequential consistency per location (S:7538–7542), between events atomic with each other (`AtomicWith`, D-C1):
among such events, pairwise, program order and communication order form no cycle. A cycle needs communication, since
program order is strict. Its memory operations all touch the byte of that communication (`AtomicWith` requires
complete overlap). Any other event only connects two program-order edges, already ordered directly. PTX's atomicity
axioms follow (S:7419–7436, `Exec.Admitted.atomic`). Open corner: PTX makes overlapping atomic operations whose scopes
include each other atomic "irrespective of whether the two operations A1 and A2 overlap partially or completely"
(S:7131–7137), but the model states it for complete overlap only (`MorallyStrong`). Two partially overlapping atomics
may both read what preceded them (`litmus/memory/mixed-size-atomic-lost-update`, forbidden, admitted); the program is
a mixed-size race (`Race`), so it is judged bad. -/
def ScPerLoc : Prop :=
  ∀ S : Set E, (∀ a b : S, G.AtomicWith a b) →
    ∀ x : S, ¬Relation.TransGen (fun a b : S => G.po a b ∨ G.Com a b) x x

/-- An execution the model admits: well formed, each blocking access answered, satisfying PTX's axioms
(S:7401–7662). -/
structure Admitted : Prop where
  wf : G.WF
  noThinAir : G.NoThinAir
  waitsSatisfied : G.WaitsSatisfied
  gridsEnded : G.GridsEnded
  cohCause : G.CohCause
  baseAcyclic : G.BaseAcyclic
  rmwAfterSource : G.RmwAfterSource
  scPerLoc : G.ScPerLoc

/-! ## Faults -/

/-- `y` acts on behalf of one CTA on a shared byte or Tensor Memory cell that another CTA holds: through
`.shared::cluster` (S:1664–1669), or as a paired `tcgen05` operation on the peer's (S:40984–40990: "the peer CTA should
be active and should not have exited"). The paired cases are a paired allocation's grant, an MMA's or copy's unit in
the peer's cells, and the pick-up of a paired allocation's base in the even CTA's shared memory (`Instr.step`'s
`.alloc`).

Departure from PTX (looser): D-EXIT. A CTA's own work needs no lifetime but a `try_cancel`'s response (`CancelIn`): a
copy or reduction it issued and never waited for may still read or write its shared memory after its last thread exits,
where PTX gives that memory "the same lifetime as the block". PTX: S:1729–1731, S:2852–2853. Basis: hardware: on the
B300 and the H200 no CTA took over an exited one's shared memory before such accesses ended: bulk copies into it (T601),
`cp.async` copies into it (T780), and the reads of tensor stores (T747) and of bulk reductions (T794). CUTLASS's
epilogues exit with bulk stores pending. Tests: `litmus/async/epilogue-bulk-store-exit-without-wait-group-clean`,
`litmus/admission/exited-cta-pending-bulk-copy-shared-cta-clean`. -/
def Remote (y : E) (l : I.Loc) : Prop :=
  G.IsMemOp y ∧ G.In y l ∧ (G.space l = .shared ∨ G.space l = .tmem) ∧ G.originCta y ≠ G.home l

/-- `y` lies within CTA `c`'s lifetime: "the shared memory of the peer CTA exists before communicating with it via
shared memory and the peer CTA hasn't exited before completing the shared memory operation" (S:1666–1669). Some thread
event of `c` precedes `y`, and `y` precedes an exit of `c`'s, each by causality or by execution precedence
(`BaseOrBefore`): the CTA ends with its last thread, not with a warp that exits early. The rule is about time, so
execution precedence is enough. A destination whose acquiring wait reads a store's value before its exit outlives the
store. On hardware, a CTA that polled one word of each 16-byte store sent to it until that word showed the last value
sent, then exited, gave 32 clean launches at every delay, while waiting for only some of the stores faulted (T734).

The wait need not read the remote access itself. A value that depends on it (`Dep`, in `Before`) and reaches a thread of
`c` before the exit shows it complete, as where `c`'s own atomic adds to what a peer's atomic left and another warp of
`c` waits for the sum. Tests: `litmus/admission/remote-atomic-read-by-home-atomic-awaited-before-exit-clean`,
`litmus/admission/exit-after-counting-two-relaxed-remote-atomics-clean`. -/
def InLifetime (c : I.Cta) (y : E) : Prop :=
  (∃ o, G.IsThread o ∧ G.ctaOf o = c ∧ G.BaseOrBefore o y) ∧ ∃ e, G.IsExit e ∧ G.ctaOf e = c ∧ G.BaseOrBefore y e

/-- `y` is a `try_cancel`'s work at `l`, its response's write or its signal, performed in the CTA whose shared memory
it reaches (`Instr.tryCancel`). "The behavior of instruction with .multicast::cluster::all qualifier is undefined if any
CTA in the cluster is exited" (S:30367–30368), and each CTA of the cluster receives the response. So each unit needs
the lifetime of the CTA it lands in, the issuer's own included. This is read per copy: a CTA that exits after its own
copy has landed leaves the others' defined.

Departure from PTX (choice, stricter): D-CLCX. A plain `try_cancel`'s unit needs its CTA's lifetime too, where PTX
names the multicast form alone (S:30367–30368), since a unit does not record the form. PTX: S:30367–30368. Basis:
simplicity. CUTLASS's example 70, its SM100 stream-K and FP8 amax GEMMs and FlashAttention 4's causal kernel meet it:
in each, every CTA is its own cluster, and the issuing warp waits for every response with an acquiring wait in a retry
loop before any path to its exit. A fault forbids no outcome a machine showed. -/
def CancelIn (y : E) (l : I.Loc) : Prop := G.In y l ∧ ∃ i r, G.Issued y i (.tryCancel r)

/-- An access outside the lifetime it needs: a remote one's home CTA's (S:1666–1669), a `try_cancel`'s CTA's
(S:30367–30368). -/
def OutsideLifetime : Prop := ∃ y l, (G.Remote y l ∨ G.CancelIn y l) ∧ ¬G.InLifetime (G.home l) y

/-- A read of leftover contents in memory whose value nothing vouches for: a thread's `.local` memory (S:2915,
S:4177–4179), or what a Tensor Memory allocation granted (S:41445–41451). In `.shared` and `.global` memory such a read,
of what nothing initialized or what `mbarrier.inval` left (S:29201–29206), is none: it returns some number (`Returns`).

Departure from PTX (stricter): D-LO. Contents nobody wrote are no constant. PTX's initial write gives a byte no
initializer covers "an unknown but constant value" (S:6873–6876). Here each read of a `.shared` or `.global` one returns
a number of its own (`Returns`), and reading a `.local` one faults, as reading a register nobody wrote does (D82). So
does reading a new Tensor Memory allocation's columns, for which PTX states no value (S:41445–41451, S:38652–38656).
PTX: S:6873–6876, S:41445–41451. Basis: simplicity: such contents have no value to name; whether ptxas gives an
unwritten `.local` byte one value at every use is not known, and it does not for a register (T1000). For Tensor Memory
no value is the machine's: on the B300 a reallocated cell kept its value while the other tenant was idle (T1152, T1154)
and lost it while the tenant was busy (T1195). Tests:
`litmus/tcgen05/dealloc-realloc-same-columns-lost-one-lane`, `litmus/memory/local-read-before-write-leftover-bad`,
`litmus/admission/unwritten-shared-read-returns-leftover`, `litmus/memory/unwritten-shared-word-loaded-and-dropped-clean`,
`litmus/admission/initial-byte-constant` (the constant: forbidden; admitted). -/
def ReadsLeftover (i : E) : Prop :=
  G.obj i = false ∧ ∃ w l, G.rf w l i ∧ G.wv w = .leftover ∧ (G.space l = .local ∨ G.space l = .tmem)

/-- `a` and `b` write one number over one footprint: each only writes, their footprints are one list of locations, and
their values one number, so at each location both write the same slice (`Val.part`). An object's state is no number.

Departure from PTX (looser): D-SAME. Two such writes do not race (`RaceAt`), where PTX calls any two
conflicting operations that are neither causality-ordered nor morally strong a data race, whatever they write
(S:7116–7119). Theirs would be a uniform-size data race, which PTX's axioms still describe (S:7126–7129): whichever of
the two a read takes, it reads the same bytes. A read that races with either still races, a read-modify-write included,
as do two writes that differ in a byte or overlap only partially, the latter a mixed-size race the axioms leave
undescribed (S:7127–7128). It also excuses two `cp.async` of one group that copy one number to one location, which PTX
calls undefined behavior, the group ordering neither (S:20989–20991). The number is the one the model computes: two
MMAs of one input give one by MMA-Sim's measured function (D15), and two unmarked `add`, `sub` or `mul` of one input
one by their unfused `.rn` form (D-UNF), though compiled code that fuses one thread's and not the other's (T1555) writes
two. PTX: S:7116–7119, S:7124–7129, S:20989–20991. Basis: simplicity of the production kernels, which store one
value from several lanes with nothing ordering the stores: the CUTLASS GEMM's epilogue issues each output tile's bulk
store from all 32 lanes of its store warp, and SGLang's FP8 quantizers store each scale byte and warp maximum from every
lane that computed it. Open: coherence orders the two (D-TOT), where PTX
leaves them unrelated (S:7375–7377), so reads that take them in turn, one, then the other, then the first again, are not
admitted. Tests: `litmus/memory/same-value-stores-two-ctas-clean` and the racing twins its note names,
`litmus/async/same-value-bulk-copies-two-ctas-clean`, `litmus/async/cp-async-one-group-same-value-clean`. -/
def SameWrite (a b : E) : Prop :=
  G.WriteOnly a ∧ G.WriteOnly b ∧ G.fp a = G.fp b ∧ G.wv a = G.wv b ∧ (G.wv a matches .num _)

/-- A data race at location `l` (S:7116–7119), naming the writer first. No event races with itself: a thread's is
morally strong with itself, and a unit's writes do not race with one another. A unit's write does race with its read of
an operand (`operand?`): "modifying the source memory location or tensor descriptor … before the asynchronous operation
completes, exhibits undefined behavior" (S:20645–20647), and "the source memory of an A or B matrix must not be modified
while the MMA instruction using those matrices has not completed" (S:42460–42462). A block-scaled MMA's scales, which
PTX does not name there, are read alike. Its accumulator is no such operand: the MMA reads D's old cells to add to them.
Two writes of one number do not race (`SameWrite`, D-SAME). Tests:
`litmus/async/tile-store-over-own-map-races`, `litmus/tcgen05/mma-d-over-own-tmem-a-races`. -/
def RaceAt (l : I.Loc) : Prop :=
  ∃ a b, G.Writes a ∧ G.IsMemOp b ∧ ¬G.IsInit a ∧ ¬G.IsInit b ∧ G.In a l ∧ G.In b l ∧
    (G.SameUnit a b → (G.operand? b).any (· != .acc)) ∧ ¬G.AtomicWith a b ∧ ¬G.Cause a b ∧ ¬G.Cause b a ∧
    ¬G.SameWrite a b

/-- A data race at some location. A mixed-size one (S:7124–7129) is a `Race` like any other, judged on admitted
executions.

Departure from PTX (looser): D159. The axioms apply to every execution (`Admitted`), a program with a
mixed-size data race included, where PTX says "The axioms in the memory consistency model do not apply if a PTX program
contains one or more mixed-size data-races" (S:7127–7128). Such a program is judged bad by its race in an admitted
execution, whatever the axioms say beyond it, as C++ judges races on consistent executions; executions the axioms
exclude are not searched for races. PTX: S:7124–7129. Basis: simplicity, one judgment for every program. Tests:
`litmus/memory/mp-u64-data-u16-racer-flag-relaxed` (T224's 16-bit writer and wider reader). -/
def Race : Prop := ∃ l, G.RaceAt l

/-- An mbarrier update after which the phase may complete (D58).

Departure from PTX (stricter): D58. The phase window (`UnwaitedPhase`) binds every update after which the phase may
complete: a thread's mbarrier update (`Upd.mb`, `Upd.mbInc`) and every completion's signal, an `expect_tx` and a
`complete_tx` as well as an arrive-on. So a copy landing in the next phase before a wait has shown the previous phase
complete faults, as does an `expect_tx` there. PTX: S:28897–28899 names the arrive-on only; S:28904–28905 names
arrivals and transaction-count updates together as what advances a phase. Basis: hardware. Two 4112-byte copies
against an `expect_tx` of 4112 were credited in pieces, skipped zero and left phase 0 open past 10^8 cycles in 78.9% of
B300 trials and 89.8% of H200 trials (T1329). -/
def mbUpdate (e : E) : Prop := (∃ arr tx, G.upd? e = some (.mb arr tx)) ∨ G.upd? e = some .mbInc

/-- An mbarrier update outside the phase window (S:28895–28897, S:29910–29914; D58): it reads a phase after the
first, and no query answering true on that phase precedes it (`BaseOrBefore`). The window is one object's: the query
reads the object the update reads, with no write that reads nothing (a re-`init`) between them in coherence. -/
def UnwaitedPhase : Prop :=
  ∃ a, G.mbUpdate a ∧ (G.rv a).phase ≥ 1 ∧ ¬∃ w, (∃ x ∈ G.acc? w, x.2.query ∧ x.2.answers) ∧ G.SameFp w a ∧
    (G.rv w).phase = (G.rv a).phase ∧ G.BaseOrBefore w a ∧
    ¬∃ s l f, G.rf s l w ∧ ¬G.Reads f ∧ G.co s f ∧ G.co f a

/-- An access outside its definition, the one validity rule (S:28747–28750, S:28813–28846, S:17859–17861,
S:18363–18365, S:27282–27284, S:27710–27712): an event undefined on what it read (`Op.defined`); a write that reads
nothing, such as a store or an `mbarrier.init`, immediately after an object's state in coherence; or an access with a
scope (`strong`: `.relaxed`, `.acquire`, `.release`, `atom`, `red`) on a `.local` byte. A kernel parameter is
read-only (S:2921–2924, S:3112–3115) by the decode: no instruction writes the `.param` window, and no address outside
it names a parameter's byte (D-PWIN, `Front/Decode.lean`'s `Vars.locateIn`). Open corner: `Front.strengthOf` decodes
`.volatile` as `.relaxed.sys` (S:6983–6985), which the event cannot tell from `.relaxed`, so a `.volatile` access on
`.local`, which PTX permits (S:17865–17868, S:18369–18372), also faults here (`SURFACE.md`, Open corners). None of the
kernels examined uses `.volatile` on `.local`. -/
def Invalid : Prop :=
  (∃ e, ∃ a ∈ G.acc? e, a.2.defined = false) ∨
  (∃ w w', G.co w w' ∧ (∀ x, G.co w x → ¬G.co x w') ∧ (G.wv w).obj ∧ ¬G.Reads w') ∨
  ∃ e l, G.strong e ∧ G.In e l ∧ G.space l = .local

/-- An object held at the end (`Val.owed`): an object's coherence-last state is one PTX does not let a kernel end in,
either an allocator still holding Tensor Memory (S:41464–41465) or a warpgroup's `setmaxnreg` round that some of its
threads never joined (S:46456–46457). -/
def Leak : Prop := ∃ w, (G.wv w).owed ∧ ∀ w', ¬G.co w w'

/-- **Issuing `try_cancel` after observing a failed one** (S:30378–30379: "If the executing CTA has already observed
the completion of a `clusterlaunchcontrol.try_cancel` instruction as failed, then the behavior of issuing a subsequent
`clusterlaunchcontrol.try_cancel` instruction is undefined"). A `try_cancel` issue `i₁` failed
(`G.answer r₁ = some none`), and a thread's read `rd` read its unit's response write `w`. This source of `rf` reads
nothing, excluding the mbarrier signal whose arrival carries no verdict (S:30373–30376). The read is a thread's
(`IsThread`), so `ctaOf rd` is the reading thread's CTA, not a shared byte's home or a copy's issuer, and a unit's copy
of the response that no thread reads is no observation. Meanwhile another `try_cancel` step `(t₂, q₂) ≠ (t₁, q₁)` in
that CTA issued `i₂` without preceding `rd` (`¬G.BaseOrBefore i₂ rd`). Steps, not issues, are compared, as one
multicast step emits one issue per destination CTA of the cluster (S:30353–30357). An issue ordered before the
observation, still in flight when `rd` reads, does not fault; one after `rd` or unordered with it does. -/
def RetryCancel : Prop :=
  ∃ i₁ w l rd i₂, G.issueOf w = some i₁ ∧ ¬G.Reads w ∧ G.rf w l rd ∧ G.IsThread rd ∧
    G.ctaOf rd = G.ctaOf i₂ ∧ ¬G.BaseOrBefore i₂ rd ∧
    ∃ t₁ q₁ k₁ r₁ t₂ q₂ k₂ r₂, G.ev i₁ = .own t₁ q₁ k₁ (.issue (.tryCancel r₁)) ∧ G.answer r₁ = some none ∧
      G.ev i₂ = .own t₂ q₂ k₂ (.issue (.tryCancel r₂)) ∧ (t₁, q₁) ≠ (t₂, q₂)

/-- A line failed (`Fails`): PTX leaves undefined what the thread executed, or it trapped. -/
def Failed : Prop := ∃ e t r k, G.ev e = .own t r k .fail

/-- **Something went wrong**: a race, a read of leftover private contents (`ReadsLeftover`), an update outside its phase window, an access
outside its definition, a `try_cancel` issued in a CTA without preceding an observation there of a failed `try_cancel`
response (`RetryCancel`, S:30378–30379), or a line that failed. These are faults that an execution of runs stopped
anywhere shows just as a complete run's does (`Prog.Safe`). -/
def Wrong : Prop :=
  G.Race ∨ (∃ i, G.ReadsLeftover i) ∨ G.UnwaitedPhase ∨ G.Invalid ∨ G.RetryCancel ∨ G.Failed

/-- **A fault**: something went wrong (`Wrong`), or an obligation PTX places on the end is unmet: a remote access or
a `try_cancel`'s response not within its CTA's lifetime (`OutsideLifetime`, S:1666–1669, S:30367–30368), or an object
still held (`Leak`: Tensor Memory, S:41464–41465; a warpgroup's `setmaxnreg` round, S:46456–46457). A run stopped
before its end shows these two whatever it does next (no exit yet, no `dealloc` yet, a warp not yet at its
`setmaxnreg`), so they are judged on complete runs only (`Prog.Safe`). -/
def Faulty : Prop :=
  G.Wrong ∨ G.OutsideLifetime ∨ G.Leak

/-! ## Progress -/

/-- `H` is an execution of the events `D` of `G` alone: its events, values read included, its runs and its layout are
`G`'s. The values a done read returned are the ones its thread's run went on with, so a run stops only in a state it can
reach. -/
def RestrictsTo (D : E → Prop) (H : Exec I {e // D e}) : Prop :=
  (∀ x, (H.ev x).mapE Subtype.val = G.ev x.1) ∧ H.ro = G.ro ∧ H.cta = G.cta ∧ H.clu = G.clu ∧
    H.space = G.space ∧ H.home = G.home ∧ H.answer = G.answer

/-- With the events `D` done, thread event `b` is where its thread waits: a blocking event not done, every event
before it in program order done. -/
def WaitsAt (D : E → Prop) (b : E) : Prop := ¬D b ∧ G.blocks b ∧ ∀ a, G.po a b → D a

/-- What keeps a waiting event from returning (D-FAIR below). A blocking access needs only its thread's
prior events, already done (`WaitsAt`). Its condition fails on the coherence-last values of a nonempty footprint.
In a program, every location has at least one done write (`Prog.evAt` and `HangAt`, initial values, S:6873–6876). -/
def Blocked (D : E → Prop) (H : Exec I {e // D e}) (b : E) : Prop :=
  let src := fun w l => G.In b l ∧ H.Writes w ∧ H.In w l ∧ ∀ w', H.Writes w' → H.In w' l → ¬H.co w w'
  G.fp b ≠ [] ∧ ∃ v, H.Returns src (G.fp b) v ∧ ((G.acc? b).map fun a => (a.2.withVal v).answers) = some false

/-- The devices can hold the clusters `R`, each whole, as a CTA's threads execute concurrently (S:1764–1765) and a
cluster's CTAs with them (S:1666), when the events `D` are done: every thread that has done something is in one of them,
and a held cluster's launch has started, so its prerequisites have ended, and each CTA of those that may be in flight has
let it start (`LetsGo`). -/
def Holds (D : E → Prop) (R : I.Clu → Prop) : Prop :=
  (∀ e, G.IsThread e → D e → R (G.cluOf e)) ∧ ∀ t t', R (G.clu (G.cta t')) →
    (G.Prereq t t' → G.Ended D t) ∧ (G.InFlight t t' → G.LetsGo D t)

/-- With the events `D` done and the clusters `R` held, `e` waits for launches: it is, in a held cluster, a
`griddepcontrol.wait` for a launch not ended, or after one; or its cluster is not held, as a prerequisite has not ended, in flight or
not ("There is no guarantee that the dependent will launch before the completion of the current grid", S:28637–28639), or
as a cluster of another launch, not ended, is held on its device. Two launches on one device may not fit together
(D-FAIR). -/
def KeptBack (D : E → Prop) (R : I.Clu → Prop) (e : E) : Prop := ∃ t', G.thOf e = some t' ∧
  (R (G.clu (G.cta t')) ∧ (∃ w t, G.WaitsFor w t ∧ ¬G.Ended D t ∧ (w = e ∨ G.po w e)) ∨
    ¬R (G.clu (G.cta t')) ∧ ((∃ t, (G.Prereq t t' ∨ G.InFlight t t') ∧ ¬G.Ended D t) ∨
      ∃ t, R (G.clu (G.cta t)) ∧ ¬G.Ended D t ∧ G.launchOf t ≠ G.launchOf t' ∧
        I.host.device (G.launchOf t) = I.host.device (G.launchOf t')))

/-- A stall at the done events `D`, the devices holding the clusters `R` (of one launch, all, the default): the
execution can stop there for good with some thread not ended. That each thread whose events are all done has ended is
read off the runs (`Prog.Hangs`). The conditions:
* `D` holds every initial value and every issued unit's events, as an asynchronous operation completes; a done unit's
  issue and the read a done copy copies are done by `RestrictsTo`'s typing.
* The devices can hold `R` (`Holds`). In a held cluster `D` holds each thread's events up to the one it waits at: those
  not done are that wait and what follows it. A thread of no held cluster has done nothing and waits for launches
  (`KeptBack`). Some thread event is not done.
* An execution of the events `D` alone is admitted, with its coherence orders rather than a sequentially consistent
  memory. Each waiting event's condition, in a held cluster, fails on a value it returns from the coherence-last writes
  of its bytes (`Blocked`). An empty footprint holds no value to fail on.

For a program satisfying `Prog.Launch` (`Proofs/Kit/Participants.lean`; every kernel launch does), fairness rules out
leaving an enabled step idle forever. If waits alone keep all unfinished threads from advancing, each wait must fail on
the last values above. This says nothing about whether a step is defined or whether its other guards can be met.
ptxas may issue a plain store before a relaxed wait it stands after (T1201). No store past the wait is done here. In a
safe program of one launch such a store stops nobody: at any state reached step by step some threads can take their
next records, and before the store none of them touches its bytes but to write the same number, as the two would race
(`Proofs/Exist/Early.lean`, `goes_on_early`, for a store its thread makes whatever it still waits for, and no fence,
acquire, completion wait or read of those bytes before it, which keep compiled code from moving it). At a state
reached only by relaxed accesses out of order, and for several launches, this is argued, not proved.

Only the program's events, runs, values read and layout bear on a stall, independently of `G`'s reads-from
or coherence. A rendezvous whose participant never arrives because it exited or waits elsewhere hangs here.
Its wait's count fails on its word's last count (D-EX, `Step.syncEvs`). The checker searches for such states.

Departure from PTX (premise, looser): D-FAIR. The launch fits the GPU: every CTA it starts (one whose cluster no
`try_cancel` cancels, S:30336–30337) is resident at once, so every thread runs until it ends or waits, an enabled step
eventually running; and a waiting read eventually reads its location's coherence-last write. PTX runs a CTA's threads
concurrently (S:1764–1765), and a cluster's CTAs (S:1666), restarts a completed barrier's waiters "without delay"
(S:26709) and resumes a `try_wait` when its phase completes (S:29886–29887). But it distributes a grid's CTAs to SMs
"with available execution capacity" (S:1762–1766), so CTAs outside one cluster are resident together only when the
launch fits, and it promises eventual visibility only from one proxy to another (S:7075–7094), not within one. PTX:
S:1666, S:1762–1766, S:7075–7094, S:29882–29891. Basis: the litmus launches are small (one thread per CTA or a few
warps, at most eight CTAs), and every CTA is resident on the machines; a claim that every run ends needs eventual
visibility, which PTX's text does not give within one proxy. A run that never waits and never ends, such as a loop the
front end does not recognize whose branch back is always taken (S:26343–26353), reaches no such state: `HangAt` does not
state a livelock. Of several launches (`HostProgram`), two on one device may fail to fit together, so one may wait until
the other ends, and one launch always fits (`KeptBack`; S:1762–1766). Its premises are that a launch the host lets start
before its prerequisite ends runs on the prerequisite's device, and that the host makes every launch without waiting for
another and gives launches with no order between them no common queue, in which one could wait behind the other. -/
def HangAt (D : E → Prop) (R : I.Clu → Prop := fun _ => True) : Prop :=
  (∀ e, G.IsInit e → D e) ∧
    (G.Holds D R ∧ ∀ e, G.IsThread e →
      (¬D e ↔ R (G.cluOf e) ∧ (∃ b, G.WaitsAt D b ∧ (b = e ∨ G.po b e)) ∨ G.KeptBack D R e)) ∧
    (∀ u e, D e → G.issueOf u = some e → D u) ∧ (∃ e, G.IsThread e ∧ ¬D e) ∧
    ∃ H : Exec I {e // D e}, G.RestrictsTo D H ∧ H.Admitted ∧ ∀ b, G.WaitsAt D b → R (G.cluOf b) → G.Blocked D H b

end Exec
end Lachesis
