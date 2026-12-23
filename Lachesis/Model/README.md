# The model

The model states PTX's semantics as relations in Lean: a step relation for each thread, and a memory model over the executions of the threads' runs. The ten modules listed below are trusted ([trusted.txt](../trusted.txt)). Each departure from PTX is marked where it applies (`Departure from PTX (…): D…`) and listed in [SURFACE.md](../SURFACE.md).

Read the modules in this order. The last five concern values and can be read at any point.

1. [Syntax.lean](Syntax.lean): what the thread step reads. PTX's qualifiers are types (`Strength`, `Scope`, `Space`). `Instr` is the instruction type, with one constructor per kind of line the front end emits. `Env` is what the launch fixes for a thread: where each address points (`Env.locate`, `Env.bytes`), its CTA's barriers and its warp's meetings. `TState` is the thread state, such as its pc, its registers and the warp meetings it has made.
2. [Event.lean](Event.lean): one event type (`Event`) for the thread step and the memory model. An event is a location's initial value (S:6873–6876), a thread's action, or an access by the asynchronous operation an instruction started (S:7226–7244). An access (`Access`) records its bytes and what it does (`Op`). Updates and conditions are first-order codes (`Upd`, `Cond`), and object states, such as an mbarrier's, are values (`Val`).
3. [Model.lean](Model.lean): the memory model. An execution (`Exec`) is one structure: its events, each thread's run, reads-from, coherence and the Fence-SC order. Memory is bytes, and reads-from is per byte with single-copy atomicity. Program order, synchronization (`Sync`), causality (`Cause`), proxy preservation (`ProxyPreserved`) and execution precedence (`Before`) are definitions over it, and so are the judgments `Admitted`, `Wrong`, `Faulty` and `HangAt`.
4. [Step.lean](Step.lean): the thread step. `step env s g i c` runs the line at the pc on a choice `c` (the values its reads return, the instance a meeting joins, an elected leader) and gives the record of events it emits and the next state; `Valid env s r s'` holds when some choice gives `r` and `s'`. Every warp-synchronous instruction, barriers included, has one rendezvous of its warp (`syncEvs`), first but in `tensormap.cp_fenceproxy`, whose copy and release come before it (D-CFP): the lanes arrive at a shared word, and the wait returns once it counts every lane the launch gives. A CTA barrier then counts its phase's arrivals (`barEvs`), and a cluster barrier its round's.
5. [Prog.lean](Prog.lean): programs and what is judged of them. A program (`Prog`) is the threads' code and launch, and `Prog.Runs`, `Prog.Executes`, `Prog.Undefined`, `Prog.Hangs` and `Prog.Safe` are stated over it. Only `Undefined` counts effects past a failure (`Prog.Past`, `Prog.Later`). Crossing a state with no valid step adds no event; a meeting recorded before its checks fail stays recorded, and so does another line of the same PTX instruction.
6. [Float.lean](Float.lean): floating-point arithmetic as one rule (S:11208). Each source element has an exact value (`Ex`), the operation is computed exactly (`Arith.eval`), and the result is rounded once into the destination format in the instruction's mode (`Fmt.round`), with `.ftz`, `.sat` and `.satfinite`. FloatLib supplies the formats' layouts.
7. [Numerics.lean](Numerics.lean): what `mma.sync` and `tcgen05.mma` compute, which PTX leaves open (S:34253–34277). The model takes the function of MMA-Sim (Xie et al., arXiv 2511.10909) with each architecture's parameters, which our hardware measurements match on the paths they cover (`dot`, D15).
8. [Approx.lean](Approx.lean): the approximate `.f32` instructions (`rcp`, `sqrt`, `rsqrt`, `ex2`, `lg2`, `tanh`, `div`). A result is admitted when it lies within PTX's stated error of the real function (`Err.Holds`, `Fn.bound`). Other approximate forms, such as `sin`, `cos` and `tanh`'s half-precision forms, give any value of their width.
9. [Alu.lean](Alu.lean): what each register computation gives on its sources' values (`AluOp`, `AluOp.gives`), with the bit arithmetic the other modules share.
10. [Tmap.lean](Tmap.lean): a tensor map (`Tmap`) and the bytes a copy through it moves.

## Effects past a failure (D-UB)

D-UB counts the effects a thread issues past a failed instruction (`Prog.Past`, `Prog.Later`, `Prog.Undefined`; [SURFACE.md](../SURFACE.md)).

### What the general rule changes for a proof

[FaultReach.lean](../Proofs/Kit/FaultReach.lean) proves

```lean
theorem undefined_iff [Finite Th] : P.Undefined ↔ P.OrdinaryFailure ∨ P.FaultCycle
```

Here `OrdinaryFailure` is the judgment before D-UB, over runs alone. Take a record as a unit, including its unit work. Keep the initial events. Close the records needed before a failure under earlier records of the same thread, sources of bytes and contributors to meetings. [Restrict.lean](../Proofs/Kit/Restrict.lean) and `Executes.cut` show that such a cut inherits admission, meetings and scheduling. An ordinary cut suffices unless the closure uses an effect past a failure. Follow the earlier failures required this way. With finite threads, either a first failure stands without them or a first failure is on a cycle. These edges express what a prefix must retain. An independent second store in a thread is after the load in this relation. Consequently a blanket ban on these cycles loses the B300 case.

[Feedback.lean](../Proofs/Kit/Feedback.lean) sharpens this to a meeting, or a read without execution precedence over a subsequent publication. These are properties around a crossed failure in **one issued execution**. [Guarded.lean](../Tests/Guarded.lean) proves ordinary safety for the guarded pair (`originally_safe`) and a cycle (`cycle`): an ordinary safety proof cannot discharge D-UB in general.

There are several ways to reuse the ordinary safety argument. A proof can establish local progress from a prefix invariant that allows arbitrary answers. Alternatively, use `Stuck.ordinary_or_supply` to exclude just a crossed byte or meeting contribution, or [FaultSharing.lean](../Proofs/Kit/FaultSharing.lean)'s `Stuck.ordinary_of_isolated` to show ownership on issued records. The latter excludes meetings, unit work and noncoherent reads of writable bytes. It allows sharing read-only data. Neither requires finite threads.

| Ordinary proof | Additional work for D-UB |
|---|---|
| AdamW, SealKV, `Sep.prog_safe` | Carry ownership through issued records or prove the next step locally using immutable parameters. Ownership on ordinary prefixes alone does not constrain addresses computed after failure. |
| FA4, `Kit/Safety.safe_of_waits` | Extend the `Cut.paths` argument to prefixes of issued histories including the units and meetings needed by the first failure. |
| FA4Clc, `Progress.advances` | In addition, keep the response, allocation and cancellation invariants under issued work. |
| Router, `Explore.explored` | Check the failing prefix with the offers available in the issued execution. |
| Small K1, K2, K4, KScale and LastArriver | Recover launch argument values, address bounds and definedness on each enabled path. A bound may suffice even where the answer selects a winner. |
| BarHandoff, MbHandoff, T04, CopyHandoff, MmaHandoff, RingKernel | Keep lane contributions, typed sources and relevant allocator or unit invariants when proving local progress. |

Each row's proof builds under D-UB. For the production kernels, D-UB's cost is under its entry in [SURFACE.md](../SURFACE.md).

### Other points where issue can matter

* A valid but globally wrong step already has a record. The memory judgments range over prefixes, with the lifetime and leftover-object exceptions in `Safe`. D-UB concerns a local step that does not exist. If a failure is recorded after a meeting, the meeting persists. A partial effect of an instruction that never returns is a separate risk. See [SURFACE.md](../SURFACE.md) on the paired allocator address publication and `Fit.polling`.
* A blocking wait has a local step even when no execution can supply the answer. `Enables` and `Dep` account for ordering, `HangAt` for permanent stops, at which a thread has done nothing past its wait. In the order, acquiring waits hold later actions, and relaxed waits can leave plain writes to other memory unheld (T1201). A reachable permanent stop already loses safety. An effect that would itself unblock a wait can change that conclusion. The wait's successful step can participate if the execution admits its answer. A one-shot test orders no successor under D-Q1. T438/T438b and T129 are reasons to include unit work and to avoid narrowing the rule to a pair of thread loads.
* Exit ends the thread. A false guard skips the instruction. A valid branch follows its actual target, including after a prior failure. A guard or control dependency can disappear under optimization. T578 and T879 show weak-load forwarding or loop deletion. Reaching a real infinite loop already violates the bound in `Safe`. Losing the loop or issuing the later store early can make a previously unreachable loop or trap reachable. D-UB covers neither transformation in general. See the weak poll, silent loop and redundant alignment guard in [SURFACE.md](../SURFACE.md), also the existing guarded `bra.uni` and unfused arithmetic qualifications there.
* A trap or a waiting CTA barrier the thread executes and that fails ends it (`Instr.holds`, `Prog.Past`). `Tests/ProductionCycles.lean` gives programs on which other readings of the trap clause differ, and `Tests/BarrierCycles.lean` of the barrier's.

The model uses D-UB: `Safe`, the proofs and the checker's certificates use it.
