# The Lachesis package

This Lean package holds a formal model of PTX, a front end that reads PTX text into programs of the model, a checker that decides litmus tests against the model, and theorems about small programs and real kernels. Every claim is a statement about the model: what it admits, what it calls a fault or a hang, and which programs it judges safe.

## What the model judges

A program is a set of threads, each placed in a warp, a CTA and a cluster, with its code and the launch around it. Each thread runs by the thread step (`Valid`, [Model/Step.lean](Model/Step.lean)). The memory model ([Model/Model.lean](Model/Model.lean)) judges the executions of the threads' runs: their events, with reads-from and coherence over them. The judgments:

- **Admitted** (`Exec.Admitted`): the execution is well formed, every blocking access is answered, and it satisfies PTX's memory-model axioms (S:7401–7662) as the model states them. No value justifies itself through dependencies or what waits hold (`NoThinAir`, D-NTA), so nothing waits for itself in execution precedence, the order in which events wait for one another (D-TIME).
- **Faulty** (`Exec.Faulty`): something went wrong (`Exec.Wrong`: a data race, a read of uninitialized contents, an access PTX leaves undefined such as a plain store over an `mbarrier` object, an `mbarrier` update in a phase whose predecessor no query has seen complete, an `ld.global.nc` of data the program writes, or a `try_cancel` not ordered before its CTA's observation of a failed response), a remote access falls outside the lifetime of the CTA it reaches, or an object is still held at the end, such as unfreed Tensor Memory.
- **Hang** (`Exec.HangAt`, `Prog.Hangs`): the runs reach a state where they can stop for good while some thread waits forever. A barrier or warp collective waiting for an exited thread hangs, where PTX releases a barrier that waits only on exited threads (S:26588; D-EX, stricter). The judgment assumes fairness: the launch fits the GPU, so every CTA is resident at once, and a waiting read eventually sees the last write to its location (D-FAIR). A thread that waits has done nothing past its wait; where compiled code issues a plain store before the wait and that store keeps another thread from coming, the program is judged by its race.
- **Undefined** (`Prog.Undefined`): an admitted execution reaches a non-exited thread where no step is valid, for example at a `trap`, after reading a register never written, or at a warp collective its lanes reach on different lines. For this judgment alone, later instructions can still supply effects such as a store issued before an earlier load returns, though none past a `trap` or a waiting CTA barrier (D-UB).
- **Safe** (`Prog.Safe`): the program is not undefined and does not hang; in every admitted execution, even of runs stopped part-way, nothing goes wrong and one bound limits every thread's steps; and no admitted execution of complete runs is faulty. The bound rules out livelock: a loop that never waits and never ends is never safe.

For a kernel, the front end decodes the text once (`decodeKernelText`) and `KLaunch.prog` gives the program of any launch. A kernel's claim takes one form, `KernelClaim text Contract` (`Front/Prog.lean`): the text marks every floating-point `add`, `sub` and `mul` with its rounding, so that the compiler may not fuse them (D-UNF), the contract admits a launch, and the program of every launch it admits is `Prog.Safe` and `Realizable` (`Model/Prog.lean`): some complete run has an admitted execution, so safety does not hold vacuously. A contract states only what the host establishes about the launch, never a property of the program's runs or code (`Tests/ContractLint.lean` checks it). Each kernel's claim is a theorem of that form: `FA4.claim`, `FA4Clc.causal`, `Adam.claim`, `Router.claim` and `SealKV.claim`, the snapshot's `Gemm.claimed`, `Fp4.claimed`, `Samp.kernel` and `Cast.kernel_claim`, and each toy kernel's `claim` in `Proofs/Small/` but K1's, K2's, K4's and KScale's, which prove parts of safety. Beside it, FlashAttention-4's non-causal kernel (`fa4-1cta`) proves, for inputs meeting its stated premises, a bound on the error of every output element (`host_attention`, [Proofs/FA4/Theorem.lean](Proofs/FA4/Theorem.lean)). TransformerEngine's FusedAdam, SealKV's merge and FlashInfer's DeepSeek-V3 router add what they compute ([Proofs/AdamW/Output.lean](Proofs/AdamW/Output.lean), [Proofs/SealKV/Theorem.lean](Proofs/SealKV/Theorem.lean), [Proofs/Router/Theorem.lean](Proofs/Router/Theorem.lean)), and so do the snapshot's four, each with an error bound ([Proofs/Snapshot/](Proofs/Snapshot/README.md)).

## Folders

- [Model/](Model/README.md): the model: floating-point values, instructions, events, the memory model and the thread step.
- [Front/](Front/README.md): the front end, from PTX text to a program.
- [Tools/](Tools/README.md): the checker `evtchk` and the proved check of the runs it finds.
- `Proofs/` holds the kernel theorems, one folder per kernel with its headline in `Theorem.lean`. The large kernels are in `FA4/`, `FA4Clc/`, `AdamW/`, `SealKV/` and `Router/`, with four more in [Snapshot/](Proofs/Snapshot/README.md), tied to this release's model. The small kernels and their broken copies are in `Small/`. The proofs share lemmas in `Kit/`. In [Proofs/Exist/](Proofs/Exist/), [`realizable_of_safe`](Proofs/Exist/Theorem.lean) proves that every safe program satisfying [`Fit`](Proofs/Exist/Fit.lean) has complete thread runs with an admitted execution. Its serial form, `serial_of_safe`, orders the events so each read takes the last write to each of its locations.
- `Tests/`: programs decided in Lean (small programs, and the toy kernels' broken copies as litmus files).
- [SURFACE.md](SURFACE.md): every departure from PTX, premise and refusal by name in the trusted modules.
- [trusted.txt](trusted.txt): the trusted modules.

## What is trusted

The modules [trusted.txt](trusted.txt) lists, the model and the front end, are the only modules of this package a reader must trust, beside the statement of any theorem they rely on: every theorem and every checked verdict is a statement about the relations the model defines, over the program the front end reads or one built in Lean. A theorem's proof and the other modules need not be trusted. Proofs are checked by Lean's kernel, except steps decided by `native_decide` (running the decoder or the check), which also trust Lean's compiler. The checker's search is unproved, but each run it reports is re-run through the model's own definitions by a check proved sound ([Tools/Cert.lean](Tools/Cert.lean)); a verdict printed `checked` rests on that check, run compiled. A trusted module imports only trusted modules and outside packages (Lean, Mathlib, Batteries, FloatLib).

## Building and running

With [elan](https://github.com/leanprover/elan) installed, from this folder:

```
lake exe cache get         # Mathlib's prebuilt files
lake build Lachesis evtchk # the model, the front end and the checker
lake exe evtchk ../litmus/fences/2plus2w-first-store-release-gpu.litmus
lake build Sources         # the decided programs and kernel theorems (long)
```

elan installs the Lean version `lean-toolchain` names, and Lake fetches Mathlib and FloatLib. `evtchk` prints one line per file: its mark against the file's expectation, the model's verdict, and whether the run behind the verdict was checked ([Tools/README.md](Tools/README.md)).

## Reading path for an auditor

1. [Model/Model.lean](Model/Model.lean)'s `Exec.Admitted`, `Exec.Faulty` and `Exec.HangAt`, and [Model/Prog.lean](Model/Prog.lean)'s `Prog.Undefined`, `Prog.Hangs` and `Prog.Safe`: what is judged.
2. [SURFACE.md](SURFACE.md): each departure and refusal, with the PTX lines it reads.
3. [Front/Prog.lean](Front/Prog.lean): how a file's text becomes a program.
4. A kernel's theorem, such as [Proofs/FA4/Theorem.lean](Proofs/FA4/Theorem.lean) or [Proofs/AdamW/Theorem.lean](Proofs/AdamW/Theorem.lean), and its `#print axioms`.
5. The [litmus tests](../litmus/README.md): what the model admits and forbids on small programs, most of them run on our GPUs.

## Reading SURFACE.md

Each departure is marked in the Lean where it applies (`Departure from PTX (premise, looser): D-LE.`, then the rule, the PTX lines and the evidence), and [SURFACE.md](SURFACE.md) lists every marker with its direction, its place and its status, along with every premise, refusal by name and open corner. A direction is relative to PTX's text: **stricter** means the model certifies less (it admits more executions, or refuses or faults more), **looser** that it certifies more (it admits fewer executions, or grants an order PTX does not), and **both** that parts go each way; a premise (a fact about the machine or compiler that PTX does not state) or a choice (one reading where PTX is open) names its kind first, as in the marker above. Its section on PTX's rules maps each rule of PTX's memory model to the definition that states it or the departure that replaces it.
