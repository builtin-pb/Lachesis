# The Lachesis package

This Lean package holds a formal model of PTX, a front end that reads PTX text into programs of the model, a checker that decides litmus tests against the model, and theorems about small programs and real kernels. Every claim is a statement about the model: what it admits, what it calls a fault or a hang, and which programs it judges safe.

## What the model judges

A program is a set of threads, each placed in a warp, a CTA and a cluster, with its code and the launch around it. Each thread runs by the thread step (`Valid`, [Model/Step.lean](Model/Step.lean)). The memory model ([Model/Model.lean](Model/Model.lean)) judges the executions of the threads' runs: their events, with reads-from and coherence over them. The judgments:

- **Admitted** (`Exec.Admitted`): the execution is well formed, every blocking access is answered, and it satisfies PTX's memory-model axioms (S:7401–7662) as the model states them. No value justifies itself through dependencies or what waits hold (`NoThinAir`, D-NTA), so nothing waits for itself in execution precedence, the order in which events wait for one another (D-TIME).
- **Faulty** (`Exec.Faulty`): something went wrong (`Exec.Wrong`: a data race, a read of uninitialized local or Tensor Memory (of unwritten global memory a read may find anything, D-LO), an access PTX leaves undefined such as a plain store over an `mbarrier` object, an `mbarrier` update in a phase whose predecessor no query has seen complete, or a `try_cancel` not ordered before its CTA's observation of a failed response), a remote access or a `try_cancel`'s response falls outside the lifetime of the CTA it reaches, or an object is still held at the end, such as unfreed Tensor Memory.
- **Hang** (`Exec.HangAt`, `Prog.Hangs`): the runs reach a state where they can stop for good while some thread waits forever. A barrier or warp collective waiting for an exited thread hangs, where PTX releases a barrier that waits only on exited threads (S:26588; D-EX, stricter). The judgment assumes fairness: the launch fits the GPU, so every CTA is resident at once, and a waiting read eventually sees the last write to its location (D-FAIR). A thread that waits has done nothing past its wait; where compiled code issues a plain store before the wait and that store keeps another thread from coming, the program is judged by its race.
- **Undefined** (`Fails`, `Exec.Failed`): a line fails in an admitted execution, for example a `trap`, a read of a register never written, or a warp collective its lanes reach on different lines. The failure is an event of its thread, one of the ways an execution is wrong, and the thread goes on past it, as a machine may issue a later store before an earlier load returns, though not past a `trap` or a waiting CTA barrier that fails on numbers (D-UB).
- **Safe** (`Prog.Safe`): the program is not undefined and does not hang; in every admitted execution, even of runs stopped part-way, nothing goes wrong and one bound limits every thread's steps; and no admitted execution of complete runs is faulty. The bound rules out livelock: a loop that never waits and never ends is never safe.

For a kernel, the front end decodes the text once (`decodeKernelText`) and `KLaunch.prog` gives the program of any launch. A kernel's claim takes one form, `KernelClaim text Contract` (`Front/Prog.lean`): the text marks every floating-point `add`, `sub` and `mul` with its rounding, so that the compiler may not fuse them (D-UNF), and guards no `bra.uni` (D-UNI), the contract holds of a launch a host can make, on a device that runs the text (`KLaunch.Admits`), and the program of every such launch it holds of is `Prog.Safe` and `Realizable` (`Model/Prog.lean`): some complete run has an admitted execution, so safety does not hold vacuously. A contract states only what else the host establishes about the launch, never a property of the program's runs or code. The claims of twenty-six real kernels are theorems of that form, under `Kernels/`; beside each stands what the kernel computes.

## Folders

- [Model/](Model/README.md): the model: floating-point values, instructions, events, the memory model and the thread step.
- [Front/](Front/README.md): the front end, from PTX text to a program.
- [Tools/](Tools/README.md): the checker `evtchk`, the proved check of the runs it finds, and `evtrun`, which walks one cluster of a kernel's launch.
- `Proofs/`: the library kernel proofs stand on, `Kit/`, and when a safe program has an execution at all, `Exist/`. In [Proofs/Exist/](Proofs/Exist/), [`realizable_of_safe`](Proofs/Exist/Theorem.lean) proves that every safe program satisfying [`Fit`](Proofs/Exist/Fit.lean) has complete thread runs with an admitted execution. [`Launches.realizable`](Proofs/Exist/Ended.lean) gives as much of several launches of decoded kernels, under conditions of its own. The serial form for one launch, `serial_of_safe`, orders the events so each read takes the last write to each of its locations.
- `Kernels/`: twenty-seven proofs about kernels of FlashInfer, SGLang, vLLM, DeepGEMM, CUTLASS, FlashAttention, FlashMLA and TransformerEngine, each covering its folder’s `kernel.ptx` and any accompanying texts. `Kernels/FA4SplitContext/` covers three texts. `Kernels/FA4Backward/` covers four in five launches. `Kernels/SpeculativeTree/` covers three, one a launch. Each uses the library's source compiled with the edits its `host.md` names. [DETAILS.md](../DETAILS.md) says of each what is proved and under which conditions. Each `claim` is a `KernelClaim`: safe, with a complete run for every launch that `Contract` admits; `Kernels/MegaMoeEightGpus/`'s, `Kernels/MegaMhc/`'s, `Kernels/TopkMask/`'s, `Kernels/AllReduce/`'s, `Kernels/AllReduceSgl/`'s, `Kernels/AllReduceSglOneFence/`'s, `Kernels/MoeDispatch/`'s, `Kernels/DeepSeekRouter/`'s, `Kernels/FA4Backward/`'s, `Kernels/SpeculativeTree/`'s and `Kernels/FA4SplitContext/`'s are each a `LaunchesClaim`, the same of several launches. All rest on Lean's three standard axioms alone. Of FlashInfer's nine texts CuTe DSL compiles the 4-bit product and `Kernels/GatedDelta/`'s where they run; who installs FlashInfer's prebuilt wheel runs its text of the shipped source, not ours: `Kernels/Llama4Routing/`'s, `Kernels/TopkMask/`'s, `Kernels/MoeDispatch/`'s and `Kernels/DeepSeekRouter/`'s are by the compiler of the wheel in vLLM's image, nvcc 13.0, the other three are nvcc 13.3's (each `host.md`, Whose build). `host.md` holds each contract against the host's code and says why each edit is there; the departures it rests on are in DETAILS.md, such as D-SAME: lanes may store one number to one place at once, by PTX's letter a race. Safe is as above, in the model: no race, no failed step, no Tensor Memory left unfreed, no endless loop and no hang; that waits end rests on D-FAIR, all of a launch's blocks running at once. What is said of writes is of global memory. The head of [Proofs/Kit/Kit.lean](Proofs/Kit/Kit.lean) says how such a proof is made.
  - `Kernels/Example/`, the smallest, written for this library and no library's: each thread adds one to its own element of an array. [Claim.lean](Kernels/Example/Claim.lean) has the whole proof.
  - `Proofs/FourBitCache/`: no kernel, a theorem about numbers: the error that rounding the keys and values of a cache to four bits adds to attention, where the rounding is random (dithered), for every cache and every query fixed before the draw ([claim.md](Proofs/FourBitCache/claim.md), [Claim.lean](Proofs/FourBitCache/Claim.lean)).
- `Tests/`: programs decided in Lean (small programs, and the toy kernels' broken copies as litmus files).
- [SURFACE.md](SURFACE.md): every departure from PTX, premise and refusal by name in the trusted modules.
- [trusted.txt](trusted.txt): the trusted modules.

## What is trusted

The modules [trusted.txt](trusted.txt) lists, the model and the front end, are the only modules of this package a reader must trust, beside the statement of any theorem they rely on: every theorem and every checked verdict is a statement about the relations the model defines, over the program the front end reads or one built in Lean. A theorem's proof and the other modules need not be trusted. Proofs are checked by Lean's kernel, except steps decided by `native_decide` (running the check, or in older proofs the decoder), which also trust Lean's compiler; `decode_kernel` ([Tools/README.md](Tools/README.md)) decodes a kernel's text by Lean's kernel alone. The checker's search is unproved, but each run it reports is re-run through the model's own definitions by a check proved sound ([Tools/Cert.lean](Tools/Cert.lean)); a verdict printed `checked` rests on that check, run compiled. A trusted module imports only trusted modules and outside packages (Lean, Mathlib, Batteries, FloatLib).

## Building and running

With [elan](https://github.com/leanprover/elan) installed, from this folder:

```
lake exe cache get         # Mathlib's prebuilt files
lake build Lachesis evtchk # the model, the front end and the checker
lake exe evtchk ../litmus/fences/2plus2w-first-store-release-gpu.litmus
lake build Sources         # the decided programs and the proof library (long)
```

elan installs the Lean version `lean-toolchain` names, and Lake fetches Mathlib and FloatLib. `evtchk` prints one line per file: its mark against the file's expectation, the model's verdict, and whether the run behind the verdict was checked ([Tools/README.md](Tools/README.md)).

## Reading path for an auditor

1. [Model/Model.lean](Model/Model.lean)'s `Exec.Admitted`, `Exec.Faulty` and `Exec.HangAt`, and [Model/Step.lean](Model/Step.lean)'s `Fails`, and [Model/Prog.lean](Model/Prog.lean)'s `Prog.Hangs` and `Prog.Safe`: what is judged.
2. [SURFACE.md](SURFACE.md): each departure and refusal, with the PTX lines it reads.
3. [Front/Prog.lean](Front/Prog.lean): how a file's text becomes a program.
4. A kernel's claim, such as [Kernels/Llama4Routing/Claim.lean](Kernels/Llama4Routing/Claim.lean), and its `#print axioms`.
5. The [litmus tests](../litmus/README.md): what the model admits and forbids on small programs, most of them run on our GPUs.

## Reading SURFACE.md

Each departure is marked in the Lean where it applies (`Departure from PTX (premise, looser): D-LE.`, then the rule, the PTX lines and the evidence), and [SURFACE.md](SURFACE.md) lists every marker with its direction, its place and its status, along with every premise, refusal by name and open corner. A direction is relative to PTX's text: **stricter** means the model certifies less (it admits more executions, or refuses or faults more), **looser** that it certifies more (it admits fewer executions, or grants an order PTX does not), and **both** that parts go each way; a premise (a fact about the machine or compiler that PTX does not state) or a choice (one reading where PTX is open) names its kind first, as in the marker above. Its section on PTX's rules maps each rule of PTX's memory model to the definition that states it or the departure that replaces it.
