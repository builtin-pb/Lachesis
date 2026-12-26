# Litmus tests

A litmus test is a small PTX program: a few threads placed in warps, CTAs and clusters, an outcome over registers and memory, and the expectation that hardware records or PTX's text give that outcome. Where a GPU ran a test, the model decides the PTX it ran. The file format is documented in the module comment of [Lachesis/Tools/Runner.lean](../Lachesis/Tools/Runner.lean).

## Expectations

Each file's `expect` line gives one of four expectations.

- `allowed`: a GPU showed the outcome. The model must admit it (a run that also faults counts), judge that the program may hang, or refuse the program.
- `bad`: a GPU broke the program, or PTX clearly calls it racy, faulting or undefined. The model must judge it bad or refuse it.
- `forbidden`: PTX forbids the outcome, though other runs may still race. A model that admits it, or that faults or refuses a program PTX and the records call fine, is incomplete there but not unsound. These tests cover the orders real kernels commonly rely on. A test whose outcome only a compiler bug produced is `forbidden` and names the bug and its record.
- `unseen`: never observed, with PTX open either way or silent. The model may go either way.

`allowed` and `bad` check soundness; `forbidden` checks completeness. An optional `program clean` or `program bad` line gives the program's verdict over all its runs, where PTX's text decides it. An `expect` line may also name the departures from PTX that can cost it its expectation, as in `expect allowed departs D-UNF`; each must be listed in [SURFACE.md](../Lachesis/SURFACE.md), and naming one changes no mark.

A `bad` line names the faults PTX gives, in the words the verdict prints (`faultKinds` in [Runner.lean](../Lachesis/Tools/Runner.lean)): `expect bad [hang]` passes only on a verdict showing a hang, `program bad [race, hang]` only on one showing both, and the search goes on until it has found them. They come from the PTX text the file cites, never from a model's verdict, so a file that fails on a different fault is a finding ([standing.md](standing.md), which lists every file that the model contradicts). A plain `bad` passes on any fault; it stays where PTX names no fault, as where a machine broke the program.

## Hardware records

A test cites its evidence on two lines. `records` names the hardware records (`T<n>`) and the lines of the topic files in [hardware/index/](../hardware/index/) that summarize them. `status` gives what was seen and on which machines, in the marks [hardware/INDEX.md](../hardware/INDEX.md) defines: among them `HW+` (observed), `HW0` (not observed though the compiled code allowed it; `HW0 cal.` when a control that should fire did fire in the same run) and `CO` (the compiled code forbids it, saying nothing of the hardware). `status PTX` marks a test decided by PTX's text, cited by line. The index also names the machines and points to the records. A test keeps its record's instructions, qualifiers, scopes and placement, and states any simplification in a `note`.

## Folders

One topic per folder:

- [admission/](admission/): launches: CTA and cluster residency, cluster launch control (`try_cancel`) and how variables are laid out.
- [async/](async/): asynchronous copies (`cp.async`, bulk and tensor copies) and their completion through commit groups and mbarriers.
- [collectives/](collectives/): CTA and cluster barriers and warp collectives (`shfl`, `vote`, `bar.warp.sync`, `ldmatrix`, …).
- [fences/](fences/): fences and scopes on the classic shapes: message passing, store buffering, 2+2W.
- [inherent/](inherent/): pairs of tests that differ in one detail, for orders PTX's text gives and kernels rely on.
- [launches/](launches/): programs of several launches, on one device or more (`launch` lines): scopes across devices, `griddepcontrol.wait`, launches in a stream, launches that wait for each other, memory a host maps at several addresses (`alias` lines), and at one address over several memories, for `multimem` instructions (an `alias` line for each); `handoff-*`: what one launch hands the next, by the kind of order between them and the kind of memory operation.
- [mbarrier/](mbarrier/): mbarrier objects: initialization, arrivals, phases, transaction counts and waits.
- [memory/](memory/): plain and atomic accesses: races, coherence, load buffering, mixed sizes and uninitialized memory.
- [numerics/](numerics/): arithmetic results: rounding, NaNs, conversions, approximations and MMA results.
- [open-faults/](open-faults/): corner cases checked against the model, most beside a repaired twin.
- [operands/](operands/): operand forms: immediates wider than their type, register widths, ill-formed operands and runtime calls.
- [proxies/](proxies/): the generic and asynchronous proxies, and the proxy fences between them.
- [ptx-examples/](ptx-examples/): PTX's own worked examples (its litmus figures, its patterns' examples and the code it calls correct, racy or undefined), each expecting the verdict PTX states, `allowed` where its text says the outcome can happen.
- [queries/](queries/): mbarrier queries and polling loops, and what a query orders.
- [tcgen05/](tcgen05/): Tensor Memory: allocation, `tcgen05.ld`, `st`, `cp` and `mma`, commits and the thread-sync fences.

## Running

From `Lachesis/`, after `lake build`:

```
lake exe evtchk ../litmus/fences/*.litmus
```

`evtchk` prints one line per file: `PASS`, `MISS`, `FAIL`, `REFUSED`, `REFUSED-MISS` or `NOTCOV`, then the file, its expectation, the model's verdict and whether the run behind it was checked. [Lachesis/Tools/README.md](../Lachesis/Tools/README.md) explains each word.
