# Prove your own kernel

For people and their agents. This page says what a finished proof consists of, and then what in this repository can help you write one. Only the first two sections are required. Everything after them is optional: take what helps, in any order.

The smallest example is [`Lachesis/Kernels/Example/`](Lachesis/Kernels/Example/): 15 instructions in which each thread adds one to its own element of an array, and its whole proof.

## Required: set up

With [elan](https://github.com/leanprover/elan) installed, on Linux with 16 GB of memory or more:

```
cd Lachesis
lake exe cache get      # Mathlib's prebuilt files
```

If this says "error adding trust anchors", as on Red Hat's systems, first run `export CURL_CA_BUNDLE=/etc/pki/tls/certs/ca-bundle.crt`. Everything below runs from `Lachesis/`. `lake build` builds whatever a file needs; the first time, the model and the proof library took about 25 minutes on 16 cores. Lean builds as many modules at once as the machine has cores: with many more than 16, run `export LEAN_NUM_THREADS=16` first: the whole build, sixteen at once, used up to 80 GB of memory. With less memory, choose a smaller number.

## Required: what a finished proof consists of

A theorem `KernelClaim` or `LaunchesClaim` about your kernel, proved. We usually lay it out as a folder, say `Kernels/Mine/`, with the kernel and three Lean files. The easiest start is a copy of `Kernels/Example/` with the namespace and the imports changed.

- **`kernel.ptx`**: one kernel, as `nvcc -ptx -arch=sm_90 -fmad=false` or your compiler writes it. With this flag the text spells the rounding of every float operation, which a claim needs.
- **`Text.lean`** decodes the PTX. If the parser refuses a line, it names it. Add `"Kernels.Mine.Text"` to the library `Texts` in `lakefile.toml`, so that Lake sees when the PTX changes.
- **`Contract.lean`** says what the host must do: the sizes, which buffers it has written, that they do not overlap. `ℓ.arg i` is the launch's argument `i`, counted from 0, and `ℓ.Written p n` says that the host has written the `n` bytes at `p`. State nothing about what the kernel does. `sample` is one launch that meets the contract, so that the claim is not empty.
- **`Claim.lean`** ends with `theorem claim : KernelClaim text fun ℓ _ => Contract ℓ`: every launch that meets the contract has no race, fault or hang, and has a complete run.

It is finished when this builds, and `#print axioms claim` at the end of the file lists only `propext`, `Classical.choice` and `Quot.sound`:

```
lake build Kernels.Mine.Claim
```

The build repeats the library's old warnings: look for the lines that name your files. How you get to `claim` is up to you.

---

# Optional: what can help

## Checking a kernel before you prove it

You can learn a good deal about a kernel without a proof, and stop there if that is all you need. Each of these stands alone:

- **Does the model read it?** `evtchk` on a `.ptx` file prints `DECODED`, or names the construct that it does not read.
- **Does one launch go through?** `evtrun` walks a launch that you describe, by one schedule, and names the first line that goes wrong. It does not look for races, and it says nothing of other schedules.
- **Is the order right?** Cut the doubtful part, such as a flag and the data behind it, down to a few threads, and `evtchk` searches for a run that breaks it. A fault marked `checked` is certain; `clean` means only that the search found none.

Only a proof speaks of every run and every size.

### Trying an idea on a small program

If you doubt a flag, a fence or a barrier, you can write it as a litmus test, a few threads and an expectation, and let the checker search the model for a run that breaks it. This is also a way to find out whether a proof fails because the kernel relies on an order that the model does not give: several of our edits to the kernels here were found so.

```
lake build evtchk
.lake/build/bin/evtchk ../litmus/fences/2plus2w-first-store-release-gpu.litmus
```

`bad [race]` or `outcome admitted` with `checked` is certain: Lean has checked that run against the model. `clean` and `forbidden` mean only that the search found none, for the sizes you wrote. The head of [`Tools/Runner.lean`](Lachesis/Tools/Runner.lean) gives the format, and more than 2,000 examples stand in `litmus/`. If you write one:

- It helps to shrink the counters, and to test where they wrap: many races need a slot, a stage or a phase used a second time.
- Keep the kernel's kinds of instruction. A bulk copy, a TMA load and a plain store are ordered by different rules.
- A relaxed poll orders nothing, even for the next kernel: where a kernel polls a flag relaxed and ends, a kernel launched after it races when it reads the data behind the flag.

### Walking a whole kernel

`evtrun` runs one launch through the model and names the first line that goes wrong. The head of [`Tools/Run.lean`](Lachesis/Tools/Run.lean) says what a launch file may hold.

```
lake build evtrun
.lake/build/bin/evtrun Kernels/Example/kernel.ptx Kernels/Example/launch.json
```

## Finished proofs to start from

You can copy from the kernel nearest to yours:

- **No thread waits for another, and each touches only its own global memory:** the example. Say what each thread owns, that no two own one byte, and walk the text once. Its theorem, `private_safe`, asks that the host has written every byte a thread owns, those it only stores to as well. Its rules are in [`Kernels/Adam/Flow/`](Lachesis/Kernels/Adam/Flow/).
- **A loop:** `Kernels/Adam/`. `Segment.check` checks each piece of text between loop heads; `live` and `header` in `Code.lean` list the registers that matter at the head; `loop` in `Thread.lean` joins the iterations by induction.
- **Atomics and `bar.sync`:** `Kernels/Llama4Routing/`.
- **TMA copies, mbarriers and tensor cores:** `Kernels/MoeGemm/`.
- **Cluster launch control:** `Kernels/FA4Causal/`.
- **Launches of one kernel after another, where the next may start before the last has ended:** `Kernels/MegaMhc/`.

For any kernel whose threads wait or share, even an array that they all only read, the head of [`Proofs/Kit/Kit.lean`](Lachesis/Proofs/Kit/Kit.lean) describes one way through such a proof, drawn from two finished ones, and which files of the library serve each part.

## Choosing an edit before you prove it

If your kernel needs an edit to be safe, there are often several that would do, and their costs can differ widely. A proof is long work, so it can pay to time a few of them first. We did it the other way round for eleven of the kernels here, and later moved their proofs to cheaper edits.

These were cheap for us. Each figure is one kernel's time against the shipped one's, on B300s:

- **One meeting for the whole grid** in place of messages from every block to every other GPU: SGLang's all-reduce, timed on two GPUs, took 10 to 37% longer with our first edits, and with one meeting 2.4 to 10.5% longer than a shipped kernel that is given the same speed-up, a wider addition.
- **An idle thread that waits for each copy to arrive and then tells the threads that need it**, in place of a second copy or a fence over all memory: DeepGEMM's grouped multiplication went from twice the time to about 1%, FlashInfer's 4-bit one, in the form we had then, from 4.6% to at most 1.4% on calls of 36 µs and more.
- **A fence over all memory moved to an idle thread**, away from the one that the others wait for: FlashInfer's 4-bit multiplication on calls of 6 µs, from about 11% to about 1.5%.
- **A wait that takes in no more than it needs:** a full acquire empties a cache, one for the block's own scope or for shared memory alone does not. With this, and with NVIDIA's early queries of the barriers back in place, their answers unused, CUTLASS's FP8 multiplication went from 11.3 to 2.3% on a call of 8 µs.
- **What a thread reads again after a fence, kept in registers or shared memory:** a full acquire empties the cache of what was read from global memory. With the grouped multiplication's row counts in registers, its eight such fences cost about 1%, and 1.4 to 3.7% with the counts read again each time.
- **A signal that is sent anyway made to carry the news**, by one fence before it, in place of another waiting thread: CUTLASS's FP8 multiplication at 512 rows, from 3.6 to 3.2%.
- **A wait moved behind the work that need not wait:** FlashAttention's backward pass, from 6.8% to about 3%.
- **A minimum in place of a guarded branch**, to keep an index within its array: the Llama 4 router, from 3.4 to about 1% at 8,192 tokens.
- **A pointer said to be global where it is used:** the DeepSeek-V3 router, from between 2 and 4% to at most 0.7%.

And these were expensive:

- **A fence over the whole GPU's memory at every stage of a loop:** twice the time in the grouped multiplication, and 1.7 to 4.3 times in one form of the FP8 multiplication.
- **Sending data to the other block through registers**, not by a copy: 13 to 17% in the backward pass.
- **One more buffer, used in rotation:** 8% in the backward pass.
- **An atomic in global memory for every token**, in place of one in shared memory: about twenty times as slow in the Llama 4 router at full load.

A timing is easier to trust if the shipped kernel, the edited one and any other candidate take turns in one process, and if the shipped kernel is also timed against itself, which shows the noise. If your edit also makes the kernel faster in some other way, the comparison is fairer when the shipped one gets the same change.

## Habits that saved us the most work

No proof needs these; they are what we would do again.

- **Prove against a tree of what the kernel does.** Write down each thread's loads, stores, arrivals and waits, in order, branching where the next one depends on a value read. Show once that the text follows the tree; prove safety and results of the tree alone. A recompiled kernel then changes only the first part.
- **Name each barrier's line once.** Give every barrier's line number and the text's length one definition each, and let Lean infer where branches go.
- **Prove one body for an unrolled loop.** Make its registers parameters. In a proof of the Llama 4 router this took 3,396 lines to 356.

## A faster check while you write

`python3 ../tools/leanloop.py Kernels/Mine/Claim.lean` checks a file again and again, from the first line you changed. Its last line is `no errors`, `SORRY`, `errors` or `NOT JUDGED`. End it with `python3 ../tools/leanloop.py --stop`. Only `lake build` counts in the end.

## Seeing the numbers a proof speaks of

To list the lines, register numbers and parameter addresses, put this in a scratch file, and run `lake build Kernels.Mine.Text`, then `lake env lean FILE`:

```
import Kernels.Mine.Text
open Lachesis Lachesis.Front
#eval show IO Unit from do
  match decodeKernelText Lachesis.Mine.text with
  | .ok d =>
    for (line, n) in d.body.zipIdx do IO.println s!"{n}  {repr line}"
    IO.println s!"parameters (address, size, alignment): {repr (d.params.map fun p => (p.base, p.size, p.align))}"
    IO.println s!"special registers: {repr d.sregs}"
  | .error e => IO.println (repr e)
```

## Where the model is stricter than PTX

[`SURFACE.md`](Lachesis/SURFACE.md) lists each such place by name.
