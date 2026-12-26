# Prove your own kernel

For people and their agents. This page says what a finished proof consists of, and then what in this repository can help you write one. Only the first two sections are required. Everything after them is optional: take what helps, in any order.

The smallest example is [`Lachesis/Kernels/Example/`](Lachesis/Kernels/Example/): 15 lines of PTX in which each thread adds one to its own element of an array, and its whole proof.

## Required: set up

With [elan](https://github.com/leanprover/elan) installed, on Linux with 16 GB of memory or more:

```
cd Lachesis
lake exe cache get      # Mathlib's prebuilt files
```

If this says "error adding trust anchors", as on Red Hat's systems, first run `export CURL_CA_BUNDLE=/etc/pki/tls/certs/ca-bundle.crt`. Everything below runs from `Lachesis/`. `lake build` builds whatever a file needs; the first time, the model and the proof library took about 25 minutes on 16 cores.

## Required: what a finished proof consists of

A folder, say `Kernels/Mine/`, with your kernel and three Lean files. The easiest start is a copy of `Kernels/Example/` with the namespace and the imports changed.

- **`kernel.ptx`**: one kernel, as `nvcc -ptx -arch=sm_90 -fmad=false` or your compiler writes it. The flag matters: a claim needs the rounding of every float operation in writing.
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

## Finished proofs to start from

Copy from the kernel nearest to yours:

- **No thread waits for another, and each touches only its own global memory:** the example. Say what each thread owns, that no two own one byte, and walk the text once. Its theorem, `private_safe`, asks that the host has written every byte a thread owns, those it only stores to as well. Its rules are in [`Kernels/Adam/Flow/`](Lachesis/Kernels/Adam/Flow/).
- **A loop:** `Kernels/Adam/`. `Segment.check` checks each piece of text between loop heads; `live` and `header` in `Code.lean` list the registers that matter at the head; `loop` in `Thread.lean` joins the iterations by induction.
- **Atomics and `bar.sync`:** `Kernels/Llama4Routing/`.
- **TMA copies, mbarriers and tensor cores:** `Kernels/MoeGemm/`.
- **Cluster launch control:** `Kernels/FA4Causal/`.

For any kernel whose threads wait or share, even an array that they all only read, the head of [`Proofs/Kit/Kit.lean`](Lachesis/Proofs/Kit/Kit.lean) describes one way through such a proof, drawn from two finished ones, and which files of the library serve each part.

## Habits that saved us the most work

- **Prove against a tree of what the kernel does.** Write down each thread's loads, stores, arrivals and waits, in order, branching where the next one depends on a value read. Show once that the text follows the tree; prove safety and results of the tree alone. A recompiled kernel then changes only the first part.
- **Name each barrier's line once.** Give every barrier's line number and the text's length one definition each, and let Lean infer where branches go.
- **Prove one body for an unrolled loop.** Make its registers parameters. In a proof of the Llama 4 router this took 3,396 lines to 356.

## A faster check while you write

`python3 ../tools/leanloop.py Kernels/Mine/Claim.lean` checks a file again and again, from the first line you changed. Its last line is `no errors`, `SORRY`, `errors` or `NOT JUDGED`. End it with `python3 ../tools/leanloop.py --stop`. Only `lake build` counts in the end.

## Trying an idea on a small program

If you doubt a flag, a fence or a barrier, you can write it as a litmus test, a few threads and an expectation, and let the checker search the model for a run that breaks it. This is also a way to find out whether a proof fails because the kernel is wrong: several of our edits to the kernels here were found so.

```
lake build evtchk
.lake/build/bin/evtchk ../litmus/fences/2plus2w-first-store-release-gpu.litmus
```

`bad [race]` or `outcome admitted` with `checked` is certain: Lean has checked that run against the model. `clean` and `forbidden` mean only that the search found none, for the sizes you wrote. The head of [`Tools/Runner.lean`](Lachesis/Tools/Runner.lean) gives the format, and some 2,500 examples stand in `litmus/`. If you write one:

- Shrink the counters, and test where they wrap: many races need a slot, a stage or a phase used a second time.
- Keep the kernel's kinds of instruction. A bulk copy, a TMA load and a plain store are ordered by different rules.
- A relaxed poll orders nothing, even for the next kernel: where a kernel polls a flag relaxed and ends, a kernel launched after it races when it reads the data behind the flag.

## Walking a whole kernel

`evtrun` runs one launch through the model and names the first line that goes wrong. The head of [`Tools/Run.lean`](Lachesis/Tools/Run.lean) says what a launch file may hold.

```
lake build evtrun
.lake/build/bin/evtrun Kernels/Example/kernel.ptx Kernels/Example/launch.json
```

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
