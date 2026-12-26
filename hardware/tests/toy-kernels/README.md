# The proved toy kernels on the machine

Runs the PTX texts the model proves (`text` in `Lachesis/Proofs/Small/BarHandoff/Theorem.lean` of the first release and in the `Kernel.lean` of `Lachesis/Proofs/Small/MbHandoff/` of the first release, `RingKernel/`, `LastArriver/` and `CopyHandoff/`) at many launches, checking every output word against what the theorem says, and their broken copies (the Lean twins in `BarHandoff/Twins.lean` and `MbHandoff/Twin.lean`, and the `expect bad` litmus files of the ring, copy and counter kernels and `mbarrier/mb-handoff-2d-block-races-bad.litmus`). Records T1501–T1505.

## Files

- `extract.py REPO OUT`: the Lean texts, verbatim (Lean's string escapes undone, nothing else), and every litmus program of the toys as a PTX module (each `decl` a module-scope `.visible` global, each `local` a declaration in the entry, thread 0 0's code the body, every other listed thread checked to be a single `bra` into it, the registers it names declared). Also `mb-obs` and `mb-relaxed-obs`: `MbHandoff`'s text and its `.relaxed` twin with each reader's `%value` stored to `obs + 4 * %tid.x` (one parameter, two registers, five lines; the text itself stores nothing to global memory, so its output is otherwise unobservable).
- `twins.py OUT`: each ring and copy litmus twin's difference from its right litmus copy applied to the proved Lean text (so it takes the text's parameters and runs at any block and round count), the counter's six twins as the same one-line edits of `LastArriver.text`, and `delay` forms with a `%clock64` spin before one line.
- `toyrun.cu`: the host program (driver API for the cubin under test). Per launch, in one stream: the harness's `poison` kernel (one CTA per SM holding all its shared memory, filling it with `0xDEADBEEF`), then the kernel. Inputs vary per launch (the counter's random floats of mixed sign and exponent, the copy's random source words); outputs start as `0xDEADBEEF` words, the counter's partials as a NaN. Each launch's output words are checked against the theorem (the kinds are listed at the top of the file). `--traffic 1` runs a `flood` kernel (global loads and stores over 1 GiB from every SM) on another stream for the whole row. A batch not done within `--timeout` seconds prints `HANG` and exits the process (3); a fault prints `FAULT` (4).
- `runs.py SET VERSION BUILD OUT`: the rows (`right`, `soak`, `broken`, `delayed`, `traffic`; programs that might hang or fault run apart, each its own `toyrun` process under a 5 s watchdog and `timeout`, only on a GPU no one else uses, their commands heading their outputs); a row whose cubin's SASS equals the build of a version run before it (13.3, then 13.0, 13.1, 13.2) is skipped, saying so. `summarize.py DIR` totals them.

## Running

```sh
python3 extract.py <repo> $J/ptx && python3 twins.py $J/ptx
for v in 13.0 13.1 13.2 13.3; do for f in $J/ptx/*.ptx; do /usr/local/cuda-$v/bin/ptxas -arch=sm_103a -O3 $f -o $J/build/$v/$(basename $f .ptx).cubin; done; done
nvcc -O2 -std=c++17 -arch=sm_103a -o $J/toyrun toyrun.cu -lcuda
python3 runs.py right 13.3 $J/build/13.3 $J/runs/right $J/toyrun
```

ptxas 12.9 refuses every text (`Unsupported .version 9.0; current version is '8.8'`).

## Calibrations

`probe` rows (the harness's own kernel reading a fresh CTA's unwritten static shared words) check that `poison` reaches the words a stale load would read: without traffic 0xDEADBEEF in all but a few launches per 20,000 (those read 0); beside the flood in about 86% (the rest 0: the GPU is time-sliced with other users' contexts, which apparently clears free shared memory). No theorem predicts 0xDEADBEEF or 0 in any checked word, so a stale load shows either way. The broken copies that fail (`bar-nobar-delay*`, the ring's reader-arrives-before-load with `-warpdelay*`, the counter's last-test-minus-two beside the flood or with `-ctadelay2000`) are the harness's positive controls; the ring's reader-parity-flipped copy hangs, so it runs only where a hang disturbs no one (`runs.py`'s docstring).
