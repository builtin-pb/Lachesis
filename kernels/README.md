# Kernels

This folder holds the PTX kernels the proofs and the decided programs read. There are three kinds: production kernels, compiled from open-source GPU libraries; small toy kernels, each built around one pattern; and broken copies, each carrying one defect. Each `.ptx` file is the exact text the front end reads, with any edits applied. The production set the model and front end are measured against is 55 Blackwell kernels that a framework calls by default for a named model shape, each compiled from its source, fifteen with a patch applied (E-bound-store: a store at an index loaded from memory is bounded by a launch parameter, or a pointer table is passed by value; E-one-writer: one lane stores a value several lanes stored). These are other projects' kernels, of which the release ships the four it proves: a count over the set, or a file and line of one of its kernels (`name.ptx:line`), is from the files studied.

The theorems about a kernel concern its file here, edits included, not the upstream kernel. Comments elsewhere cite a kernel's line as `K:name:line`, line `line` of `name.ptx` here. The edits are small and each has its reason in the index. Some add fences or waits where PTX, or the model's stricter reading of it, needs an order the code does not state. Others change nothing the claims speak of or spell out a reading, for example by dropping `.uni` from branches, cache hints, sleeps, prefetches and `printf` calls, writing `.rn` on unmarked floating-point operations, raising a shared variable's alignment, or moving the target from `sm_100a` to `sm_103a` (the B300).

## The index

[index.json](index.json) has one entry for each file. Its main fields:

- `id`, `file`, and `entry`, the kernel's entry name in the module.
- `sha256`, the SHA-256 of the file as it stands here, edits applied.
- for a production kernel, `source` or `note`, or both: where the PTX came from, as recorded: the upstream repository, commit, license, kernel and compiler.
- `dispatch`, for the kernels of `Lachesis/Proofs/Snapshot/`: which framework calls the kernel, where in its source, and for what.
- `compile`, for the same four: the command that gives the file from its source, run in this folder, with each `$NAME` a source tree the `note` names, and the compiler it ran on. The commands compile the files in [recipes/](recipes/) (the cast compiles TransformerEngine's own); recompiled so, each kernel came out byte for byte as it is here.
- `kind`: `production`, `toy` or `negative` (a broken copy).
- `mechanisms`: the PTX features and patterns the kernel uses.
- `edits`: each change to the captured text, with its name, its `reason` (with PTX citations and, where measured, its cost), the number of `sites` and, for most, the `patches` as old and new text; an edit of the source names its `patch` in [edits/](edits/) instead, and the file is the recipe's output on the patched source.
- `expect`, where recorded: whether the front end should decode the kernel (`lowers`) or refuse it by name (`refused`).
- `verdict`: for a toy kernel or a broken copy, the verdict it should receive: `proved` or the property proved, `refused`, or the defect, for example `race`, `deadlock` or `wrong-output`.
- `variant`, for a broken copy, the kernel it breaks, and `reduces`, for a toy kernel or its copy, the production kernel whose pattern it reduces, which need not be in this folder.
- `central`: the 22 production kernels the front end and the model's costs were measured against until December 16, when the production set replaced them; hardware tests that sampled them read the field (`hardware/tests/alu-diff/gen.py`).

After the entries, `coverage` lists for each mechanism, instruction and kind of output the kernels that exercise it.
