# The front end

The front end reads PTX text straight into a program of the model: each thread's instructions (`Instr`, [Model/Syntax.lean](../Model/Syntax.lean)), its place in warps, CTAs and clusters, and the program's memory with its initial contents. No typed copy of PTX's instructions sits in between. It is trusted together with the model.

## From text to a program

- A kernel, an `.entry` of a `.ptx` module, is decoded once with no launch (`decodeKernelText`), and `KLaunch.prog` gives the program of every thread of a launch. A theorem about every launch therefore quantifies over `KLaunch`. A litmus file lists its threads and launch in its header (`readLitmus`).
- Each statement is read by the form its instruction name selects, the longest name in the table the opcode begins with (`lookupForm`). A form reads each qualifier by the name PTX's syntax block spells and each operand at the type the block gives, and cites that block.
- A call is of a CUDA runtime function (`runtime`, D-RT), its `.param` variables bytes that only `ld.param` and `st.param` reach (`Bind.frame`). A module that defines a device function (`.func`) is refused by name.
- Shared variables are placed at the addresses and alignments ptxas gives them, other variables in slots of their own (D-LAY), and each thread receives its launch: its indices, special registers, barriers and warp meetings (`Env`).
- A polling or retry loop is recognized over the decoded lines and becomes one instruction that waits (`Loop.lean`). This is the front end's one premise about code patterns. A loop the front end does not recognize is a loop like any other, so a program that polls in it is never judged safe.

## What it does not take as written

- **Refused by name.** A construct outside the model makes the program unloadable with a message naming it (`refused: …`), never a guess. Among these are `wgmma`, the `tensormap.replace` fields other than the address, dimensions and strides, and some `tcgen05` forms; [SURFACE.md](../SURFACE.md) lists them all by file.
- **Not covered.** A qualifier, operand or type that no form reads fails its statement, so nothing an instruction says is dropped; only `.pragma` strings and debugging directives (`.file`, `.loc`, debug sections) are skipped.
- **Read with a warning.** For convenience, two constructs are accepted whose meaning rests on a promise the compiler may exploit or a choice PTX leaves to it; the front end counts them and the tools print a warning:
  - `bra.uni` is read as `bra`. Unguarded, the two are the same (S:26346–26353). Guarded, the reading assumes the guard agrees across the warp's active threads, as `.uni` promises (D-UNI); on sm_90a and later, ptxas relies on that promise and does not reconverge when the guard diverges (T1286).
  - Floating-point `add`, `sub` and `mul` without a rounding modifier are read as their `.rn` forms, each rounded on its own (D-UNF). PTX lets the compiler fuse such operations into a fused multiply-add (S:11662–11667), so a verdict holds of the program with the operations kept separate.

  A kernel's claim admits neither a guarded `bra.uni` nor an unmarked operation (`KernelClaim`).

A statement with `.L2::cache_hint` is read as the statement without the hint after a line that checks its `cache_policy` operand, the last, against `0` and CUTLASS's named policies, which T971 saw the B300 accept, and the launch's other policies, those a `createpolicy` may give (`Env.policy`, D-POL, `readStmt`).

A call to the CUDA runtime's `vprintf` is read as no operation and one to `__assertfail` as a trap (D-RT); `brkpt` is also read as a trap.

## Modules, in reading order

1. [Instr.lean](Instr.lean): PTX's types (`Ty`) and the special registers a launch fixes (`SReg`).
2. [Module.lean](Module.lean): declarations, entry directives, targets, and what PTX asks of a launch.
3. [Decode.lean](Decode.lean): the variables' layout, each thread's environment (`Env`), the numbering of registers, where each address points, and each byte's initial contents.
4. [Kit.lean](Kit.lean): reading one statement: its tokens, guard, opcode and operands, and the reader every form runs on them.
5. [Compute.lean](Compute.lean), [Memory.lean](Memory.lean), [Async.lean](Async.lean): the forms, for register computations; for memory, fences, barriers, mbarriers and warp collectives; and for asynchronous copies, `tcgen05` and matrix instructions.
6. [Table.lean](Table.lean): control flow, and the table from instruction names to forms.
7. [Decl.lean](Decl.lean): declarations, bodies and a module's top level.
8. [Loop.lean](Loop.lean): recognized loops, and assembling a body's code.
9. [Kernel.lean](Kernel.lean): a decoded kernel (`KDecoded`) and its launch (`KLaunch`).
10. [Prog.lean](Prog.lean): a kernel's text, end to end (`decodeKernelText`), and the form of a kernel's claim (`KernelClaim`).
11. [Litmus.lean](Litmus.lean): a litmus file, end to end (`readLitmus`): its launch, threads and tensor maps. No kernel's claim rests on it.
