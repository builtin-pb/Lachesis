# Lachesis for AMD GPUs

This experiment applies [Lachesis](../Lachesis/README.md)'s approach to AMD compiler output. The Lean proofs take **gfx1201 machine words** as input. The first target is wave32 on the Radeon AI PRO R9700. The [guarded store](kernels/guarded.hip) implements the same operation as [the PTX example K1](../kernels/k1-guarded-store.ptx).

## Run the checks

Install [elan](https://github.com/leanprover/elan) so Lake can use the version in [lean-toolchain](lean-toolchain). The proofs and regression checks run on a CPU and use only Lean's standard library. From the repository root, run

```bash
bash AMD/check.sh
```

For an individual launch, give the checker a fixture, workgroup count, work-items per group, 32-bit value, allocation size in bytes and base byte address. All arguments after the filename are decimal.

```bash
cd AMD
.lake/build/bin/amdchk kernels/guarded.hex 3 33 17 4 4096
.lake/build/bin/amdchk kernels/fill.hex 1 33 17 132 4096
```

The first command prints one store. The columns give its byte address, value, group and local work-item index.

```text
ok 1 stores
4096 17 0 0
```

Two ways to break the fill contract are to launch another group or to remove a byte from the allocation. Both commands below exit with status 1 and identify the first offending work-item. These examples run entirely in the model.

```bash
.lake/build/bin/amdchk kernels/fill.hex 2 33 17 132 4096
.lake/build/bin/amdchk kernels/fill.hex 1 33 17 131 4096
```

## What Lean proves

[Proofs.lean](LachesisAMD/Proofs.lean) connects each fixture's decoding to its safety conditions in both directions and characterizes every store. The proofs quantify over all launches satisfying [`Launch.Valid`](LachesisAMD/Model.lean). A grid has 1 to 2³² − 1 workgroups, each with 1 to 1,024 work-items along X. The base is four-byte aligned, the byte interval fits in the 64-bit address space and the value is any 32-bit word. On hardware, the launch must also be supported by the runtime and the output allocation must be writable.

| Theorem | Necessary and sufficient condition for safety in the model | Writes |
|---|---|---|
| `guarded_kernel` | At least 4 output bytes | Only work-item 0 of group 0 writes. It stores the value at the base. |
| `fill_kernel` | Exactly one group and at least 4 bytes per work-item | Each work-item with local index `j` stores the value at `base + 4*j`. |

`Safe` requires every wave to reach its final `s_endpgm`, every store to be aligned and within the allocation, and stores from distinct work-items to have disjoint byte ranges. `fill_race` proves a conflict for any grid with multiple groups, even when both stores carry the same value. `fill_too_short` proves an insufficient allocation violates safety. `fill_covers` supplies a writer for each requested word.

The proofs use Lean's kernel to check fixture decoding. [Tests.lean](Tests.lean) prints the axioms of both headline theorems and exercises invalid encodings, branch targets, missing waits, partial waves, bounds, address overflow and races. The [concrete checker](LachesisAMD/Check.lean) enumerates small launches for debugging. Its implementation is outside the proofs.

## Model and assumptions

* [Decode.lean](LachesisAMD/Decode.lean) recognizes 13 exact instruction encodings, including operand choices. A fixture has one instruction per line, with space-separated uppercase eight-digit hex dwords in program order. Branch distances count dwords from the next instruction. An unknown encoding, misplaced end or branch into an instruction fails decoding.
* [Model.lean](LachesisAMD/Model.lean) tracks a 32-lane EXEC mask, the relevant vector and scalar registers, pending argument loads and per-lane writes. The initial state assumes the observed one-dimensional ABI with group X in `ttmp9`, local X in `v0`, and the kernel argument pointer in `s[0:1]`. The value and pointer occupy offsets 0 and 8 in an immutable 16-byte argument segment disjoint from the output. See the [LLVM AMDGPU ABI](https://llvm.org/docs/AMDGPUUsage.html#initial-kernel-execution-state) and [AMD RDNA 4 ISA reference](https://docs.amd.com/v/u/en-US/rdna4-instruction-set-architecture).
* The model assumes scalar loads complete at the wait, compiler scheduling of ALU hazards and clauses is correct, and issued stores complete by host synchronization. It uses nonwrapping byte addresses. The kernels never read output memory, so their traces can be computed independently and checked for overlap across waves. No scheduler, cache, visibility or weak-memory semantics are modeled.
* This subset omits general register operands, global data loads, LDS, atomics, barriers, loops, floating point, matrix instructions and wave64. The theorems concern the two checked instruction streams. They do not establish correctness of the HIP compiler, loader, arbitrary binaries or the upstream production kernels on AMD.

## Hardware comparison

The [recorded run](hardware/r9700-rocm10.1.json) used ROCm 10.1.0 and HIP 7.16 on one R9700. All **117 launches** matched the model across 13 workgroup sizes from 1 to 1,024 and three input values. Each comparison checked the full 1,026-word allocation, including the words surrounding the output. Matching final values cannot by itself detect duplicate stores or prove race freedom.

To repeat this optional test, use Linux with Python 3, ROCm 10.1 (HIP 7.16), `hipcc`, the ROCm LLVM tools and a gfx1201 device. Set `ROCM_PATH` if ROCm is installed outside `/opt/rocm`. Set `HIP_VISIBLE_DEVICES` to one available GPU ordinal, then run from the repository root

```bash
bash AMD/check.sh --gpu
```

[verify.py](hardware/verify.py) compiles each HIP source with `hipcc -O2`, checks the relevant ABI directives, assembles and links a code object, and verifies the complete ELF function against the fixture using LLVM tools. It loads that same object through HIP and compares the resulting memory with the Lean checker's predictions. It stops on any instruction change. The script saves a report under `AMD/.work/` with toolchain, device and file hashes. Whole-object hashes can vary between builds even when the function bytes agree.

For a containerized ROCm installation, set `ROCM_LAUNCHER` to the absolute path of a wrapper that executes its arguments in the container with the current directory mounted and the selected GPU visible. The Lean build still runs on the host.

## Extending the model

To add a kernel, keep its HIP source and checked words together in [kernels](kernels/). Register the fixture as a Lake input so edits invalidate the proof. Add exact operand forms to the decoder, define their wave effects, and prove the resulting trace and launch contract. A kernel that reads mutable global memory will also need rules relating reads to writes across waves before this approach can justify its output.
