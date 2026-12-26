# T1454 (fadd-rn, B300): all 17,047,552 addition pairs agree, and a harness race erases the first words of the two longest c111 rows

Does `add.rn.f32` on a B300 agree with Lachesis on rounding, zeros, subnormals, overflow and special values? Does the captured `c111-cumsum.ptx` give every partial sum of the model's fold from +0?

## Run

November 27, 2026, 06:16–06:17 EST, by us, on one NVIDIA B300 SXM6 AC (148 SMs, driver 13040). HWADD1 at `a7372c763` ran a hand-written add probe and the unchanged corpus c111 PTX for `sm_103a`. The toolchains were ptxas 12.9.86 and 13.3.73 at `-O3`, and the driver JIT, with cuobjdump 13.3.73. ptxas 12.9 refused c111's PTX `.version 9.0` (max 8.8). Its result covers the standalone probe.

```sh
cd "$HOME/hw-fadd-rn-1127"
OUT="$HOME/hw-fadd-rn-1127/out-run" CUDA_HOME=/usr/local/cuda-13.3 CUDA_VISIBLE_DEVICES=0 PTXAS_LIST="/usr/local/cuda-12.9/bin/ptxas /usr/local/cuda-13.3/bin/ptxas jit" timeout 1800 bash hardware/tests/fadd-rn/run.sh > "$HOME/hw-fadd-rn-1127/run.log" 2>&1
```

Every GPU row exited 0. The wrapper exited 1 because its original SASS check counted c111's constant-only `HFMA2 R, -RZ, RZ, 0, 0` initializers as arithmetic. The corrected checker at `6cd01d3a7` reads 28 plain `FADD`s in each c111 build and recognizes the zeroing as two constant moves (13.3.73) or one (JIT). Each standalone probe has one plain `FADD` per 64-bit input load site, with no FTZ, saturation or contraction.

The HWADD1 checkout generated the model inputs and expected words with these commands (`MODEL` was its absolute `scratch/full` directory):

```sh
python3 -I -B hardware/tests/fadd-rn/gen.py "$MODEL"
cd Lachesis
<build>/d5build.sh --timeout=1500 lean --run Expect.lean pairs "$MODEL/pairs.bin" -o="$MODEL/pairs.expect"
<build>/d5build.sh --timeout=600 lean --run Expect.lean cumsum "$MODEL/cumsum.bin" -o="$MODEL/cumsum.expect"
python3 -I -B ../hardware/tests/fadd-rn/compare.py --selftest "$MODEL"
```

`Expect.lean` at `a7372c763` calls the model's `Numerics.compute` with the front end's f32 format and `rn` modifiers. Its word files took 444.547 s for the pairs and 31.425 s for c111's 1,196,544 words. The self-test agreed with an independent exact rational IEEE add on the model files and caught 18 of 18 injected errors. Truncating the expected pairs to half gave `partial`.

The archived comparisons were regenerated locally with the merged [comparator](../../tests/fadd-rn/compare.py), which checks the inputs' hashes and counts erased prefixes. The recheck uses the same [SASS checker](../../tests/fadd-rn/sass.py).

```sh
for tag in 12.9.86 13.3.73 jit; do
    python3 -I -B hardware/tests/fadd-rn/compare.py <work>/full <work>/hwresults/1127/fadd/out-run/"$tag"
done
for tag in 13.3.73 jit; do
    dir=hardware/b300-2026-11-27/T1454/out-run/"$tag"
    entry=$(sed -n 's/^\.entry \([A-Za-z0-9_]*\)(.*/\1/p' "$dir/fadd-rn-c111.ptx")
    python3 -I -B hardware/tests/fadd-rn/sass.py "$dir/fadd-rn-c111.sass" "$entry" 28
done
```

## Addition rows

One 592-CTA, 256-thread grid per toolchain strides through 17,047,552 pairs generated with seed `0x4857414444310001`. All three builds compare every pair with zero mismatches in every class. NaNs are compared by class because PTX leaves their payload open. Every one of the 69,460 NaNs per build had the observed word `0x7fffffff`.

| Class | Pairs per build | What it exercises |
| --- | ---: | --- |
| `ties` | 65,536 | Round to even within a binade and across carries and drops. |
| `overflow` | 32,768 | The overflow threshold at MAX plus half an ulp, with both signs. |
| `subnormal` | 65,536 | Subnormal inputs and outputs survive, including carry into a normal. |
| `cancel_zero` | 16,384 | Finite cancellation to +0 and the four signed-zero combinations. |
| `zero_operand` | 16,384 | Both signs of zero as operands to finite nonzero values, subnormals included. |
| `opposite_close` | 65,536 | Cancellation and renormalization of nearby opposite magnitudes. |
| `infinities` | 4,096 | Finite plus infinite and infinite plus infinite, including two NaN cases. |
| `nan` | 4,096 | Quiet and signaling NaN operands of varied signs and payloads. |
| `hashed_near` | 8,388,608 | Finite inputs within 27 exponent fields, spanning the alignment shifts that can round. |
| `hashed_uniform` | 8,388,608 | General rounding on uniform 32-bit words, including 65,362 NaNs. |

This is finite agreement for the sampled pairs as compiled on this B300. Other architectures, input pairs and rounding or flush modifiers are outside the run.

## c111 rows

Each record ran once per supported toolchain with 2 CTAs of 128 threads. The row length and row count below are the actual kernel arguments. The newer comparator prints `threads=0` for these files because their older format omits the thread-count field.

| L | Rows | Words per build | Reading |
| ---: | ---: | ---: | --- |
| 4 | 128 | 512 | All match, one tail chunk. |
| 8 | 128 | 1,024 | All match, two tail chunks. |
| 12 | 128 | 1,536 | All match, three tail chunks. |
| 16 | 128 | 2,048 | All match, one main-loop iteration. |
| 28 | 128 | 3,584 | All match, one iteration and three tail chunks. |
| 16 | 512 | 8,192 | All match, two rows per thread. |
| 1,024 | 128 | 131,072 | Harness fault, all other words match. |
| 65,536 | 16 | 1,048,576 | Harness fault, all other words match. |

HWADD2 traced both failed records to the harness's legacy-stream copy and prefill racing the kernel on a non-blocking stream. The 13.3.73 build has 4,452 and 2,036 `0xffffffff` words, with 28–44 and 120–128 words erased per row respectively. The JIT has 8,820 and 1,384, with 64–76 and 72–96 erased per row. Every erased word is in a prefix, all rows are hit, and the prefix length varies within one launch. The kernel stores unconditionally from front to back, one thread per output word, and later partial sums accumulated through the erased prefixes. A readback before completion would leave suffixes. Those facts identify the late prefill, and [T1455](../T1455/README.md) reruns the exact same cubins with ordered setup and recovers every word. The erased words in this first run were never observed. These two rows are harness faults. The six complete rows are observations on the original two-CTA launch.

## Files

- [Run log](run.log) and [model and self-test log](model.log). `out-run/inputs/` contains the input manifest and class names.
- `out-run/<tag>/` contains the toolchain, PTX, SASS, raw logs, original `.check` files, corrected c111 `.recheck` files where c111 ran, and the regenerated `compare.txt` including the first-run mismatch verdicts.
- [Hashes](sha256.txt) cover omitted input binaries, class bytes, result files and cubins relative to `<work>/hwresults/1127/fadd/`. The `model/*.expect` paths refer to `scratch/full/`.
