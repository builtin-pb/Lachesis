# T1455 (fadd-rn ordered rerun, B300): c111's model fold agrees at every tested length through 65,536

Do the erased c111 prefixes in [T1454](../T1454/README.md) recur when setup and launch share one stream? Does the PTX fold agree at the proof's one-CTA launch shape and through longer lengths? Does the blocking driver stream also order the legacy-stream setup used by the earlier harness?

## Run

November 27, 2026, 06:48–06:49 EST, by us, on one NVIDIA B300 SXM6 AC (148 SMs, driver 13040). HWADD2 at `6cd01d3a7` ran with the blocking `common/driver.hpp` edit subsequently landed as `1aead1043`. The target was `sm_103a`. Offline ptxas 12.9.86 and 13.3.73 at `-O3` and the driver JIT ran the hand-written addition probe. The unchanged corpus `c111-cumsum.ptx` ran under 13.3.73 and the JIT. CUDA 12.9's ptxas refused c111's PTX `.version 9.0`. SASS is from cuobjdump 13.3.73.

```sh
cd "$HOME/hw-fadd-rn-1127b"
OUT="$HOME/hw-fadd-rn-1127b/out-run" CUDA_HOME=/usr/local/cuda-13.3 CUDA_VISIBLE_DEVICES=0 PTXAS_LIST="/usr/local/cuda-12.9/bin/ptxas /usr/local/cuda-13.3/bin/ptxas jit" timeout 1800 bash hardware/tests/fadd-rn/run.sh > "$HOME/hw-fadd-rn-1127b/run.log" 2>&1
```

Each GPU row and the wrapper exited 0. The ordered harness queues its input copy, output prefill, kernel and readback on one stream. The legacy control uses the earlier legacy-stream calls with the now-blocking launch stream and a distinct prefill, `0xffbadbad`. Both c111 toolchain cubins are byte-identical to their T1454 counterparts, and the JIT control's cubin is byte-identical to the JIT ordered cubin. All saved SASS checks pass. The 28 c111 `FADD`s per listing have no flush or contraction. The only other float opcodes synthesize constants.

The HWADD2 checkout generated the new model files as follows (`MODEL` is its absolute `scratch/model` directory and `OLD_MODEL` is `scratch/full`):

```sh
python3 -I -B hardware/tests/fadd-rn/gen.py "$MODEL"
cp "$OLD_MODEL/pairs.expect" "$MODEL/pairs.expect"
cd Lachesis
<build>/d5build.sh --timeout=600 lean --run Expect.lean cumsum "$MODEL/cumsum.bin" -o="$MODEL/cumsum.expect"
python3 -I -B ../hardware/tests/fadd-rn/compare.py --selftest "$MODEL"
```

The pairs input hash matches T1454 exactly, so HWADD2 reused those model words. The new c111 fold computed 5,391,104 words in 137.195 s. The independent exact rational add agreed with the model files. The self-test caught 58 of 58 injected errors, recognized simulated prefill prefixes in each of the 24 legacy-control records and returned `partial` on half coverage. The saved hardware results were checked locally:

```sh
for tag in 12.9.86 13.3.73 jit; do
    python3 -I -B hardware/tests/fadd-rn/compare.py <work>/model <work>/hwresults/1127/fadd2/out-run/"$tag"
done
```

## Rows and results

**Standalone addition.** The same 592 × 256 launch and 17,047,552 pairs as T1454, including all ten [input classes](../T1454/README.md#addition-rows). Every build compared every pair with zero mismatches. All 69,460 NaN results per build again had the word `0x7fffffff`. Agreement on NaNs is agreement on class. The compiled run samples round-to-nearest f32 operations on one GPU.

**Ordered c111 and legacy-stream control.** Each of ptxas 13.3.73 and the JIT ran 24 records twice (once per stream setup), comparing 5,391,104 words per setup and toolchain. Every result equals the model's corresponding partial sum, with zero prefill words in either setup. The four `.result` files are also byte-identical to `cumsum.expect`. Each record with R rows of length L allocates 2·R·L input bytes and 4·R·L output bytes.

| Launch | Lengths L | Rows | Words per setup and build | What it covers |
| --- | --- | ---: | ---: | --- |
| 2 CTAs × 128 threads | 4, 8, 12, 16, 28, 1,024 | 128 | 139,776 | The original tail and main-loop cases, including the shorter failed row. |
| 2 CTAs × 128 threads | 16 | 512 | 8,192 | Two rows per thread. |
| 2 CTAs × 128 threads | 65,536 | 16 | 1,048,576 | The longer failed row on the original launch. |
| 1 CTA × 32 threads | 4, 8, 12, 16 | 32 | 1,280 | The c111 proof's launch geometry and lengths within its `LaunchOK` size bounds. |
| 1 CTA × 32 threads | Powers of two from 32 through 65,536 | 32 | 4,193,280 | The same launch geometry with extended buffers, up to 4,096 main-loop iterations per row. |

The restored T1454 rows and the zero-prefill control support the harness diagnosis and confirm the blocking stream's ordering for these calls. The one-CTA rows provide hardware evidence for these lengths and inputs. The proof's `LaunchOK` fixes the modeled load's buffers to 1,024 and 2,048 bytes, which bound L by 16. The larger runs use proportionally larger buffers, and positions near 32-bit index wrap are untested. The comparison checks the model's rounded fold, including test rows that overflow. The proof's separate `InputsOK` premise bounds the sum of the input magnitudes for its finite-error claim.

## Files

- [Run log](run.log), [model computation log](model.log) and [comparison self-test](selftest.log).
- `out-run/inputs/` contains the input manifest and class names. `out-run/<tag>/` holds the PTX, SASS, `.check` files, row outputs, toolchains and regenerated `compare.txt`. All three comparisons report `verdict=agree`.
- [Hashes](sha256.txt) cover omitted input binaries, class bytes, result files and cubins relative to `<work>/hwresults/1127/fadd2/`. The `model/*.expect` paths refer to `scratch/model/`.
