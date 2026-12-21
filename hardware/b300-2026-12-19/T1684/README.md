# T1684 (B300): three-source `min` and `max` `.abs.f32`, `.ftz` and `.NaN` included, return the min or max of the three sources' absolute values, PTX's text: every row under ptxas 13.3 and 12.9, each form one `FMNMX3` with `|R|` sources; a NaN result is always `0x7fffffff`; ptxas rejects the two-source `max.abs.f32`

**Question.** PTX gives `.abs` without `.xorsign` only with three sources, `min{.ftz}{.NaN}{.abs}.f32 d, a, b, c` ([S:12399](../../../reference/ptx-isa-9.4.txt#L12399), [S:12531](../../../reference/ptx-isa-9.4.txt#L12531)), says "the magnitude of destination operand d is the minimum of absolute values of both input arguments" ([S:12409](../../../reference/ptx-isa-9.4.txt#L12409)) and "if the result of min is NaN then the .xorsign and .abs modifiers will be ignored" ([S:12419](../../../reference/ptx-isa-9.4.txt#L12419), [S:12551](../../../reference/ptx-isa-9.4.txt#L12551)), and its semantics block takes `|a|`, `|b|`, `|c|` and folds the two-input min (`min_num`, or `min_nan` under `.NaN`) from the left ([S:12420–12470](../../../reference/ptx-isa-9.4.txt#L12420); `max` the same, [S:12553–12603](../../../reference/ptx-isa-9.4.txt#L12553)). "Both input arguments" names two sources, the block three; signed zeros, subnormals under `.ftz` and NaN results are only implied. The front end does not read `.abs` without `.xorsign` (`Lachesis/Front/Compute.lean`, `minMax`); 31 TransformerEngine kernels of the coverage corpus stop at `max.abs.f32 d, a, b, c`. What does the B300 return?

## Result

Every row of every `.abs` form fits one rule, **A**, PTX's text, under both toolchains (`abs3.py classify`; the output words of 13.3 and 12.9 are byte-identical): for a row `(a, b, c)`, the sources flushed to the zero of their sign first under `.ftz`, the result is `pick(pick(|a|, |b|), |c|)`, `pick` PTX's two-input min or max (−0 below +0; without `.NaN` a NaN gives way to the other source; under `.NaN` any NaN gives the canonical NaN). So:

- no NaN source: the least (`min`) or greatest (`max`) magnitude, sign bit clear; `min.abs(-0, +0, 1.0)`, `min.abs(-0, -0, -0)` and `min.abs(-0, -2.5, -0.5)` give `+0`; `max.abs(-inf, 1.0, -2^-149)` gives `+inf`; the subnormal `-2^-149` gives `0x00000001` without `.ftz` and `+0` with it;
- under `.NaN`, a NaN in any source, one, two or three: `0x7fffffff`;
- without `.NaN`, one or two NaNs: the min or max of the other sources' magnitudes; three NaNs: `0x7fffffff`, never a source's payload or sign.

No `.abs` result had its sign bit set (18,504 rows).

| Forms (min and max each) | rows per form (finite, one NaN, two NaN, three NaN) | A misses | B misses | C misses | D misses |
| --- | --- | ---: | ---: | ---: | ---: |
| `min.NaN.abs`, `min.ftz.NaN.abs` | 2,313 (729, 576, 864, 144) | 0 | 534, 480 | 405, 405 | 665, 665 |
| `max.NaN.abs`, `max.ftz.NaN.abs` | 2,313 | 0 | 372, 354 | 105, 101 | 377, 365 |
| `min.abs`, `min.ftz.abs` | 2,313 | 0 | 894, 840 | 981, 981 | 2,069, 2,069 |
| `max.abs`, `max.ftz.abs` | 2,313 | 0 | 732, 714 | 513, 509 | 1,709, 1,697 |
| controls without `.abs`: `min`, `max`, each plain, `.ftz`, `.NaN`, `.ftz.NaN` (8) | 2,313 | 0 | 0 | 0 | 0 |

37,008 rows per toolchain. The candidates, stated in [`abs3.py`](../../tests/nan-extremum-half/abs3.py) (`expect`) and fitted to every row:

- **B**, the absolute value of the plain three-way result, `|pick(pick(a, b), c)|`: refuted by 4,920 rows (3,480 finite, 1,440 with one NaN) where the signed extremum is not the extreme magnitude (`min.NaN.abs(1.0, 1.0, -2.5)` gave `1.0`, B `2.5`).
- **C**, `.abs` of `a` and `b` only ("both input arguments", S:12409), `pick(pick(|a|, |b|), c)`: refuted by 4,000 rows (2,032 finite, 816 with one NaN, 1,152 with two) where a negative `c` decides (`min.NaN.abs(1.0, 1.0, -2.5)` gave `1.0`, C `-2.5`).
- **D**, `.abs` ignored: refuted by 9,616 rows (`max.NaN.abs(1.0, 1.0, -2.5)` gave `2.5`, D `1.0`).

Without `.abs` the rules coincide and are the model's present reading, the left fold of `Float.Arith.pick` over the signed sources: every row of the eight controls fits it, as T1168 found for three-input `min` and `max` (`FMNMX3`). Every NaN result in the run, `.abs` or not, is `0x7fffffff`: 12,672 `.NaN` rows with a NaN source and the 1,152 three-NaN rows without `.NaN`, as T1112 found for f32 NaN results.

## The model

Rule A is the composition the job proposes: each source's `Float.Arith.abs` (a NaN giving an unspecified NaN, `Lachesis/Model/Float.lean`), then the three-way `Float.Arith.pick` with the form's `.ftz` and `.NaN`, as `minMax` composes them for `.xorsign.abs`. It holds on every row, NaN rows included: under `.NaN` the pick gives the canonical NaN, measured `0x7fffffff`; without it a NaN gives way, and three NaNs give the model's "any NaN", measured `0x7fffffff`. No sign flip follows, so the `.xorsign` corner T1682 settled does not arise.

## Two-source `max.abs.f32`

PTX's syntax has no two-source `.abs` without `.xorsign`. ptxas 13.3.73 and 12.9.86 both reject `max.abs.f32 %z, %x, %y;` (exit 255; [`outputs/two-source/two.results`](outputs/two-source/two.results)):

```
ptxas two.ptx, line 13; error   : Modifier '.abs' requires modifier '.xorsign'
ptxas fatal   : Ptx assembly aborted due to errors
```

Not run.

## Method

[Probe](../../tests/nan-extremum-half/README.md), family `abs3` ([`abs3.py`](../../tests/nan-extremum-half/abs3.py), pinned by [`reference-abs3.json`](../../tests/nan-extremum-half/reference-abs3.json)): 16 instructions, `min` and `max` `.f32` with three sources, with and without `.ftz` and `.NaN`, with `.abs` and, as controls, without. One thread per case loads the three sources from global memory (the harness reads three words per case from a `NANX0003` input file), runs the instruction and stores the word. Cases per instruction: every triple of nine finite words (1.0, −2.5, −0.5, +0, −0, +inf, −inf, the largest subnormal and the negative subnormal of least magnitude), so signed zeros, infinities, subnormals of both signs, and triples whose largest and smallest magnitudes are negative occur in each position (729); each of the probe's twelve f32 NaNs (both signs; signaling and quiet; smallest, middle and largest payload) in each position beside every pair of 1.0, −2.5, −0, −inf (576); each ordered pair of NaNs in each two positions beside −2.5 and beside −0 (864); 144 NaN triples `(n_i, n_j, n_(i+j mod 12))`, every pair of NaNs in every two positions. The SASS audit (`abs3.py audit`) passed under both toolchains with identical instructions: each kernel is one `FMNMX3` after the three `LDG` and before the `STG`, `.FTZ` iff `.ftz`, `.NAN` iff `.NaN`, `|R|` sources iff `.abs`, selector `PT` (min) or `!PT` (max), e.g. `FMNMX3.FTZ.NAN R11, |R2|, |R5|, |R6|, !PT` for `max.ftz.NaN.abs.f32` and `FMNMX3 R11, R2, R5, R6, PT` for `min.f32`. The CPU dry run (`FAMILY=abs3 run.sh --cpu-dry-run`) fits each rule's synthetic output to that rule alone in every `.abs` form and to every rule in the controls; the `nan` and `xorsign` dry runs still pass with the three-operand harness.

## Run

December 19, 2026, 22:29 EST, one NVIDIA B300 SXM6 AC (cc 10.3), driver 620.70.10, GPU 1 through the agent board (backfill, the GPU shared with others' jobs, about 67 GB of its memory free), exit 0. ptxas 13.3.73 and 12.9.86, `-O3 -arch=sm_103a`; builds and runs under `ulimit -v 134217728`. The cubins the run built are byte-identical to those audited beforehand.

```sh
for v in 13.3 12.9; do
  FAMILY=abs3 CUDA_ROOT=/usr/local/cuda-$v CUDA_VISIBLE_DEVICES=<allocated-B300> OUT=<new-output>/abs3-$v hardware/tests/nan-extremum-half/run.sh
done
```

## Files

`outputs/abs3-<ptxas>/` for `abs3-13.3` and `abs3-12.9`: `inputs.bin`, `kernel.ptx`, `kernel.sass`, `actual.bin`, `audit.results`, `report.results`, `ptxas.version`, `launch.log`, `run.log`, the empty `host.build` and `ptxas.build`. `outputs/two-source/`: `two.ptx` and the two ptxas messages, `two.results`. `outputs/sha256.txt` hashes every file under `outputs/`; harness binaries and cubins are left out.

Saved-data recheck, from the repository root, needing only Python 3:

```bash
set -euo pipefail
out=hardware/b300-2026-12-19/T1684/outputs
probe=hardware/tests/nan-extremum-half
for v in 13.3 12.9; do
  timeout 180 python3 -B "$probe/abs3.py" classify "$out/abs3-$v/inputs.bin" "$out/abs3-$v/actual.bin" | cmp - "$out/abs3-$v/report.results"
  timeout 180 python3 -B "$probe/abs3.py" audit "$out/abs3-$v/kernel.sass" | cmp - "$out/abs3-$v/audit.results"
done
```

## Scope

One device type (sm_103a), two ptxas versions, run-time operands only (no folded constants), `.f32` only (PTX gives three sources only there). The NaNs are the probe's twelve f32 NaNs, the finite values nine; other payloads and values are unmeasured, and the NaN rows place NaNs beside four finite values (one NaN) or two (two NaNs) only.
