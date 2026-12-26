# T1481 (B300): `.ftz` flushes a round-to-nearest `mul` or `fma` result by tininess after rounding: HW+, a calibration firing in the same run

**Question.** PTX's `.ftz` flushes "subnormal inputs and results to sign-preserving zero" (S:11208–11213) without saying whether a result is subnormal before or after rounding. T030 and T085 decide it for directed `mul.ftz.f32`; T030's `fma.rn` class lies between half a unit and one unit of 2^-150 below 2^-126, where both readings flush. This run takes round-to-nearest `mul` and `fma` into the window where the two readings differ: an exact result 2^-126 − d with 0 < d < 2^-151 rounds to the least normal 2^-126 (after rounding: kept) but is below 2^-126 before rounding (before rounding: flushed).

**Program** (`<hw-outputs>/trifp1-ftz-rn/test.cu`,, December 9). 32,768 cases per class, both signs, every operand loaded from global memory at run time (no constant folding):
- class 0: `mul.rn.ftz.f32` with the exact product 2^-126 − d, 0 < d < 2^-151;
- class 1: `fma.rn.ftz.f32` with that product and a ±0 addend;
- class 2: `fma.rn.ftz.f32` with a cancelling addend ∓2^-126, the same window for the exact sum;
- class 3 (calibration): `mul.rn.ftz.f32` with 2^-151 < d < 2^-150, where both readings flush.

Each case beside its non-`.ftz` control (`mul.rn.f32`, `fma.rn.f32`). SASS (`sass-excerpts.txt`): `FMUL.FTZ` and `FFMA.FTZ` on run-time operands, the controls `FMUL` and `FFMA`.

**Machine.** B300, the B300 node GPU 0, December 9, 2026, 21:21 EST (agent-bus entry `user-20261209-212114`); CUDA 13.3, `nvcc -O2 -arch=sm_103a`.

**Result** (`outputs/out.txt`):

| class | zero | signed least normal | other | control wrong | sign wrong |
|---|---|---|---|---|---|
| 0 `mul.rn.ftz`, d < 2^-151 | 0 | 32,768 | 0 | 0 | 0 |
| 1 `fma.rn.ftz`, ±0 addend | 0 | 32,768 | 0 | 0 | 0 |
| 2 `fma.rn.ftz`, cancelling addend | 0 | 32,768 | 0 | 0 | 0 |
| 3 calibration, 2^-151 < d < 2^-150 | 32,768 | 0 | 0 | 0 | 0 |

So `.ftz` reads the rounded result: tininess after rounding, for `mul.rn.ftz.f32` and `fma.rn.ftz.f32`, the calibration flushing every case in the same run. Every non-`.ftz` control gave the signed least normal.

**Status.** HW+ · B (one machine, one ptxas: provisional beyond the B300 and CUDA 13.3). Other operations are untested here: `add` cannot reach the window (an exact sum of two `.f32` values this small is a multiple of 2^-149, never strictly inside it), `div` was not tried, nor half precision.

**Caveats.** The sources and binary stay in `<hw-outputs>/trifp1-ftz-rn/` (`sha256.txt`); README there is this record's first draft (unnumbered). ours numbered and indexed it.

**Litmus.** `litmus/numerics/ftz-rn-mul-fma-tiny-after-rounding-keeps-least-normal.litmus` (`allowed`).
