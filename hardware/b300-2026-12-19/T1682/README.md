# T1682 (B300): `min` and `max` `.NaN.xorsign.abs` on `.f32`, `.f16`, `.bf16`, `.f16x2` and `.bf16x2`, `.ftz` included, give the canonical NaN unflipped when a source is NaN and otherwise the pick of the magnitudes with the sources' XOR sign, lane by lane: PTX's text, every lane under ptxas 13.3 and 12.9; without `.NaN` the model's reading holds on every lane

**Question.** PTX says that under `.NaN` "the result is canonical NaN if any of the inputs is NaN" ([S:12406](../../../reference/ptx-isa-9.4.txt#L12406), [S:12538](../../../reference/ptx-isa-9.4.txt#L12538), [S:14207](../../../reference/ptx-isa-9.4.txt#L14207), [S:14323](../../../reference/ptx-isa-9.4.txt#L14323)), that `.xorsign` sets the sign to the XOR of the inputs' signs taken "before applying .abs" ([S:12417](../../../reference/ptx-isa-9.4.txt#L12417), [S:14216](../../../reference/ptx-isa-9.4.txt#L14216)), and that "if the result of min is NaN then the .xorsign and .abs modifiers will be ignored" ([S:12419](../../../reference/ptx-isa-9.4.txt#L12419), [S:12551](../../../reference/ptx-isa-9.4.txt#L12551), [S:14219](../../../reference/ptx-isa-9.4.txt#L14219), [S:14335](../../../reference/ptx-isa-9.4.txt#L14335)). The semantics blocks guard the flip by the result (`!isNaN(d)`, [S:12468](../../../reference/ptx-isa-9.4.txt#L12468), [S:12601](../../../reference/ptx-isa-9.4.txt#L12601), [S:14236](../../../reference/ptx-isa-9.4.txt#L14236), [S:14257](../../../reference/ptx-isa-9.4.txt#L14257), [S:14352](../../../reference/ptx-isa-9.4.txt#L14352)) except the packed `max` block, which tests the first source (`!isNaN(fA[i])`, [S:14373](../../../reference/ptx-isa-9.4.txt#L14373)). The front end refuses `.NaN` with `.xorsign.abs` because the flip could change the canonical NaN (`Lachesis/Front/Compute.lean`, `minMax`). Does the B300 flip the sign of a NaN result, and does a lane's flip ever reach the other lane?

## Result

Every lane of every form fits one rule, **A**, PTX's text, under both toolchains (`xorsign.py classify`; the output words of 13.3 and 12.9 are byte-identical): for each lane `(a, b)` with sign bits `sa`, `sb`, the operands flushed to the zero of their sign first under `.ftz`,

- neither a NaN: the min or max of `|a|` and `|b|` with the sign `sa ^ sb`;
- under `.NaN`, a NaN in either: the canonical NaN, `0x7fff` for f16 and bf16 and `0x7fffffff` for f32 (T1459, T1112, T1168), its sign never set;
- without `.NaN`, one NaN: the other operand's magnitude with the sign `sa ^ sb`, the NaN's sign counted; two NaNs: the canonical NaN, unflipped.

| Forms (min and max each) | lanes per form (finite, one NaN, two NaN) | A misses | B misses | C misses | D misses |
| --- | --- | ---: | ---: | ---: | ---: |
| `.NaN.xorsign.abs` `.f32`, `.ftz.f32`, `.f16`, `.ftz.f16`, `.bf16` (10) | 676 (196, 336, 144) | 0 | 240 | 84 | 0 |
| `.NaN.xorsign.abs` `.f16x2`, `.ftz.f16x2`, `.bf16x2` (6) | 8,112 (3,880, 2,016, 2,216) | 0 | 2,792 | 504 | 0 |
| `.xorsign.abs` `.f32`, `.ftz.f32`, `.f16`, `.ftz.f16`, `.bf16` (10) | 676 (196, 336, 144) | 0 | 0 | 84 | 168 |
| `.xorsign.abs` `.f16x2`, `.ftz.f16x2`, `.bf16x2` (6) | 8,112 (3,880, 2,016, 2,216) | 0 | 0 | 504 | 1,008 |

110,864 lanes per toolchain. The candidates, stated in [`xorsign.py`](../../tests/nan-extremum-half/xorsign.py) (`expect`) and fitted to every lane:

- **B**, the canonical NaN with the XOR sign: refuted by every `.NaN` lane whose sources' signs differ (19,152 lanes in all): each gave the positive canonical word (`a 0x7c01 b 0xbc00` gave `0x7fff`, B `0xffff`).
- **C**, the packed `max` block read literally (S:14373), the sign set only where `a` is not a NaN, fitted to every form: refuted under `.NaN` by every lane where `b` alone is a NaN and the signs differ, and without `.NaN` by every lane where `a` alone is a NaN and the signs differ (`a 0x7c01 b 0xbc00` gave `0xbc00`, C `0x3c00`): 84 lanes per scalar form and 504 per packed form, the three packed `max` forms, the block's own, included.
- **D**, without `.NaN` the other operand returned as it is (the NaN's sign ignored): refuted by every one-NaN lane with a negative NaN, 7,728 in all (`max.xorsign.abs.f16`: `a 0xfc01 b 0x3c00` gives `0xbc00`). Under `.NaN` D is A.

Lanes are independent: in the packed forms the other lane held finite values of differing signs (1.0 and -2.5), +0 and +inf, or two NaNs (`oth-nan`), and every lane fits A whatever it held, so a finite lane's flip never touched a NaN lane nor a NaN lane its neighbour. All 30,192 NaN lanes under `.NaN` and all 14,736 two-NaN lanes without it gave the one positive canonical word; the flip touched no NaN result.

Controls in the same run: the probe's existing family (`.NaN` without `.xorsign.abs`, plain `min.f16` and `max.bf16x2`, the f32 `.NaN` controls) reproduced T1459 under both toolchains (`SUMMARY f16: every NaN-modifier instruction gives H1, 0x7fff`, the same for bf16, `CONTROLS PASS`; its output words identical across toolchains).

## The model

Without `.NaN` the front end's reading (`minMax`: the `.pick` of the sources' `Float.Arith.abs`, then the sign bits XORed where the sources' differ) is rule A there: it holds on all 55,432 lanes, the 14,736 two-NaN lanes being NaNs as the model's "any NaN" allows. With `.NaN`, the same composition with `Arith.pick`'s `nan` set would flip the canonical NaN where the sources' signs differ (rule B), as `minMax`'s refusal said; the machine refutes that. Its rule is the `.NaN` pick of the magnitudes, left as it is when it is a NaN and given the XOR sign otherwise. TRIFORMS3 reads it so: the flipped pick, picked with itself under `.NaN`, which keeps a number and makes a NaN the canonical one (`minMax`; `xorsign_nan` in `Lachesis/Tests/FrontMore.lean`).

## Method

[Probe](../../tests/nan-extremum-half/README.md), family `xorsign` ([`xorsign.py`](../../tests/nan-extremum-half/xorsign.py), pinned by [`reference-xorsign.json`](../../tests/nan-extremum-half/reference-xorsign.json)): 32 instructions, `min` and `max`, with and without `.NaN`, at `.f32`, `.f16`, `.bf16`, `.f16x2`, `.bf16x2` and with `.ftz` at `.f32`, `.f16`, `.f16x2` (PTX's syntax has no `.ftz` for bf16, S:14191–14192, S:14307–14308). One thread per case loads both operands from global memory, runs the instruction and stores the word. Cases: the probe's twelve NaNs per format (both signs; signaling and quiet; smallest, middle and largest payload) against the probe's nine finite values and their negations (1.0, 2.5, the smallest and largest subnormal, 0, infinity, the largest finite, each of both signs), in either operand; every NaN with every NaN; every finite pair; packed: each scalar case in lane 0 and in lane 1 beside three other-lane pairs. The SASS audit (`xorsign.py audit`) passed under both toolchains: each kernel is one `FMNMX` or `HMNMX2` with `.XORSIGN`, `.NAN` iff `.NaN`, `.FTZ` iff `.ftz`, `.BF16_V2` for bf16, `|R|` operands and selector `PT` (min) or `!PT` (max), e.g. `HMNMX2.BF16_V2.NAN.XORSIGN R9, |R2|, |R5|, PT` for `min.NaN.xorsign.abs.bf16x2` and `FMNMX.FTZ.XORSIGN R9, |R2|, |R5|, !PT` for `max.ftz.xorsign.abs.f32`; the scalar halves read `|R2|.H0_H0`. The CPU dry run (`FAMILY=xorsign run.sh --cpu-dry-run`) fits each rule's synthetic output to that rule alone, but A with D under `.NaN` and A with B without it.

## Run

December 19, 2026, 18:20 EST, one NVIDIA B300 SXM6 AC (cc 10.3), driver 620.70.10, GPU 1 through the agent board (backfill, shared with one small job), exit 0. ptxas 13.3.73 and 12.9.86, `-O3 -arch=sm_103a`; builds and runs under `ulimit -v 134217728`. The cubins the run built are byte-identical to those audited beforehand.

```sh
for v in 13.3 12.9; do for fam in xorsign nan; do
  FAMILY=$fam CUDA_ROOT=/usr/local/cuda-$v CUDA_VISIBLE_DEVICES=<allocated-B300> OUT=<new-output>/$fam-$v hardware/tests/nan-extremum-half/run.sh
done; done
```

## Files

`outputs/<family>-<ptxas>/` for `xorsign-13.3`, `xorsign-12.9`, `nan-13.3`, `nan-12.9`: `inputs.bin`, `kernel.ptx`, `kernel.sass`, `actual.bin`, `audit.results`, `report.results` (as run), `ptxas.version`, `launch.log`, `run.log`, the empty `host.build` and `ptxas.build`; for `xorsign`, `classify.results`: the saved words refitted with the final classifier, which adds rule D (the run's `report.results` fitted A to C, with the same A, B and C counts). `outputs/sha256.txt` hashes every file under `outputs/`; harness binaries and cubins are left out.

Saved-data recheck, from the repository root, needing only Python 3:

```bash
set -euo pipefail
out=hardware/b300-2026-12-19/T1682/outputs
probe=hardware/tests/nan-extremum-half
for v in 13.3 12.9; do
  timeout 180 python3 -B "$probe/xorsign.py" classify "$out/xorsign-$v/inputs.bin" "$out/xorsign-$v/actual.bin" | cmp - "$out/xorsign-$v/classify.results"
  timeout 180 python3 -B "$probe/xorsign.py" audit "$out/xorsign-$v/kernel.sass" | cmp - "$out/xorsign-$v/audit.results"
  timeout 180 python3 -B "$probe/report.py" classify "$out/nan-$v/inputs.bin" "$out/nan-$v/actual.bin" | cmp - "$out/nan-$v/report.results"
done
```

## Scope

One device type (sm_103a), two ptxas versions, run-time operands only (no folded constants), two-operand forms (`.xorsign` has no three-operand form, S:12413–12414). The NaNs are the probe's twelve per format, the finite values fourteen per format; other payloads and values are unmeasured.
