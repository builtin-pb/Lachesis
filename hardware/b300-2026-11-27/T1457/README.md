# T1457 (mma-nonfinite-repeat, B300) — one result word per tested nonfinite MMA coordinate

Does a single static `tcgen05.mma.cta_group::1.kind::f16` return the same f32 word at each element that a nonfinite operand enters when the operand bits repeat? D37 lets each execution choose that word independently. STOPFOLD1 Q1 proposes using the load's D199-style `openWord` at the operands and output coordinate, so repeated executions of one instruction within a run would agree on equal operands. The probe tests that equality for the 64×64×16 shared/shared shape used by `gluon-blocked-matmul`. [Lachesis design](../../../docs/model/DESIGN.md), [R30 and T493](../../index/numerics-mma.md), [corpus kernel](../../../kernels/in-scope/gluon-blocked-matmul.ptx#L89).

## Run

November 27, 2026, 10:26–10:28 EST, by us, on one NVIDIA B300 SXM6 AC with 148 SMs and CUDA driver API version 13040. HWMMANAN1 at `66961e200` generated the same hand-written `.version 8.8`, `.target sm_103a` PTX for all builds. The toolchains were ptxas 12.9.86 and 13.3.73 with `-O3`, and the driver JIT. SASS came from `/usr/local/cuda-13.3/bin/cuobjdump -sass` on the cubin supplied to the harness or obtained from its JIT link. [Run log](run.log), [probe source](../../tests/mma-nonfinite-repeat/README.md).

```sh
cd "$HOME/hw-mma-nonfinite-1127"
OUT="$HOME/hw-mma-nonfinite-1127/out-run" CUDA_HOME=/usr/local/cuda-13.3 CUDA_VISIBLE_DEVICES=0 PTXAS_LIST="/usr/local/cuda-12.9/bin/ptxas /usr/local/cuda-13.3/bin/ptxas jit" timeout 2400 bash hardware/tests/mma-nonfinite-repeat/run.sh > "$HOME/hw-mma-nonfinite-1127/run.log" 2>&1
```

Each process runs 1,024 launches per row with eight CTAs of 128 threads and two passes at the same MMA instruction per CTA. Each pass reloads C, waits for the Tensor Memory stores, issues and commits the MMA, then waits and reads D as raw words. Each CTA has a private Tensor Memory allocation and uses 117,760 dynamic shared bytes, allowing one resident probe CTA per SM. Every process and row recorded the same eight SM IDs, 0, 1 and 142–147. Every process that ran exited 0. The wrapper exited 1 after the original JIT audit, so only process 0 ran under the JIT. The same command with the corrected probe and a fresh `OUT` runs the default two JIT processes for a comparison at the same scope as the offline builds. Set `PTXAS_LIST=jit` to run just that backend.

## Rows and results

Each format runs with `enable_input_d` clear and set. Each setting has a fixed-input row and a finite calibration row of 4,096 coordinates each. The fixed rows use finite profiles, signed quiet and signaling NaNs with two payloads per sign and class, both infinities, and opposite infinities in the same dot. C contains specials beside both zero and nonzero products. BF16 has both signed product overflow and signed sum overflow with finite inputs. `open` means a nonfinite value entered the modeled dot. The fixed rows' other coordinates are word checks, including the BF16 finite-input overflow controls. All word checks match. [Operand definitions](../../tests/mma-nonfinite-repeat/cases.hpp).

| Fixed row | `enable_input_d` | Open coordinates | Exact word checks | Words at open coordinates, counted by coordinate |
| --- | ---: | ---: | ---: | --- |
| f16 | 0 | 3,840 | 256 | 3,578 `0x7fffffff`, 131 `0x7f800000`, 131 `0xff800000` |
| f16 | 1 | 3,920 | 176 | 3,642 `0x7fffffff`, 139 `0x7f800000`, 139 `0xff800000` |
| bf16 | 0 | 3,840 | 256 | 3,578 `0x7fffffff`, 131 `0x7f800000`, 131 `0xff800000` |
| bf16 | 1 | 3,920 | 176 | 3,642 `0x7fffffff`, 139 `0x7f800000`, 139 `0xff800000` |

Each offline build has 32,768 samples per coordinate across two processes and one word at each of the 15,520 open coordinates, totaling 508,559,360 open observations per build. The one JIT process has 16,384 samples per coordinate, totaling 254,279,680 open observations. Its word sets agree at every coordinate with both offline builds. Each BF16 fixed row includes 96 exact signed-infinity checks from finite inputs, 32 positive and 64 negative. Those are overflow controls for the model's finite arithmetic path.

Each calibration row alternates only A[0,0] between 1 and 2 at successive launches. The exact small-integer sums fit `Numerics.blackwell`'s 25-bit alignment window and f32. Without C, the initial value at `(r, c)` is `64*(r+1) + (c+1) + 11`. Enabling accumulation adds the known finite C. Every one of the five processes reports the predicted +64 at all 64 row-0 coordinates of each calibration row, with no changes elsewhere and no wrong words. This shows the collection can distinguish repeated output words from changed outputs.

The two complete offline runs support the proposed equality for these operands and builds. The JIT evidence has within-process scope. D37 also admits these words. A differing pair at an open coordinate in one CTA or launch would refute the proposed within-run equality. A differing pair only across launches or processes would establish variation at that scope. Other MMA shapes, operand patterns and devices were outside this run.

## SASS and saved-data recheck

Both offline listings originally passed. The original JIT checker rejected the two driver functions `__cuda_sm10x_tcgen05_guardrail_trap_col_being_dealloced_not_returned_by_alloc` and `__cuda_sm10x_tcgen05_guardrail_trap_unallocated_columns_being_dealloced` because it required `probe` to be the only named function. Both guardrails start with `BPT.TRAP`. The corrected checker accepts those trap entries and applies the original instruction checks to `probe` alone. On the saved JIT cubin's SASS it finds the same pattern as the offline builds, with two `STTM.x32` sites, one shared/shared one-CTA `UTCHMMA` with the runtime `UP0` accumulate predicate, an `UTCBAR` commit, and two `LDTM.x32` sites. The original wrapper verdict is preserved. The offline re-audits reproduce the original output, and the corrected JIT audit passes on the one saved process. [Original JIT audit](out-run/jit/process-0.audit), [corrected audit](out-run/jit/process-0.reaudit), [single-process summary](out-run/jit/process-0.summary.txt).

The saved data can be rechecked on CPU from the repository root with Bash. The last comparison removes first-observation provenance and compares the exact word sets for each of the 32,768 row coordinates in all seven tables.

```bash
set -euo pipefail
record=hardware/b300-2026-11-27/T1457
probe=hardware/tests/mma-nonfinite-repeat
raw="$HOME/.lachesis/hwresults/1127/mma/out-run"
for backend in 12.9.86 13.3.73; do
    python3 -I -B "$probe/audit.py" "$record/out-run/$backend/probe.sass" | cmp - "$record/out-run/$backend/probe.audit"
    python3 -I -B "$probe/report.py" /dev/null "$raw/$backend"/process-*.tsv | cmp - "$record/out-run/$backend/summary.txt"
done
python3 -I -B "$probe/audit.py" "$record/out-run/jit/process-0.sass" | cmp - "$record/out-run/jit/process-0.reaudit"
python3 -I -B "$probe/report.py" /dev/null "$raw/jit/process-0.tsv" | cmp - "$record/out-run/jit/process-0.summary.txt"
words() {
    awk 'BEGIN {FS = OFS = "\t"} {gsub(/@[^,]*/, "", $10); print $1, $2, $3, $4, $5, $6, $10}' "$1"
}
for tsv in "$raw"/*/*.tsv; do
    cmp <(words "$raw/12.9.86/elements.tsv") <(words "$tsv")
done
```

## Files

- [Run log](run.log) and `out-run/<backend>/` with the toolchain, generated PTX, SASS, original audits, process logs and summaries.
- [Hashes](sha256.txt) of omitted cubins and per-element TSVs, relative to `<work>/hwresults/1127/mma/`. The TSVs retain the first source of each observed word by process, launch, CTA, pass, SM and Tensor Memory base.
