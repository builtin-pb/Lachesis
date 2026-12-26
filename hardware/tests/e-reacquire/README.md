# E-reacquire on one-block c70

This prices the A/B refill fix from `chk-c70land` finding 3 (`Lachesis/reviews/rewrite/chk-c70land.md` at `8003b10e6`, issue #1 comment `7089936409`). It does not price the change from two CTAs to one, or the misplaced C-load waits. The earlier paired-c70 timing (`HWPRICE3`) and one-block timing without reacquire (`HWC70ONE2`) do not price this edit.

## What changes

`hardware/tests/c70one/go.sh:73` matched plain `mbarrier.expect_tx`, not `mbarrier.arrive.expect_tx`. It put `RQ_C70_*` in Warp 3's C-load ring **after** the TMA copy issues, before `expect_tx`. The review's reduced C-ring witness ends without those waits; its A/B witness races without a reacquire before the refill. The corpus note in `kernels/in-scope/index.json:13123` calls the 16 C-load sites refills and the older c70one README says six. Neither is the number of static A/B sites: there are two in each kernel, with six A/B stages in stock and two in the twin.

The baseline for both kernels drops just the misplaced inline blocks, leaving each `expect_tx` unchanged. The edited arm starts from that same baseline and adds this block immediately before Warp 2's elected producer's `mbarrier.arrive.expect_tx.shared::cta.b64` (thus before either TMA copy is issued). No existing instruction, arrival count, byte count, target, or launch size changes.

```ptx
{ .reg .pred %rq; RQ_AB_N:
  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %rq, [FULL], P;
  @!%rq bra RQ_AB_N; }
```

`FULL` is that refill's barrier, and `P` is the parity of the corresponding EMPTY wait: it is 1 on first use (a fresh word passes parity 1, T772/D30) and names the previous FULL phase on reuse (`Lachesis/DESIGN.md` §5). The lane that makes the arrival also issues the TMA copies because `elect.sync` with the same mask elects deterministically (`reference/ptx-isa-9.4.txt:28680`). There is no skip-first-use branch. In the generated PTX the block stays on the `arrive.expect_tx` line.

| Input (corpus-normalized PTX) | `arrive.expect_tx`: `FULL`, `P` | Misplaced C sites removed from both arms |
| --- | --- | --- |
| `kernels/in-scope/c70-blackwell-gemm.ptx` | 739: `%r606`, `%r2536`; 839: `%r648`, `%r2536` | 1985, 2036, 2087, 2138, 2187, 2235, 2283, 2331, 2379, 2427, 2475, 2523, 2571, 2619, 2667, 2715 |
| `hardware/tests/minitwins/edited/c70-blackwell-gemm.ptx` | 655: `%r521`, `%r1315`; 757: `%r565`, `%r1315` | 1809, 1868 |

In the source artifacts in `hardware/tests/c70one/out/`, the A/B sites are 758 and 858 in `c70-oneblock.ptx`, and 674 and 776 in `c70-minitwin.ptx`. The 16 stock C sites in the index are numbered against `c70-oneblock.ptx` (each 15 lines later than in the table); the two C sites in `c70-minitwin.ptx` are 1824 and 1883. `inputs.json` records the actual sites and input hashes for the run; the preparer rejects a changed census rather than pricing a different edit.

## Run

From this directory on Linux, with an exclusive B300 (148 visible SMs), Python 3.9+, Bash 4.4+, GNU coreutils, a C++17 compiler, and local CUDA installations:

```sh
CUDA_VISIBLE_DEVICES=0 CUDA_HOME=/usr/local/cuda-13.3 bash go.sh
```

The script tries every distinct ptxas executable reporting release 12.9 or 13.x found under `/usr/local/cuda`, `/usr/local/cuda-12.9`, `/usr/local/cuda-13.*`, `CUDA_HOME`, colon-separated `CUDA_ROOTS`, or any directory on `PATH`. `CUDA_PREFIX` replaces `/usr/local/cuda-`; `CUOBJDUMP` overrides disassembly, otherwise the matching tool is preferred with a local tool as fallback. `CUDA_HOME` selects the host headers and driver stub, not the measured assembler. `OUT` must be a new directory with an existing parent; by default the script creates `out.XXXXXXXX` here. No network, CUDA JIT, downloads, or output outside that run directory. The script refuses to run unless `CUDA_VISIBLE_DEVICES` names the GPU to time on, and while `nvidia-smi` lists any compute process on it, checking again before each timing run and leaving that pair untimed if one appeared; `ASSEMBLE_ONLY=1` skips all GPU work and needs neither. It numbers devices in PCI bus order (`CUDA_DEVICE_ORDER=PCI_BUS_ID`, as `nvidia-smi` does) and addresses `nvidia-smi` by the GPU's bus ID.

Both arms use the same `ptxas -O3 -v -arch=sm_103a` flags. A 12.9 refusal of `.version 9.0` in both arms is logged before retrying with only the common header changed to `.version 8.8`. That result is labeled separately, not reported as a build of the 9.0 input. Other build, dump, or timing failures are reported; no failed pair contributes a price.

## Read the result

- `tool-*/ptx*/*/` contains cubins, `cuobjdump -sass` listings, build logs, and raw `timing.csv`. `summary.md` and `result.json` give instruction and opcode counts, registers, encoded stall histograms and sums, and edited-minus-baseline deltas. The encoded stall sum counts the four-bit control field (`high_word[44:41]`) once per static instruction, including NOPs and padding. It is not dynamic stalls, taken-path cycles, or time in the retry loop.
- The runner loads the disassembled cubins, encodes each witness's tensor maps with live device addresses, and keeps its scalar parameter bytes. Stock (`inscope-witnesses.json:9882`) is M/N/K `1280/256/576`, grid `10×2×1`, `214016` B dynamic shared memory; the 9 K-tiles force an A/B wrap. Twin (`twin-specs.json:165`) is `256/96/64`, grid `2×6×1`, `50176` B; it skips the second static A/B site, and a wrap requires one CTA to get a third tile through cancellation. No wrap is assumed for the twin. Both launches use 256 threads, cluster `1×1×1`, alpha 0 and beta 1; the twin's prose saying beta 0 disagrees with its parameter bytes. Poisoning D and checking `D=C` outside timing catches missing or incorrect stores, but with alpha 0 cannot validate the A/B math or prove safety.
- The A/A noise control times the baseline cubin against itself loaded a second time as its own module (R), so that switching to it costs what switching to the edited module (E) does. A round times four batches, E B B R on even rounds and R B B E on odd ones; E/B divides E by its adjacent baseline batch, and A/A divides R by its. Over two rounds each arm comes first in its pair once and last once, and follows its own module once and another once; E and R trade places, so a cost of switching modules or a steady drift weighs on A/A as on E/B, and the screen below sees it. Untimed rounds in the same order warm the GPU for at least a second first (`warmup_rounds=` in `timing.log`). Each sample is CUDA-event time per launch in a serial 32-launch graph, so host submission gaps are not timed. `ROUNDS` defaults to 32 (even, from 32 to 512); `BATCH` defaults to 32. Keep the GPU idle apart from the runner. `gpu.txt` logs the timed GPU's SM and memory clocks and the compute processes on it before and after each timing run, and `timing.log` gives the PCI bus ID of the device the bench opened, to match. While the bench runs, `gpu-samples.csv` samples the GPU's SM and memory clocks, temperature, power and active clock-event (throttle) reasons every 500 ms; `timing.log` gives the timed rounds' span (`timed_from=`, `timed_to=`, seconds since the epoch), and `summary.md` reports the lowest and highest SM clock and every nonzero clock-event reason in the samples covering them: the last one at or before their start and every later one up to their end, since the timed rounds may be shorter than one interval. Retain the tool versions, device log, samples, `gpu.txt`, `gpu-samples.csv` and `sha256.txt`.
- **Free at a witness:** identical instruction encodings and no resource change give a static no-change result; otherwise report the static cost even if it is hidden at this launch. A run passes the 1% screen if both arms finish and pass output checks, the upper end of the paired median E/B interval is at most 1.01, and both the A/A median interval and its empirical 10th–90th percentile range lie within `[0.99, 1.01]`. A median near 1 alone would miss noisy A/A pairs. The order-statistic intervals target 95% coverage under independent rounds; confirm a passing screen in a separate run before calling the edit free of measurable runtime cost, and do not interpret runs with visible drift or serial dependence as independent. A noisy or missing result is inconclusive. The twin's result does not price a forced wrap, and neither launch establishes a price on larger launches.
