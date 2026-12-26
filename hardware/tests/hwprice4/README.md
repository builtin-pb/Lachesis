# HWPRICE4: E-reacquire on fa4-clc-causal (bf16), B300

This times `fa4-clc-causal`'s bf16 corpus text with and without E-reacquire, the acquiring FULL wait before each of its six ring refills (the first release's `kernels/index.json`, the entry's `E-reacquire` fix), and three cheaper placements and forms of the same acquire. The motivating observation was that the extra wait might be expensive. Before this, the edit was timed only on c70's builds (T1433: ×1.0545–1.0619 on the one-block stock witness, ×1.00 at its twin; HWPRICE3: ×1.035 and ×0.957 on the paired build), never on this kernel. The harness is EPRICE1's ([`hardware/tests/e-reacquire/`](../e-reacquire/), which produced T1433) generalized to this kernel: launches through CUTLASS launch definitions, and none exists for fa4.

## The texts and the sites

- **E** is `kernels/in-scope/fa4-clc-causal.ptx`, the recaptured bf16 text (RECAPFIX1) with every recorded edit.
- **B** is the same text without E-reacquire only. `price.py prepare` obtains it by reversing that edit's six recorded patches in the stored text; where the corpus capture exists, it also builds the entry with `tools/kernels.py`'s `make`, with and without the edit, and requires the two builds to equal E and the reversal. At base (`8d0177d6c`) they do: E's SHA-256 is `3d8b56cc…5b91cf`, B's `401f2ed5…62ca0e`. `inputs.json` records which route was taken and whether the texts are still these.

| Site (E's line) | FULL | P (the site's EMPTY-wait parity) | EMPTY wait (line) | What is refilled |
| --- | --- | --- | --- | --- |
| 528 | `[%r25+32]` | `%r4824` | `[%r739]` (518) | a K/V stage with the tile's first K block |
| 565 | `[%r3]` | `%r4821` | `[%r761]` (555) | Q stage 0 |
| 603 | `[%r19]` | `%r4821` | `[%r768]` (593) | Q stage 1 |
| 640 | `[%r31+32]` | `%r778` | `[%r777]` (630) | a K/V stage with the tile's first V block |
| 689 | `[%r35+32]` | `%r4824` | `[%r789]` (679) | a K/V stage with K, in the steady loop |
| 734 | `[%r40+32]` | `%r800` | `[%r799]` (724) | a K/V stage with V, in the steady loop |

At each site the load warp's 32 lanes wait EMPTY (the kernel's own inline `try_wait` loop, default `.acquire.cta`), `elect.sync` picks one lane, and that lane runs E-reacquire's block and then `mbarrier.arrive.expect_tx` and the stage's tensor copies.

## The arms

Every arm differs from B in exactly six lines (checked), and each is built with the same `ptxas -O3 -v -arch=sm_103a`. Why placement is worth timing: T1433's archived ptxas 13.3 SASS of c70 (`hardware/b300-2026-11-03/T1433/sass/tool-01/ptx9.0/stock/`) shows E's block lowering to a plain `SYNCS.PHASECHK.TRANS64.TRYWAIT` and branch, with no fence, `MEMBAR` or `CCTL`. But of the 64 instructions it adds, the rest are control flow and bookkeeping around a loop inside the elected lane's branch: `BSSY`/`BSYNC` pairs, `BRA.DIV` with a `WARPSYNC.COLLECTIVE` fallback, `ELECT` again, `YIELD`, and the producer loop's index arithmetic moved from uniform to per-thread instructions. H and W keep the same acquire out of that branch.

| Arm | Text at each site | Model | Reading it relies on |
| --- | --- | --- | --- |
| B | no wait | loads; the fill and the refill race (the edit's reason) | — |
| E | `{ .reg .pred %rq; RQ_n: mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %rq, [FULL], P; @!%rq bra RQ_n; }` in the elected lane, before `expect_tx` | loads (`Front/Mbarrier.lean` `mbarWait`); the edit's own tests | C5, the previous fill's completion edge at the path's start, synchronizing (C2) with the acquiring wait; C1 from the wait to the copy's instruction; C6, the refill's issue edge at its end; C12, one proxy in one CTA (S:7330–7331, S:7226–7244, S:29944–29968, S:7343–7356) |
| H | the same block, label `RQH_n`, at the start of the site's EMPTY wait's `// begin inline asm` line: every lane of the load warp, before the EMPTY wait | loads; its ring form decided (Limits) | E's, with a longer C1 segment (through the EMPTY wait and `elect.sync`) to the elected lane's copies; that lane is one of the 32 that waited. The phase tested is still current or immediately preceding: phase r − 1 was armed by this thread's earlier `expect_tx` and phase r cannot complete before this round's (S:29912–29914); FULL r − 1 completes before the MMA's read and so before EMPTY r − 1, so the hoisted wait never holds the warp past where the EMPTY wait would |
| W | the same block, label `RQW_n`, at the start of the site's `elect.sync` line: every lane of the load warp, right after the EMPTY wait | loads | H's, the C1 segment running through `elect.sync` only. W separates H's two changes: out of the elected lane's branch (W) and also before the EMPTY wait (H) |
| T | E's block with `mbarrier.test_wait` for `mbarrier.try_wait` | loads; its ring form decided (Limits) | E's: `test_wait` and `try_wait` returning True form the same acquire pattern (S:29940–29942). PTX promises a `test_wait` loop no progress (S:29884), so T's liveness rests on D14's object-order premise, as every `test_wait` loop's does in the model |
| X | E's block with `.relaxed.cta` | **refused by name** (D113) | none: `.relaxed` "does not provide any memory ordering semantics" (S:29945–29947). Diagnostic: X against E separates the acquire's price from the probe's |
| XF | X's block plus `fence.acquire.cta;` after the loop | **refused by name** (D113, the relaxed wait) | PTX's acquire pattern "first observing completion of an asynchronous operation … followed by an acquire memory fence" (S:7188–7194), which C2 would read as an unrestricted acquire fence after the end (D77) if D113 were lifted. Diagnostic: the "relaxed wait plus one fence" form asked about |

R, the A/A control, is B's cubin loaded a second time as its own module, so switching to it costs what switching to any other arm's module does.

## The launch

Each shape's launch is upstream's host launch at that shape as far as the kernel reads it (`price.py`'s `param_bytes`): one CTA cluster, 512 threads (`.reqntid`), 232,448 dynamic shared bytes (the corpus witness's), grid (⌈seqlen_q / 256⌉, heads, batch). Parameters: 0 and 1 the lengths; 4 the LSE pointer with head stride seqlen_q (+24) and batch stride heads·seqlen_q (+32), the strides the kernel reads at K:7512–7514; 5–8 rank-4 bf16 tensor maps of Q, K, V and O over (column, row, head, batch), (batch, row, head, column) contiguous, box 64×128×1×1, 128-byte swizzle, zero fill, as the corpus witness has them (L2 promotion 128 B is this harness's choice; the witness records none); 9 the scale 0.125·log₂e, which the kernel applies before `ex2` and in its natural-log LSE (K:7519–7521); and the scheduler's eight words, `SingleTileLPTScheduler.Params.create` at upstream `b038b497`, with `lpt_global` as `select_lpt_global` sets it (at most 2.25 tiles per SM). Every other parameter is zero: `prepare` checks that the kernel loads exactly the 22 (parameter, offset) words above and takes the four maps by address. It also checks that the encoder gives the corpus witness's scheduler words at its launch (q = kv = 512, grid 2) and, at each shape, decodes every tile index as the kernel does (K:249–283) into a distinct (block, head, batch).

| Shape | batch, heads, seqlen_q, seqlen_k | grid | `lpt_global`, section | launches per timed batch |
| --- | --- | --- | --- | --- |
| `release` | 1, 1, 512, 768 (the release target's compiled shape) | 2×1×1 | yes, 1 | 128 |
| `lpt` | 1, 8, 8192, 8192 | 32×8×1 (256 tiles, 1.7 per SM) | yes, 8 | 16 |
| `large` | 4, 32, 8192, 8192 (the shape whose text was found byte-identical) | 32×32×4 (4,096 tiles) | no, 8 (the largest power of two of heads whose K and V, 4 MiB each, fit upstream's 50 MB L2 budget: 32 MiB) | 4 |

Inputs are deterministic bf16: each (batch, head) has its own mean for Q, K and V plus noise in [−0.5, 0.5), so a misplaced head or batch moves every output row. Outside timing, each arm runs once into poisoned O and LSE: B's output must leave no NaN and match a double-precision causal reference (bottom-right diagonal, as the load warp's bound adds seqlen_k − seqlen_q, K:497) on up to 30 sampled rows within 0.02 + 2% for O and 0.02 + 0.1% for the LSE; every other arm's O and LSE must equal B's bit for bit. All arms, B included, are checked again after timing. `checks.txt` names each arm before its launch (so a hang the host watchdog stops is located) and has the results; a failure is reported, not fatal (exit 4 for a differing arm, 5 for a failed reference). The text at base has not run on hardware before: a hang in B points at the launch or an edit other than E-reacquire, one in E alone at E-reacquire.

## Timing and statistics

A sample is CUDA-event time per launch over a CUDA graph of the shape's launches. A round times each of E, R, H, W, T, X and XF once beside its own B batch: the seven rotate by one place every two rounds and are taken in pairs, X B B Y on even rounds and Y B B X on odd ones (EPRICE1's order; the odd one out X B, then B X), so each arm is as often first beside its B (that B following a module switch) as last (that B following a B), and a drift or a module switch weighs on all alike, the A/A arm R included. Untimed rounds in the same order run for at least a second first. `ROUNDS` (default 128) rounds follow. Per arm and shape, `summary.md` gives B's and the arm's median µs, the paired ratio's mean with its 95% t interval, its standard deviation, median with an order-statistic 95% interval, 10th–90th percentiles and lag-1 autocorrelation (near 0 if rounds are independent); "resolves 1%" when the mean's interval is at most ±0.5%; "free within 1%" when its upper end is at most 1.01 and A/A's interval lies within [0.99, 1.01]; "cost beyond A/A" when its lower end lies above A/A's upper end; each arm's round-by-round ratio over R's, the price net of what a module switch alone gives; and for H, W, T, X and XF the round-by-round ratio over E's (below 1: cheaper than E). At `release` a launch takes microseconds, so the gaps between a graph's launches are part of each sample and dilute a kernel's own ratio toward 1; `lpt` and `large` are not affected this way. 7 arms × 3 shapes × 2 ptxas give 42 intervals at 95%: about two may miss by chance, so read a lone marginal interval with that in mind. `nvidia-smi` samples SM clock, power and clock-event reasons every 500 ms while each bench runs.

## SASS

For each ptxas, `tool-NN/<arm>.sass` is the full listing. `tool-NN/sites-<arm>.txt` gives, for every arm and B, a window of 24 instructions before and 4 after each arrive that carries a transaction count in a register (`SYNCS.ARRIVE.TRANS64`, not the `.RED` expect_tx-only forms): the six refill sites and the launch-control request, side by side between arms, whatever the whole-listing diff merges. `tool-NN/sass-diff-<arm>.txt` is the arm against B, aligned by opcode with modifiers, each changed hunk with four instructions of context. `summary.md` lists each arm's instructions, registers and spill bytes (ptxas `-v`; `.maxnreg 128` binds), its uniform-datapath instruction count and `R2UR` count against B's (where the producer loop's bookkeeping runs), its full opcode delta and any fence-like opcode added (`MEMBAR`, `FENCE`, `CCTL`, `ERRBAR`). Together they say whether the acquiring loop lowers to a plain `SYNCS.PHASECHK` check and branch, and what else around it changes.

## Run

From this directory, in a checkout of the repository (`price.py prepare` reads `kernels/in-scope/`, `tools/kernels.py` and `Lachesis/Tools/Corpus/specs/inscope-witnesses.json`), on Linux, Bash 4.4+, Python 3.9+, GNU coreutils, a C++17 compiler, CUDA 13.3 and 12.9 installations (`/usr/local/cuda-13.3`, `/usr/local/cuda-12.9`, or `CUDA_PREFIX`/`CUDA_ROOTS`):

```sh
# Preflight, no GPU: prepares the arms, assembles them with both ptxas, disassembles, builds the host runner.
ASSEMBLE_ONLY=1 CUDA_HOME=/usr/local/cuda-13.3 OUT=/tmp/hwprice4-preflight bash go.sh
# The run, on an idle B300:
CUDA_VISIBLE_DEVICES=<gpu> CUDA_HOME=/usr/local/cuda-13.3 bash go.sh
```

Options: `RELEASES` (default `13.3 12.9`; the first ptxas reporting each release is used), `SHAPES` (default `release lpt large`), `ROUNDS` (128, even, 32–1024), `KILL` (600 s per bench), `OUT` (a new directory; by default `out.XXXXXXXX` here). The script refuses to time while `nvidia-smi` lists a compute process on the GPU and checks again before each bench. Everything goes under the run directory: `inputs.json`, the arms' PTX, `witness.hpp`, `tool-NN/` (builds, SASS and diffs; `run-<shape>/` with `timing.csv`, `timing.log`, `checks.txt`, `gpu.txt`, `gpu-samples.csv`), `summary.md`, `result.json` and `sha256.txt`. Expected time: about 2 minutes of builds (14 assemblies of a 7,600-line kernel, seven at a time) and under a minute of GPU time per ptxas, about 5 minutes in all.

**Acceptance.** Preflight: both ptxas releases build all seven arms (`tool-NN: ptxas …, builds ok, all 7 arms`; a tool is timed if B and E build, with whichever other arms built) and the host runner builds (`host runner: ok`). Run: for each ptxas and shape, `timing.status` is `ok`; `checks.txt` shows B's reference passing and every arm identical to B before and after timing; the SM clock is steady with no clock-event reason in the samples; A/A's mean interval lies within [0.99, 1.01]; and E's interval is resolved to ±0.5%. E's price at a shape is its mean ratio over R with that interval; a variant is cheaper than E where its "over E" interval lies below 1.

## Limits

One B300, one driver, cubins only (no JIT). The launch is reconstructed from upstream's code, not captured from a live upstream run; the reference check guards the layout and scheduler words but not upstream's L2 promotion or any parameter the kernel does not read. model checks are not in this directory (its final report has them): the model's front end, at `8d0177d6c`, loads B, E, H, W and T at the corpus witness launch and refuses X and XF by name (`.relaxed`, D113); and on `Lachesis.Tests.Reacquire`'s one-stage rings, H's and T's forms end clean with the fill causing the refill, while the same wait after the refill's issue races. Nothing is decided on the full kernel for any arm, E included. The release shape is two CTAs, so its time is mostly one tile's latency; `lpt` and `large` are the throughput cases.
