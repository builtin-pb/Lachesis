# T1554 (B300) — FA4's one-CTA kernel on inputs built against its proved output bound (then the column bound `epsO·M + 2⁻²⁵`), term by term: none over; at outputs of normal size O reaches 0.647 of it where |attnO| ≈ M and 0.484 at 131,072 keys, and a 2⁻²⁵-sized output 0.997; LSE 0.744, 0.586 and 0.581; every word as predicted; against the later `errorO`, O's 0.649, 0.606 and 0.9985

**Question.** T1552 found the worst O error at 0.337 of the proved bound and the worst LSE error at 0.284, on random and real inputs. The bound as proved when this test ran (`Lachesis/Proofs/FA4/Output/Statement.lean` of the first release; since sharpened to `errorO`, which implies it, [below](#against-erroro-cpu-recheck-december-14)): each O element within `epsO·M + 2⁻²⁵` of exact attention, `epsO = 3·2⁻¹¹ + (2⌈n/128⌉ + κ)·2⁻¹⁷`; each LSE element within `epsL + |attnL|/2²²`, `epsL = 2⁻¹³ + ⌈n/128⌉·2⁻¹⁹ + κ·2⁻¹⁸`; n the key count, B = ⌈n/128⌉ its key blocks, κ the row budget (the row's largest scaled score size), M the column's largest |v|. For each term: what input makes the kernel's error use it as fully as it can, how much of it does the kernel then use, and how much could any input use?

**Result.** **No element exceeded its bound**, and **every word the kernel wrote equals the word a CPU simulation of its arithmetic predicted before the run**: 409,600 O and 3,200 LSE words over nine constructions (0 violations, 0 undecided, 0 unwritten under T1552's comparator). Each term was attacked by its own construction, the others kept small.

At outputs of normal size, O reaches 0.647 of its bound where |attnO| ≈ M, using 0.662 of the floor term 3·2⁻¹¹·M, of which at most 2/3 is attainable (argued below, a sketch). For the length term it reaches 0.484 at 131,072 keys, 0.506 of 2B·2⁻¹⁷·M before the final rounding, of an estimated ceiling of about 0.6. The highest O ratio, 0.997, is at an output of size 2⁻²⁵: attnO = 2⁻²⁵ is a tie on the `.f16` subnormal grid and rounds to 0, using the absolute term 2⁻²⁵ in full, where the rest of the bound is 0.3% of it. For LSE the κ term reaches 0.744, the floor 0.586 and the length term 0.581.

| term | allowance | construction | n | κ | used of the term | err/bound | most any input can use (argument below) |
|---|---|---|---|---|---|---|---|
| O, floor | 3·2⁻¹¹·M | `floor` | 129 | 0.50 | **0.662** | 0.647 | 2/3 |
| O, length | 2B·2⁻¹⁷·M | `len`, head 3 | 8,192 | 12.97 | 0.528 before the final rounding | 0.327 | about 0.6 (estimate) |
| | | | 32,768 | 12.97 | 0.527 | 0.457 | |
| | | | 131,072 | 12.97 | **0.506** (0.533 with it) | **0.484** | |
| | | | 2²⁰ | 15.29 | 0.432 | 0.429 | |
| O, scores | κ·2⁻¹⁷·M | `okappa` | 2 | 522.3 | **0.376** | 0.274 | 0.376: attained |
| O, absolute (subnormal output) | 2⁻²⁵ | `abs` | 2 | 0 | **1.000** | **0.997** | 1: attained |
| LSE, floor | 2⁻¹³ | `lfloor` | 129 | 5.06 | **0.704** | 0.586 | about 0.72 |
| LSE, scores | κ·2⁻¹⁸ | `lkappa` | 1 | 522.3 | **0.822** | **0.744** | 0.818 (151 units) plus the final roundings: attained |
| LSE, length | B·2⁻¹⁹ | `len`, head 2 | 8,192 | 15.26 | 0.641 of 2⁻¹³ + B·2⁻¹⁹ | 0.512 | 19/32 = 0.594 |
| | | | 32,768 | 15.26 | 0.613 | 0.557 | |
| | | | 131,072 | 15.26 | 0.596 | 0.579 | |
| | | | 2²⁰ | 15.26 | **0.588** of B·2⁻¹⁹ | **0.581** | |
| LSE, relative | \|attnL\|/2²² | none | | | | | cannot dominate: at most 0.044 of κ·2⁻¹⁸, plus 3.3·10⁻⁶ |

"Used of the term" is the error over that term's allowance, at the element with the largest err/bound. For O it is err/M over the term's coefficient. "Before the final rounding" uses the simulator's f32 value y, the value the kernel converts to `.f16`, against attnO. It leaves out the conversion, which is the floor term's.

So the bound is not loose by more than small factors, and the gap is term by term:
- **About 1.5×:** O's floor (0.662 of the term, 2/3 at most) and LSE's floor (0.704, about 0.72 at most).
- **About 2×:** O's length term (0.506, about 0.6 at most by our estimate).
- **Attained, or the most D15's arithmetic allows:** LSE's κ term (0.822) and length term (0.588 of at most 0.594), O's κ term (0.376, because the proof counts the weights' κ error twice for O), and the absolute term (1.000, at a subnormal output).

Status: HW+ (the bound held at every element measured; a measurement, not a proof; each attainment figure is the measured word) · B · ptxas 13.3.73.

## What each gap means

Allowances inside the proof are cited from `Lachesis/Proofs/FA4/Output/` of the first release: `Row/Finish.lean` (`Totals`, `finishO`, `finishL`), `Row/Induction.lean` (`Steps`) and `ScoreError.lean`.

- **O, absolute (attained, at a subnormal output).** With Q = 0 and V = (2e+1)·2⁻²⁴ in column e at one key and 0 at the other, attnO = (2e+1)·2⁻²⁵ is an exact tie of the `.f16` grid. Every step before the conversion is exact, and the conversion rounds the tie to even: err = 2⁻²⁵ exactly. At e = 0, M = 2⁻²⁴, so the rest of the bound, epsO·M, is 0.3% of it.
- **O, floor (2/3 at most; the third third is slack when |attnO| ≈ M).**
  - The kernel's error is at most P's `.f16` rounding plus the final conversion. P's rounding is at most 2⁻¹¹ relative in every weight, so at most 2⁻¹¹·M after normalization. The conversion is half a step of y, at most 2⁻¹¹·|attnO| ≤ 2⁻¹¹·M.
  - With every v of a column equal, attnO = M whatever the weights, so the weights' other errors (the emulated `ex2`, the scores) cancel.
  - Here every one of the 128 weights of block 0 sits just past a midpoint 2(1+2⁻¹¹) of the `.f16` grid, against a reference weight of 1. y is off by 0.994·2⁻¹¹ relative (the reference dilutes it by 1/257), and the conversion adds a half step: one full step, 2⁻¹⁰.
  - Letting v differ admits the weights' errors (0.000106 relative per weight, `Row/Weight.lean`, charged in the numerator and again in l). P's rounding then scales with Σp|v|/l, which mixed signs can keep at M, but the conversion's half step scales with |attnO| < M: a net loss, since the conversion's 2⁻¹¹ exceeds twice the `ex2` error. The statement's third 2⁻¹¹ pays the weights' errors, the conversion's allowance on |y| ≤ 1.15·M (`before_half`) and smaller terms. None of them costs anything where |attnO| = M.
- **O, length (about half attained; at most about 0.6 by our accounting).**
  - Head 3's per-block loss, in 2⁻²⁴·M, at 131,072 keys:
    - P's `.f16` floor: every tiny weight sits just below (7 + ½)·2⁻²⁴, so it loses 2⁻²⁵·v to the round-down: 58.
    - D15's truncation: each product p·v is 14.998 window units of 2⁻²⁵ and loses 0.998: 60.
    - The RZ into `.f32`: in each MMA three keys carry V = 1170/2048 instead of M, making the truncated sum 3 (mod 4), so the RZ drops 3 more units: 11.
    - The row sum: the 16 chain-0-low weights each round l up by 2⁻²⁵: 8.
    - The tiny weights' own share of l (1.059) dilutes the total, 137, to about 129.
  - That 129 is 0.506 of the statement's 2·2⁻¹⁷ = 256/2²⁴ per block (the measured y gives 0.5055·256 = 129.4).
  - The proof needs less than the statement gives. Its per-block terms (`Row/Accumulate.lean`, `Acc`) are 90/2²⁴ relative for the PV MMAs with rescaling (80 of it `Steps.pv`), 70/2²⁴·M absolute (64 of it P's `.f16` floor, `Row/Block.lean`) and 22/2²⁴ for l: about 182/2²⁴, raised by normalization to 0.000013 (`estimate`) and rounded up to 2⁻¹⁶.
  - What no input can use:
    - truncation loses under one window unit per product, while the proof pays 1.4;
    - the floor loses at most 2⁻²⁵·|v| ≤ 2⁻²⁵·M per key;
    - the RZ loses at most 3 units per 16 keys;
    - l rounds up at 19 points per block, each at most half an ulp.
  - Summed, that is about 2.5·2⁻²⁵·M per key against the statement's 4, less the tiny weights' share of l. At 2²⁰ keys that share grows (l = 1.09 with p = 2⁻²⁴, 1.47 with 7·2⁻²⁴), hence the drop to 0.432.
  - Head 1, the construction the first check reviewed (p = 2⁻²⁴, V = 1 + 511·2⁻¹⁰, no RZ arrangement), reached O 0.277, 0.375, 0.420 and 0.405 at the four lengths (check.cpp on heads 0–2 alone; their measured words equal those predicted words).
  - At 8,192 keys the floor term is 1.5 times the length term. That construction's worst word uses the final conversion too (0.852 of the length term counted with it), but the floor term in the bound keeps err/bound at 0.327.
- **O, scores (attained for D15's arithmetic; a factor 2.7 below the statement).**
  - A score's D15 error depends on how its products truncate within the window set by its leading term. With one product 64·64 = 2¹² (window unit 2⁻¹³) and every other product just under one unit, the kernel's score loses:
    - 14 products just under one unit in the first MMA and 15 in each later one, all truncated away;
    - in every MMA one product of 3.998 units, truncated to 3, which the RZ then drops.
  - That is 150.9 units in all, of at most 151: an MMA truncates under one unit from each of its 15 or 16 small products and the RZ drops at most 3 more, so under 18 + 7·19.
  - Negative tiny products gain instead (truncation toward zero), at most 127 units (15 + 7·16), since RZ cannot add.
  - Two keys with equal kernel scores 4096, one +150.9 units off and one −126.9, with V = +M and −M, give kernel O = 0 against attnO = M·tanh(ln2·c·277.8·2⁻¹⁴).
  - What separates this from the statement:
    - the proof allows 160 units (80 single-precision units times the size, `ScoreError.lean`);
    - for O it charges the weights' κ error twice, once in the numerator and once in l (0.0000035·κ each, `Totals.he` and `discrepancy`, giving 0.0000075·κ), while a weighted mean of +M and −M moves by tanh of half the spread of log-weight errors.
  - More keys do not help: the largest move of any weighted mean is the same split into two groups.
- **LSE, floor (0.70; about 0.72 at most).**
  - l's relative error passes to LSE one for one. The emulated `ex2`'s largest relative error over every f32 x in [7, 8) (every fraction at that binade's resolution) is 8.7687·10⁻⁵ at x = 7.10055685: 98.5% of the proof's 0.000089 (`Cubic/Horner.lean`).
  - The 16 emulated columns of block 0 sit there, against a reference weight 1. Block 0's 112 hardware columns, at score −32, carry 1.2% of l at no error. Predicted, not run (hardware lanes modelled): at score −39.6, the lowest κ = 5.06 allows, the construction reaches 0.716 of 2⁻¹³ (0.596 of the bound); trading κ against that share, at best 0.600 of the bound (κ = 4.08).
  - The rest of 2⁻¹³ pays the hardware `ex2` lanes, the exponent's rounding, `lg2.approx` and the final roundings (`finishL`).
- **LSE, scores (attained).** The `okappa` key alone, and its negative. LSE is off by ln2·c·150.9·2⁻¹³ (0.817 of κ·2⁻¹⁸; the 151 units D15 allows at most would give 0.818) plus the final FMA's and multiply's roundings at |LSE| = 362. Against the statement, the proof allows 160 units, and the statement rounds 1.02·3.5·10⁻⁶ up to 2⁻¹⁸.
- **LSE, length (attained within 2%).**
  - l is rounded at 19 points per block: the 16 chain-0-low adds into l, then (c0 + c1), + (c2 + c3), and lo + hi. Each errs at most half an ulp, which is 2⁻²⁴·l when l is just above a power of two.
  - Head 2 puts l at 2,060, just above 2¹¹. It does so with block B − 2's emulated columns at the `ex2`'s worst point, which also uses the floor term. Every other key is sized to the lane it lands in, so that every one of the 19 roundings goes up by just under half an ulp: 19·2⁻²⁴ relative per block, 0.594 of 2⁻¹⁹.
  - At 2²⁰ keys the 0.588 includes the floor term's share (block B − 2 at the `ex2`'s worst point), at most about 0.7·2⁻¹³/2⁻⁶ = 0.0055 of B·2⁻¹⁹; the length term alone uses 0.582–0.588 of the 0.594 attainable.
  - The proof allows 21/2²⁴ per block for the sum (`Steps.sum`) and 22/2²⁴ for l (`Totals.hl`). With the log's factor 1.02 that is 0.0000014 per block (`finishL`), which the statement rounds up to 2⁻¹⁹. A rescale block rounds one more value, its seed l·factor ≤ 2⁻⁸·l, so it cannot add a 20th rounding at l's magnitude block after block.
- **LSE, relative (not constructed).** |attnL| ≤ ln2·κ + ln n, so |attnL|/2²² ≤ 0.044·κ·2⁻¹⁸ + 3.3·10⁻⁶: always below the κ and floor terms.
- **Cross-effects.**
  - `floor`'s κ = 0.50 and B = 2 add 2.3% to its epsO.
  - `lfloor`'s κ = 5.06 adds 15.8% of 2⁻¹³ (the hardware columns' scores keep it there).
  - The `len` heads' tiny keys need scores near −100 to sit 21–25 below the reference (score 64), which gives κ ≈ 13–17. Head 3's κ = 12.97 is 10% of the O length term at 8,192 keys and 0.6% at 131,072.
  - `lkappa`'s |attnL|/2²² and 2⁻¹³ add 10% to κ·2⁻¹⁸.

## The constructions

Generator `hardware/tests/fa4-adv/construct.cpp`, all in T1552's input layout (q.u16, k.u16, v.u16, meta.txt). Every construction has sq = 128 rows with the same q in each head (one CTA tile). Each head is a variant. Keys are placed bit for bit by searching f16 values of k = (a, b, d) against q = (1, 1, 1, 0, …) under D15, so that x = fma(s, c, −RN(c·m)) gives the exact weight wanted. Kernel facts used, from `kernels/in-scope/fa4-1cta.ptx`:
- key blocks are visited last to first (`Steps`: 128·(keys − 1 − z));
- the lazy rescale keeps the old maximum while RN(c·RN(m_old − m_new)) ≥ −8 (K:3248–3256), so a later block's weights may reach 2⁸;
- `ex2` is FMA-emulated on columns 44–47, 60–63, 76–79 and 92–95 of every block (both softmax paths, `fa4-adv/lanes.py`) and `ex2.approx.ftz` elsewhere;
- the row sum is eight lane chains (chain ch takes column pairs ch, ch + 4, …; chain 0's low lane is seeded with l), joined ((c0 + c1) + (c2 + c3)) then lo + hi (K:2903–3029, K:3934–4065).

- `abs` (n = 2, one head): Q = 0; V column e is (2e+1)·2⁻²⁴ at key 0 and 0 at key 1.
- `floor` (n = 129, heads 0 and 1): key 128 is the reference, visited first, alone, score −3.92 (κ split evenly at 0.50).
  - All 128 keys of block 0 sit at x = 1 + log2(1 + 2⁻¹¹), whose weight 2(1 + 2⁻¹¹) is the `.f16` midpoint. Head 0 is just above it, head 1 just below.
  - The emulated lanes are placed by the simulator, the hardware lanes 2⁻²¹ clear of the midpoint. The probe confirmed the hardware lanes' sides: 0x40001005 and 0x40000ffb against the midpoint 0x40001000.
  - V column e is 1 + (e+1)·2⁻¹⁰ at every key.
  - Binades x ≈ 1, 2, 3, 4 and 7 predicted 0.6470, 0.6466, 0.6462, 0.6446 and 0.6397, with the hardware lanes modelled. The first check's version (x ≈ 7, hardware columns at a lower score) predicted 0.6296.
- `len` (n = 8,192, 32,768, 131,072, 2²⁰; four heads): key n − 1, visited first, is the reference (score 64, weight 1). Its V is M − e·2⁻¹⁰ in column e, which moves attnO against the grid so that some column's final rounding errs the same way.
  - Head 0: every other weight at most 2⁻²⁵, so p = 0. Each loses its whole weight from O.
  - Head 1: weights just below 1.5·2⁻²⁴, so p = 2⁻²⁴, with V = 1 + 511·2⁻¹⁰. The chain-0-low columns sit at 1.066·2⁻²⁴.
  - Head 2, for LSE (V = 0): as described above.
  - Head 3: weights just below (k + ½)·2⁻²⁴, V = 1 + j·2⁻¹⁰ with k·j ≡ 511 (mod 512), and three (k = 7, j = 73) or one (k = 1, j = 511) keys per MMA at V = W (1170/2048 or 2047/2048) for the RZ.
  - k = 7 at 8,192 to 131,072 keys, k = 1 at 2²⁰. At 131,072 keys, k = 1 predicted 0.443 against k = 7's 0.484. At 2²⁰, k = 7 stayed below head 1's 0.405 against k = 1's 0.429.
- `okappa` (n = 2, two identical heads): q = (64, 1, …, 1).
  - Key 0 is (64, t, …, t) with t = 2047·2⁻²⁴, and 2047·2⁻²² at every sixteenth position.
  - Key 1 is (64, −t, …, −t).
  - V is +M at key 0 and −M at key 1, with M = 2^(⌊e/32⌋−1)·(1 + (e mod 32)/32) in column e.
- `lfloor` (n = 129): key 128 is the reference (score −16). Block 0's emulated columns sit at the `ex2`'s worst point x = 7.10055685, its hardware columns at score −32. V = 0.
- `lkappa` (n = 1): `okappa`'s key 0 in head 0, its negative in head 1. V = 0.

Every input is finite `.f16`, |V| ≤ 7.875, 1 ≤ sk ≤ 2²⁰ and κ ≤ 522.3 (`Values`, and κ ≤ 2¹⁰ for the claim); `check.cpp` re-checks `Values` from the dumps.

## The simulator

`hardware/tests/fa4-adv/fa4sim.hpp` simulates one row of the kernel's arithmetic as the proof describes it:
- D15 for both MMAs (`Model/Numerics.lean`: F = 25, one 16-product chunk per instruction, C first, the window from the largest raw exponent with subnormal halves at −14, floor −133, products truncated toward zero, the exact sum rounded toward zero into `.f32`, +0 for zero);
- IEEE RN FMAs, adds and multiplies, and the FMA-emulated `ex2` (K:2428ff);
- `ex2.approx`, `rcp.approx` and `lg2.approx` from a table of values measured on this B300 (`probe.cu`), so the predictions use no model of them (`approx_model_calls=0`);
- the lazy rescale and correction, the row sum's chains, and the epilogue y = RN(o·rcp.approx(l)), cvt.rn.f16, LSE = RN(RN(fma(c, m, lg2.approx(l)))·ln2) (K:4681ff, K:5440–5442).

Cross-check against T1552's dumped kernel words: 10 configurations × 256 rows, 327,680 O and 2,560 LSE words, every one equal ([outputs/xcheck.txt](outputs/xcheck.txt)). The configurations were dominant at 1,000 and 8,192 keys, large at 1,000, qlarge at 384 (T1552's worst O configuration) and 8,192, subnorm at 128, outlier at 1,024 and 8,192, and gauss at 128 and 1,000. Those rows take every path the constructions use:
- 942 rescales;
- 2.4M f16-subnormal p;
- 0.86M weights rounding to p = 0;
- f32-subnormal and zero weights;
- f16-subnormal outputs.

The first cross-check's reported rows (gauss, 1,000 keys) took no rescale and no subnormal p, and the first helper raised that as must-fix. On the configurations that do, modelling `ex2`, `rcp` and `lg2` as correctly rounded had left a few words different: one weight flipping its `.f16` rounding moves a small output by many ulps. With measured values none differ.

A fresh helper checked the simulator, the constructions and the per-term arguments against the proof before the GPU run, and a second checked the two constructions changed after that (`floor`, `len` head 3). Their findings, all applied:
- the cross-check's coverage (above);
- the length ceiling first stated for one family only;
- the floor's dilution and binade;
- the D15 ceiling of 151 units, not 159.

## Run

December 14, 2026, job ours, on GPU 1 of our B300 node (NVIDIA B300 SXM6 AC, driver 620.70.10), as agent-bus v2 backfill (`bus run --gpus 1 --kind benchmark-timing`):
- the nine constructions through T1552's harness, 22:07:45–22:08:13 EST;
- ten probe runs of `ex2`/`rcp`/`lg2.approx` on listed inputs, 21:14–22:14, seconds each. Those up to 22:06 served the predictions (their values for the constructions are [outputs/approx.tsv](outputs/approx.tsv)); those at 22:12 and 22:14 only extended the simulator's cross-check.

Kernel, cubin and harness are T1552's:
- `kernels/in-scope/fa4-1cta.ptx`, SHA-256 `e0a80603…1bdd`;
- ptxas 13.3.73 cubin `2c515694…b34a`, 128 registers, 0 spills;
- `hardware/tests/fa4-error/` sources with the hashes in T1552's `sha256.txt` ([outputs/build.txt](outputs/build.txt)).

Inputs are fed as `file:<dir>` (the activation path), launched as `Contract.launch` at grids 148 and 3. Guards were intact, Q, K and V unchanged, and the two grids bit-identical.

```sh
A=hardware/tests/fa4-adv E=hardware/tests/fa4-error F=$SCRATCH/fa4adv/repro
F=$F $A/go.sh build && F=$F $A/go.sh inputs
F=$F $A/go.sh approx 1                    # then on a board GPU: F=$F $A/go.sh probe 1; repeat approx/probe until approx prints 0
OUT=$F/run $E/go.sh build                 # T1552's cubin and comparator
F=$F $A/go.sh predict                     # predicted words and check.cpp's verdicts on them
bus run --gpus 1 --hours 0.5 --kind benchmark-timing --note ... -- "OUT=$F/run $E/go.sh run configs.txt"
OUT=$F/run $E/go.sh check configs.txt     # CPU; then cmp each run dir's o.u16/lse.u32 with $F/pred/<name>/
```

`configs.txt` holds one line `file:<dir> 128 <sk> <nh> 1 148,3 0` per construction ([outputs/run.log](outputs/run.log); the run's directories were `inputs/`, `inputs2/` and `inputs3/` for successive versions, `go.sh inputs` writes all nine to `$F/inputs/`). Regenerated from the committed sources, every input is byte-identical to the one run.

Each prediction was made before the run: the words compared in [outputs/predicted.txt](outputs/predicted.txt) are those predictions. The exception is `floor`, re-predicted at 22:15 only to keep the simulator's log; its words equal both pre-run predictions, at 22:06 (hardware lanes modelled) and 22:07 (measured table).

The cross-check's table (6.3M lines, 138 MB) stays on scratch (`xc2/t4.tsv`). It is regenerated like the constructions': for each T1552 configuration directory D, run `SIM_APPROX=<table> SIM_ROWS=256 sim inputs D <list> 32`, probe the values not yet measured, and repeat until none are new (two rounds); then run `SIM_APPROX=<table> sim xcheck D 256 32`.

## Results

- Per construction, check.cpp's verdict lines and worst elements: [outputs/results.txt](outputs/results.txt).
- Words against predictions, with the per-term figures (`terms`: the term fractions at the worst element, y before the conversion): [outputs/predicted.txt](outputs/predicted.txt).
- The measured approximate values the predictions used: [outputs/approx.tsv](outputs/approx.tsv).
- Run and check logs: [outputs/run.log](outputs/run.log), [outputs/check.log](outputs/check.log).

## Against `errorO` (CPU recheck, December 14)

The proof has since sharpened O's bound to `errorO = (3·2⁻¹¹ + (B + κ)·2⁻¹⁷)·A + 5B·2⁻²⁰·M + 2⁻²⁵`, A the attention-weighted mean of the column's |v| (`Lachesis/Proofs/FA4/Theorem.lean` of the first release). Since A ≤ M it implies the bound above; the per-term figures above are against the bound as it was. On the CPU, the current `hardware/tests/fa4-error/check.cpp` (SHA-256 `b0e28407…dfde`, which reports both ratios) rerun on the nine runs' dumps reproduced every recorded ratio against the earlier bound and found every word within `errorO`: 0 violations, 0 undecided, 0 unwritten. LSE's bound is unchanged, and so are its ratios.

| run | n | O err/bound as run | O err/`errorO`, max | O err/`errorO`, median | worst word under `errorO` |
|---|---|---|---|---|---|
| `floor` | 129 | 0.647 | 0.649 | 0.611 | head 1, column 6: attnO = 1.00684, word 1.00586, A = M = 1.00684 |
| `len` | 8,192 | 0.327 | 0.374 | 0.0067 | head 3: attnO = 1.00089, word 1, A = 1.00089, M = 1.07129 |
| | 32,768 | 0.457 | 0.532 | 0.228 | head 3: attnO = 1.06127, word 1.05859, A = 1.06127, M = 1.07129 |
| | 131,072 | 0.484 | 0.606 | 0.267 | head 3: attnO = 1.00890, word 1, A = 1.00890, M = 1.07129 |
| | 2²⁰ | 0.429 | 0.549 | 0.271 | head 3: attnO = 1.38563, word 1.30469, A = 1.38563, M = 1.49902 |
| `okappa` | 2 | 0.274 | 0.274 | 0.274 | column 127: attnO = 0.0118, word 0, A = M = 7.875 |
| `abs` | 2 | 0.997 | 0.9985 | 0.840 | attnO = 2⁻²⁵, word 0, A = 2⁻²⁵, M = 2⁻²⁴ |
| `lfloor`, `lkappa` | 129, 1 | 0 (V = 0) | 0 | 0 | |

Where A = M (`floor`, `okappa`) the two bounds differ only by 3B·2⁻²⁰·M. The length construction's ratio rises most: its rows put A ≈ attnO just above 1 against M = 1.071, and `errorO` charges the length as B·2⁻¹⁷·A + 5B·2⁻²⁰·M, about 0.78 of 2B·2⁻¹⁷·M there; its ceiling against `errorO` has not been argued. [outputs/errorO.tsv](outputs/errorO.tsv) gives each run's counts, ratios and worst word. The command, on a copy of each run directory `$SCRATCH/fa4adv/run/<name>-q128-…-s0` so that the run's own `result.txt` stays, with the checker built as in T1552's recheck:

```sh
timeout 600 ./check <copy of the run directory> 16      # writes result.txt and worst.txt in the copy; 22 s for 2²⁰ keys, under 3 s for the others
```

## Not covered

- **The length ceiling.** "About 0.6" for O's length term is a per-key accounting, not a search. Head 3 does not round l up at the three joins and leaves the floor below 2⁻²⁵·M on its W keys.
- **Combining terms.** Each construction attacks one term (LSE's head 2 two). One input using several terms at once would raise err/bound above the single-term figures only where their allowances are comparable (O's floor and length near 8,192 keys).
- **Hardware breadth.** One machine (B300, driver 620.70.10), ptxas 13.3.73, the T1552 launch only.
- **Raw data.** The inputs and dumps (about 9 GB with the trial variants) stay on node-local scratch, `$SCRATCH/fa4adv/`, not backed up (`$SCRATCH` stands for the node-local scratch directory; `outputs/` writes it so, redacted after capture). Every input regenerates from `fa4-adv/`.
