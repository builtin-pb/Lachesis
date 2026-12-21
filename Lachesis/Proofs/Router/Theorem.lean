import Proofs.Router.Statement
import Proofs.Router.Overflow
import Proofs.Router.Result

/-!
# FlashInfer v0.7.6.post1, DeepSeek-V3 MoE routing

**The guarantee.** Take any launch the host contract below admits: DeepSeek-V3's 256
experts in 8 groups, 4 groups and 8 experts chosen, FP32 logits, a BF16, FP32 or no bias,
up to 24 appended shared experts and, with a histogram, at most about 8.4 million tokens.
In Lachesis's model of PTX, the compiled kernel never faults, races or reads uninitialized
memory, writes global memory only in its output arrays, and can run to completion; it
never hangs, provided all its CTAs fit on the GPU at once (at most about a thousand
tokens). Every complete run clears the histogram and leaves in each token's outputs the
experts the kernel chose, with the BF16 weights its own summation and approximate division
give. When every score and group sum it computed is finite, those experts are exactly the
best eight, in descending order, from the best four groups. Because the model lets
`tanh.approx` return any value within PTX's 2⁻¹¹ relative error, the claim does not fix
which experts a given set of logits picks: it ranks the scores the kernel computed and
weighs its sigmoid values by the compiled formula. Besides the model's readings listed under *Premises*, it assumes that
the inputs are final at launch and that no other grid writes the kernel's arrays while it
runs, also under PDL, which FlashInfer's wrapper turns on by default.

**The kernel.** `kernels/fi-routing-dsv3.ptx` is FlashInfer v0.7.6.post1's
`routingMainKernel` (commit f0f9df2bc4, `trtllm_fused_moe_routing_deepseek.cu`),
instantiated with `KernelParams<float, __nv_bfloat16, 256, 8, true>`: FP32 logits, BF16
weights, at most 256 experts, at most 8 chosen, grouped. nvcc 13.3.73 compiled it with
`-O3 -use_fast_math -arch=sm_100a`; the full flags and both hashes are in
`kernels/index.json`. Only one thing was cut: the unrelated empty CUB
`EmptyKernel` entry, so that the module has a single entry. All global declarations and
every byte of the router entry are kept, and no instruction is edited. The front end
decodes 691 instructions (`Decode`).

There is one CTA of 256 threads per token, one thread per expert. Each thread loads its
logit x and computes v = fma(t, ½, ½), where t = tanh.approx(x · ½), within 2⁻¹¹ of
tanh(x · ½) relative (S:13540–13541). It then computes the
biased score s = v + b, with b the expert's bias rounded to BF16 (0 when there is no
bias). The `mul`, `fma` and `add` round to nearest and flush subnormals. The BF16
conversions do not flush, but the `add` flushes its inputs.

Each warp is one group of 32 experts and sums its two best s. One warp picks the four best
groups by that sum, then the eight best experts among their 128. It computes each chosen
expert's weight v · scale / (Σ v + ε) in BF16. It writes, for each output the launch
provides, the (weight, id) pairs, a separate weight array, or the ids alone. The grid also
clears the expert histogram, if one is given, for the permutation kernels that follow.
Those kernels are not in this claim.

**Trusted base.** Lean's kernel, plus the model and the front end: the modules listed in
`Lachesis/trusted.txt`. The front end turns the PTX text into `d` and the program `ℓ.prog
d`; the model gives that program's runs, executions and judgments. `#print axioms` below
also lists auxiliary lemmas proved by `native_decide`, so the compiled evaluator that
checked them is trusted too. The statement also uses untrusted definitions, which a reader
must read because they are what the theorem says:
* `Contract`, `Result` and the definitions they name, in this folder;
* the host predicates `KLaunch.Buffer`, `Written`, `Holds`, `Apart` and `field`
  (`Proofs/Kit/Host.lean`), and `Loc.ByteAt` (`Proofs/Kit/Launch.lean`,
  where `ByteAt none` marks a grid-wide byte);
* the end-of-coherence bytes behind `FinalValue` (`bytesAt`, `Ends`,
  `Proofs/FA4/Output/Statement.lean`).

**The judgments**, all the model's own. An *admitted execution* is one way the model lets
the hardware carry out the launch: every thread's steps, their memory events, and orders
among those events that PTX's memory model allows.
* `Runs runs`: each thread's steps form a run of its thread relation from the launch
  state, and the warp collectives match up. `Complete runs` adds that every thread has
  exited.
* `Executes runs G`: `G`'s events are exactly those runs' events. `G.Admitted`: `G` is
  well formed, answers each wait, and satisfies PTX's memory-model axioms (S:7401–7662),
  with what a wait holds a dependency for No Thin Air (D-TIME, D-NTA).
* `Safe`. No admitted execution, stopped at any point, leaves a thread with no valid next
  step, even counting what threads could issue past such a step (D-UB). That rules out, among other things, an access outside every allocation and every
  variable, and a read of a never-written register. It does not confine accesses to the
  caller's arrays inside an allocation; the second conjunct of `router` adds that for
  writes. No such execution races, reads leftover memory or does anything else
  `Exec.Wrong` names. Some fixed number bounds every thread's steps (`safe`'s proof uses
  800). No complete execution faults, and the program never hangs (under *Residency*,
  below).

**The contract** (`Contract`, from the host code):
* Grid `(tokens, 1, 1)` with 0 < tokens < 2³¹. Block `(256, 1, 1)`. No dynamic shared
  memory and no tensor maps. The parameter struct fits in its 224 bytes. The allocations
  are disjoint and overlap none of the module's variables (`KLaunch.Admits`).
* Parameters: 256 experts in 8 groups of 32, 4 groups kept, top 8, a token count equal to
  the grid, and a per-token output width of 8 + fused. Logits come from a pointer (FP32),
  not from precomputed expert ids. The bias, if given, is BF16 or FP32. At most 24 shared
  experts are appended (8 + fused ≤ 32).
* Every array given is aligned and lies inside one allocation with its full size
  (`elements`, `width`):
  - logits: 256 · tokens FP32 values;
  - bias: 256 values;
  - histogram: 2 · (256 + fused) words;
  - pairs and weights: tokens · (8 + fused) entries each;
  - replay ids: tokens · 8 16-bit entries.
* Every output is optional. Logits and bias hold initial values. Each output is disjoint
  from every other array; only logits and bias may overlap.
* Element numbers fit 32 bits: tokens · (8 + fused) ≤ 2³² when there are pairs or a weight
  array, and tokens · 8 ≤ 2³² when there are replay ids.
* With a histogram: 256 · tokens + 2 · (256 + fused) ≤ 2³¹ (`Contract.stride`), that is at
  most 8,388,606 tokens, or 8,388,605 with appended experts.

The contract places no condition on any floating-point input, on the scale or ε, on any
approximate result, or on byte 0 (the PDL flag, see below). `sample` is a two-token launch
with all six buffers that meets the contract.

**Writes stay in the outputs** (`confined`). In every admitted execution of the runs,
complete or not, every grid-wide byte a thread writes is a byte of an output array the
launch provides. The kernel writes nothing else in global memory: no input, no gap between
arrays and no module global.

**The functional claim.** Take any complete admitted execution and any token `c`. `Result`
gives the following:
* Each expert's sigmoid word v and biased score s. Both are the words that execution
  published to shared memory. `Score` says that v = fma(z, ½, ½) for some 32-bit word z
  and that s = v + b, with b this expert's bias. The word z is not tied to the logit (see
  *Finite scores*).
* The eight group sums the execution published, and the groups and expert ids that the
  compiled warp reductions picked on packed (score, index) keys.
* The final bytes of every output the launch provides (`Outputs`), read at the end of
  coherence, that is, the value of each byte's last write in PTX's coherence order on its
  writes. Appended shared expert j gets id 256 + j and weight 1.0.
* The weight formula (`WarpWeights`), which ties the weights to those bytes whenever there
  is a pair or weight array:
  - the eight chosen sigmoid words are summed by the compiled five-stage butterfly, in its
    order and with its rounding (the warp's other lanes add zero);
  - each word is multiplied by the scale and divided by sum + ε with `div.approx`, then
    rounded to BF16;
  - the quotient is within PTX's 2-ulp bound when the numerator is finite and the
    divisor's magnitude is in [2⁻¹²⁶, 2¹²⁶] (S:12212–12213), and any word otherwise;
  - this is the model's reading of the bound (`Model/Approx.lean`, D-FL): sources are read
    with `.ftz`, an ulp is one representable step from the correctly rounded value, and
    the result is a number, then flushed.

If there is a histogram, its 2 · (256 + fused) histogram and offset words end at zero.

Suppose all 256 biased scores and all eight group sums are finite (`Result.ranking`).
* Each group's sum is the rounded sum, subnormals flushed, of its two best scores.
* The four groups are the best by sum. The eight ids are the best distinct experts among
  the 128 in those groups.
* Both lists are distinct and in descending order. A tie between equal words goes to the
  smaller index, and +0 ranks above −0 (`Best`, `Ahead`).

**Premises.**
* *Finite scores.* This is a premise on the computed words, not on the logits. The model
  reads `tanh.approx.f32` within PTX's 2⁻¹¹ relative error (S:13540–13542), which makes
  every sigmoid word for a finite logit finite and close to [0, 1], but the claim does not
  use that bound: it ranks by the biased scores and group sums the run produced, and
  weighs by its sigmoid words, whatever `tanh` returned within it. It does not say
  v ≈ σ(x), and it does not derive finite scores from finite logits. Lean does not yet
  exhibit a run meeting this premise; by argument one exists, since `sample`'s zero logits
  give z = +0 (the table's exact +0.0), every sigmoid word ½, every score ½ and every group
  sum 1.
* *Residency* (D-FAIR). The no-hang claim assumes that every CTA is resident at once and
  that a waiting read eventually sees the last write. An SM holds at most 2,048 threads,
  so at most eight of these CTAs, fewer if a thread needs more than 32 registers: at most
  1,184 tokens on a 148-SM B200. The router waits only at its CTA barrier and its warp
  collectives, never across CTAs, so the no-hang claim plausibly holds for larger grids
  too, but Lean does not show that. Nothing else in the claim rests on this premise.
* *One grid.* A program is one grid, so the claim assumes that the inputs are final when
  it starts (`Contract.written`) and that no other grid or stream writes its arrays while
  it runs; the front end reads `griddepcontrol` as no instruction. The pinned Python
  wrapper turns PDL on (byte 0 of the parameters) wherever the device supports it. Then
  the grids before this one may still run at launch, and
  `griddepcontrol.launch_dependents` after each thread's last store (PTX line 957) lets
  the grids after it start early, so a default call is covered only if neither writes this
  grid's arrays until it ends.
* *Unfused arithmetic.* The decode warns that ten floating-point operations have no
  rounding modifier (eight `add.ftz.f32`, two `mul.ftz.f32`), and the model reads them as
  unfused `.rn` (D-UNF, a premise of the model, open, T914). The one optimization PTX
  names for such operations is fusing mul/add sequences (S:11663–11667 for `add`,
  S:11893–11897 for `mul`). Here one product feeds `tanh.approx` and the other
  `div.approx`, and neither feeds an add directly. So that fusion cannot apply, and the
  reading is the text's stated default, round to nearest even. The text's broader "may be
  optimized aggressively" names nothing else.
* Both `bra.uni` are unguarded, so each is exactly `bra` (S:26346–26353).
* *Shared layout* (D-LAY). Shared memory is laid out at the model's addresses, so the word
  just past the 256-word sigmoid array (PTX line 96) is the first word of the biased-score
  array. The exceptional case below reads that word, so its safety, and not only its
  result, rests on this premise.

**Launches not covered.**
* Other instantiations of the same template (other expert counts, BF16 logits), and the
  mode with precomputed ids.
* PDL pipelines in which the logits are still being written at launch. The kernel loads
  them after `griddepcontrol.wait` (PTX line 236 after line 221), which waits for the
  grids before it (S:28645–28647), but the front end reads that instruction as nothing, so
  Lean does not decide such a call. The bias loads (lines 130 and 135) and the histogram
  clear (lines 158–212) come before the wait, so they need a final bias and an untouched
  histogram either way.
* Launches outside `Contract.stride`. `oversized_unsafe` proves that the 8,388,609-token
  launch `oversized` meets every condition except `Contract.stride` and is neither `Safe`
  nor completable: the last CTA's signed index wraps, and its first histogram store lands
  8 GiB before the histogram (`Overflow`). By a reading of its source, not by Lean, the
  standalone FlashInfer binding accepts this launch: its only bound on the token count is
  tokens ≥ 1.

**The exceptional case.** Without the finite premise, safety, existence, the output bytes
and the weight formula all still hold. Every id also lies in a chosen group: id / 32 is in
the group list, which in the padding case is the padding index 8. `Result.padding` splits
the rest into two cases:
* Some group sum is not a negative NaN, meaning its bits are ≤ 0xff800000. Then all four
  groups are real and every id is below 256.
* All eight sums are negative NaNs. Then the groups are [8, 8, 8, 8] and the ids are eight
  copies of 256. Each weight then reads word 256 of the sigmoid array, which is expert 0's
  biased score (D-LAY).

Ids can repeat without the premise.
-/

namespace Lachesis.Router

open Front

/-- **Every DeepSeek-V3 launch in the contract is safe, writes global memory only in its
output arrays, and has a complete admitted execution. Every complete admitted execution
clears the histogram and gives each token its `Result`: its output bytes and weight
formula and, when its computed scores are finite, its exact grouped top-8 ranking.** The
header above explains the judgments, the contract, `Result` and the premises; `Safe`'s
no-hang part assumes every CTA resident at once. -/
theorem router :
    ∃ d, decodeKernelText text = .ok d ∧ Contract sample d ∧
      ∀ ℓ, Contract ℓ d →
        (ℓ.prog d).Safe ∧
        (∀ runs, (ℓ.prog d).Runs runs → ∀ (E : Type) (G : Exec _ E),
          (ℓ.prog d).Executes runs G → G.Admitted →
          ∀ e l, G.Writes e → ¬G.IsInit e → G.In e l → l.ByteAt none →
            ∃ x, x.input = false ∧ ptr ℓ x ≠ 0 ∧
              ∃ j < bytes ℓ x, ℓ.allocLoc 1 (ptr ℓ x + j) = some l) ∧
        Realizable (ℓ.prog d) ∧
        ∀ runs, (ℓ.prog d).Complete runs → (ℓ.prog d).Runs runs →
          ∀ (E : Type) (G : Exec _ E), (ℓ.prog d).Executes runs G → G.Admitted →
            (ptr ℓ .counts ≠ 0 → ∀ i < elements ℓ .counts, FinalValue ℓ G .counts 4 (4*i) 0) ∧
            ∀ c : Fin ℓ.nctas, ∃ v s t gs ids w, Result ℓ runs G c v s t gs ids w := by
  obtain ⟨d,hd,hs⟩ := contract_sat
  exact ⟨d,hd,hs,fun _ hc => ⟨safe hd hc,
    fun _ hr _ _ he ha _ _ hw hi hl hb => confined hd hc hr he ha hw hi hl hb,realizable hd hc,
    fun _ done hr _ _ he ha => ⟨cleared hd hc done hr he ha,functional hd hc done hr he ha⟩⟩⟩

/-- **The kernel's claim** (`KernelClaim`): the PTX decodes, the contract admits a launch (`sample`), and every launch it
admits is safe and has a complete admitted execution. `claim_outputs` and `router` add what it writes and computes. -/
theorem claim : KernelClaim text Contract := by
  obtain ⟨d,hd,hs,all⟩ := router
  exact ⟨d,hd,⟨_,hs⟩,fun ℓ hc => ⟨(all ℓ hc).1,(all ℓ hc).2.2.1⟩⟩

/-- **The router's claim and what it writes and computes**: `claim`, and at every launch the contract admits, global
writes only in the output arrays, and in every complete admitted execution a cleared histogram and each token's `Result`
(`router`). -/
theorem claim_outputs : KernelClaim text Contract ∧
    ∀ ℓ d, decodeKernelText text = .ok d → Contract ℓ d →
      (∀ runs, (ℓ.prog d).Runs runs → ∀ (E : Type) (G : Exec _ E), (ℓ.prog d).Executes runs G → G.Admitted →
        ∀ e l, G.Writes e → ¬G.IsInit e → G.In e l → l.ByteAt none →
          ∃ x, x.input = false ∧ ptr ℓ x ≠ 0 ∧ ∃ j < bytes ℓ x, ℓ.allocLoc 1 (ptr ℓ x + j) = some l) ∧
      (∀ runs, (ℓ.prog d).Complete runs → (ℓ.prog d).Runs runs → ∀ (E : Type) (G : Exec _ E),
        (ℓ.prog d).Executes runs G → G.Admitted →
          (ptr ℓ .counts ≠ 0 → ∀ i < elements ℓ .counts, FinalValue ℓ G .counts 4 (4*i) 0) ∧
          ∀ c : Fin ℓ.nctas, ∃ v s t gs ids w, Result ℓ runs G c v s t gs ids w) := by
  refine ⟨claim,fun ℓ d hd hc => ?_⟩
  obtain ⟨d',hd',-,all⟩ := router
  injection hd.symm.trans hd' with h
  subst h
  exact ⟨(all ℓ hc).2.1,(all ℓ hc).2.2.2⟩

#print axioms router
#print axioms claim
#print axioms claim_outputs
#print axioms oversized_unsafe

end Lachesis.Router
