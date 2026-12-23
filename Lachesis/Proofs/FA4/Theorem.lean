import Proofs.FA4.Output.Elements
import Proofs.FA4.Output.Maxima
import Proofs.FA4.Output.Sample

/-!
# FlashAttention-4's forward kernel: safe, and within a stated error of exact attention

**What is proved.** `host_attention` is the theorem to read; `FA4.claim` states its first two properties for every
launch the contract admits in the form every kernel's claim takes (`KernelClaim`). The front end decodes the kernel's
PTX, and for every host launch in range (`Host.Range`) the decoded program has three properties:
1. the program is safe (`Prog.Safe`): no admitted execution races, faults or hangs;
2. some complete run has an admitted execution, so the third conclusion is not vacuous;
3. on inputs meeting `Values`, every complete admitted execution leaves, at every query row, column, head and batch
   whose row budget κ (below) is at most 2¹⁰, a finite O element within the bound below of exact attention over the
   reals, and a finite LSE element within its bound of the exact log-sum-exp (`Within`).
`attention` states the same for every launch the contract admits (`Contract`, and `Shape` for the third
conclusion), and `host_attention` follows from it.

**The bound.** Fix a head and a batch, a query row i and a column e. Let sⱼ be the exact dot product of query row i
with key row j over their 128 decoded half entries, c the kernel's f32 multiplier (parameter 9, `softmax_scale · log₂
e`) and wⱼ = 2^(c·sⱼ). Exact attention O (`attnO`) and the weighted mean A of |V| (`meanAbsV`) are

    O = Σⱼ wⱼ V[j,e] / Σⱼ wⱼ,    A = Σⱼ wⱼ |V[j,e]| / Σⱼ wⱼ,

summed over the seqK keys. The output Ô written there satisfies (`Precision.half.error`)

    |Ô − O| ≤ ε·A + δ·M + 2⁻²⁵,    ε = 3·2⁻¹¹ + (B + κ)·2⁻¹⁷,    δ = 5B·2⁻²⁰,

where B = ⌈seqK / 128⌉ is the number of 128-key blocks and M = maxⱼ |V[j,e]| (`maxV`). The proof derives the
constants together; roughly, the terms of ε charge:
* 3·2⁻¹¹: half precision's unit roundoff is 2⁻¹¹. The kernel rounds P to half before the P·V product and O to half
  at the end, and a third 2⁻¹¹ covers the exponentials (`ex2.approx`), the reciprocal and the single-precision sums.
* κ·2⁻¹⁷: the error in forming the scaled scores (the tensor cores' Q·Kᵀ and the single-precision scaling), which
  grows with their size and which the exponential turns into a relative error of each weight.
* B·2⁻¹⁷: each key block's share of the online softmax: the P·V product's accumulation and the rescaling of the
  running output and row sum.

δ·M and 2⁻²⁵ are absolute: they do not shrink with A. Rounding P to half costs even a negligible weight up to 2⁻²⁵, so
about 2⁻¹⁸·M per block, and an output in half's subnormal range is rounded by up to 2⁻²⁵.

The ratio A/|O| is the condition number of the weighted sum O at these inputs, under relative perturbations of its
terms. It is 1 when V's column has one sign, where the bound is relative but for δ·M and 2⁻²⁵, and large only where
the terms cancel. When terms cancel, no method that rounds them can promise a small relative error, so a bound
proportional to the sum of the terms' magnitudes is the standard form of error bound for sums and inner products
(Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., 2002, chapters 3 and 4). Since A ≤ M,
`column_bound` gives the coarser `epsO · M + 2⁻²⁵`.

The LSE element's error is at most εL + |LSE*| / 2²², where LSE* = ln Σⱼ wⱼ (`attnL`) and εL = 2⁻¹³ + B·2⁻¹⁹ +
κ·2⁻¹⁸ (`logError`).

The row budget κ (`κ`) is maxⱼ c Σₖ charge(Q[i,k]) charge(K[j,k]), where charge(0) = 0 and charge(x) = max(|x|,
2⁻¹⁴) otherwise: a subnormal half sets the tensor cores' exponent window. If |Q| ≤ q and |K| ≤ k, then κ ≤ c · 128 ·
max(q, 2⁻¹⁴) · max(k, 2⁻¹⁴) (`κ_le`, `κ_le_max`). For example, at 8,192 keys (B = 64) with softmax scale 1/√128
(c ≈ 0.1275) and |Q|, |K| ≤ 1, κ ≤ 16.33, so each O element is within 0.00208·A + 0.00031·M + 3·10⁻⁸ (at most
0.0024·M + 3·10⁻⁸) and each LSE element within 0.00031 + |LSE*| / 2²². On rows with κ > 2¹⁰ the final words still
exist uniquely (`Proof.final_words`), but finiteness can fail (`Sample.host_overflow`).

**The kernel.** `kernels/fa4-1cta.ptx` is FlashAttention-4's forward kernel for Blackwell
(`FlashAttentionForwardSm100`, flash-attention commit e9cf2c16), compiled by CuTe DSL 4.8.0 with CUDA 13.0.3 for f16
Q, K and V, head and value dimension 128, no causal mask, one CTA per cluster and a static persistent schedule. The
theorems are about this PTX as edited for the model: small edits, each with its reason in
`kernels/index.json`. Beyond retargeting to the B300, spelling out default rounding and dropping hints, they
are mostly fences and waits added where PTX or our strict model needs an order the code does not state. Of the 149
edited sites, 42 add a fence or a wait, 4 issue a TMA store from one elected lane instead of 32, and 5 bring
`setmaxnreg` within PTX's rules (S:46453–46457, S:46464–46475); the other 98 write `.rn` on 11 float adds,
subtracts and multiplies that `ptxas` could otherwise fuse, drop `.uni` from 70 branches and 16 cache hints, and move
the target from `sm_100a` to `sm_103a`.

**The launch.** `Host.Range` is the host's setup. It launches a one-dimensional grid of g CTAs of 512 threads, with
query and key lengths sq and sk (seqK above), head count nh and batch count nb, all positive, sq < 2³¹, sk ≤ 2²⁰ and
⌈sq / 256⌉ · nh · nb + g ≤ 2³¹. The tensor maps must be valid and 16-byte aligned, the rows of Q, K and V initialized,
and the rows of O and LSE aligned, allocated and apart from the inputs and from each other. Within valid maps,
strides, gaps between rows and aliasing among the inputs are free; in-place O = Q is excluded. Safety holds for every
f32 scale word. For `attention`, `Contract` excludes invalid launches, races between buffers and wrapping work
indices, and safety and existence need only it; `Shape` adds full rows, heads and batches, the 128-byte swizzle, a
signed query count and 1 to 2²⁰ keys. `Host.Range` gives both.

**The premises on values.** `Values f16` asks for finite Q, K and V, a finite positive scale, |Q|, |K| ≤ 2¹⁶ (every
finite half meets it) and |V| ≤ 2¹⁵. A nonfinite tensor-core operand leaves its result unconstrained (D37), a zero or
negative scale breaks the masking or the row maximum, and larger V entries could overflow O's conversion to half.
Beyond the launch and κ ≤ 2¹⁰ on the row, these are all the output bound assumes.

**What is trusted.** Lean's kernel, the model and front end (the modules `Lachesis/trusted.txt` lists) and the
statement's own definitions, which are the specification to read: `text`, `Contract`, `seqQ`, `heads` and `batches`
(`Contract.lean`), `Host`, `launch` and `Host.Range` (`Host.lean`), `Shape` (`Shape.lean`), `keys` (`Schedule.lean`),
`Values`, `attnO`, `attnL`, `meanAbsV`, `κ`, `maxV`, `Precision.half` with `Precision.error`, `logError` and
`CompleteExecution` with the inputs' decoding (`Output/Statement.lean`), `O` and `LSE` (`Output/Elements.lean`) and
`Within` here. No other lemma needs reading. The proof uses the model's marked departures from PTX
(`Lachesis/SURFACE.md`); those it leans on most are D15 (a tensor-core MMA computes the function of MMA-Sim, arXiv
2511.10909, a model fitted to hardware measurements), D37 (a nonfinite MMA operand makes its output any word, which
`Values` rules out) and D-FAIR (co-resident CTAs, fair scheduling, and waiting reads eventually seeing the
coherence-last writes, which "no hang" assumes). The kernel's `ex2`, `rcp` and `lg2` (`.approx.ftz.f32`) are taken
within PTX's stated error, "ulp" read as representable steps (`Model/Approx.lean`). Finite checks run by
`native_decide`, which trusts Lean's compiler: `#print axioms` below lists 42 such evaluations for `attention` and for
`host_attention` beside `propext`, `Classical.choice` and `Quot.sound`.

**The premises can be met, and three are needed.** `host_sizes`: the sizes above are exactly the host's limits, at any
scale and with arbitrary contents in one allocation. `nonzero_inputs`: every geometry in range also has nonzero
inputs meeting `Values` with κ = 18225/512 on every row, so the third conclusion covers every element.
`Sample.host_overflow`: at a host launch in range with inputs meeting `Values` but κ > 2¹⁰, complete admitted
executions exist and every one stores −∞ in the first row's
LSE. `Sample.guard_witness`: with seqQ = 2³² − 1, which the signed query count in `Shape` excludes, a launch meeting
`Contract` and `TileInputs` has a complete admitted run that fails the output conclusion (the first row's
LSE stays 0 where the reference is ln 2). `Contract.missing_last`: at a partial last batch, which
`Shape.wholeBatches` excludes, a valid (query block, head, batch) triple is never scheduled.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (f16 f32)

/-- **Every logical output is finite and within the bound**, for launch `ℓ`, decoding `d` and execution `X`: at each
query row `i < nq`, column `e < 128`, head `h < nh` and batch `b < nb` whose row budget κ is at most 2¹⁰, the final O
element is a finite half within `Precision.half.error` of `attnO`, and the final LSE element a finite single within
`logError + |attnL| / 2²²` of `attnL`, all over the `seqK` keys. -/
def Within (ℓ : KLaunch) (d : KDecoded) {E : Type} (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (nq nh nb : Nat) :
    Prop :=
  ∀ i < nq, ∀ e < 128, ∀ h < nh, ∀ b < nb,
    let n := seqK ℓ
    let κ := κ f16 0 ℓ d n i h b
    let o := O ℓ d X i e h b
    let l := LSE ℓ X i h b
    κ ≤ 2^10 →
      o.fin ∧ l.fin ∧
      |(o.toRat : ℝ) - attnO f16 ℓ d n i e h b| ≤
        Precision.half.error (keys ℓ) κ (meanAbsV f16 ℓ d n i e h b) (maxV f16 ℓ d n e h b) ∧
      |(l.toRat : ℝ) - attnL f16 ℓ d n i h b| ≤ logError (keys ℓ) κ + |attnL f16 ℓ d n i h b| / 2^22

/-- **The same for every launch the contract admits.** One decoding `d` of the text and, for every launch `ℓ` with
`Contract ℓ d`, three conclusions: the program is safe; some complete run has an admitted execution; and under `Shape`
and `Values`, every complete admitted execution is `Within` the bound at every query row, head and batch of the
launch. -/
theorem attention :
    ∃ d, decodeKernelText text = .ok d ∧ ∀ ℓ, Contract ℓ d →
      (ℓ.prog d).Safe ∧
      (∃ (E : Type) (X : Exec _ E), CompleteExecution ℓ d X ∧ X.Admitted) ∧
      (Shape ℓ d → Values f16 ℓ d → ∀ (E : Type) (X : Exec _ E), CompleteExecution ℓ d X → X.Admitted →
        Within ℓ d X (seqQ ℓ) (heads ℓ) (batches ℓ)) := by
  have decoded (x : Except String KDecoded) (h : x.toOption.isSome) : ∃ d, x = .ok d := by
    cases x with
    | error => cases h
    | ok d => exact ⟨d,rfl⟩
  obtain ⟨d,hd⟩ := decoded _ decodes
  refine ⟨d,hd,fun ℓ hc => ?_⟩
  obtain ⟨safe,real,_⟩ := Proof.claim hd hc
  refine ⟨safe,?_,?_⟩
  · obtain ⟨r,hcpl,hr,E,X,hex,had⟩ := real
    exact ⟨E,X,⟨r,hr,hcpl,hex⟩,had⟩
  intro hs hv E X hx had i hi e he h hh b hb
  dsimp only
  intro hk
  obtain ⟨os,ls,ho,hl,o,ow,l,lw,eo,el,estimate⟩ := Proof.final_words hd hc hs hv hx had hi he hh hb
  have reads := (Proof.read_iff hd hc hs hv hx had hi he hh hb
    (fun u v => u = f16.ex false o ∧ v = f32.ex false l)).mpr
    ⟨os,ls,ho,hl,o,ow,l,lw,(eo o).mpr rfl,(el l).mpr rfl,rfl,rfl⟩
  rw [reads.1,reads.2]
  exact estimate _ _ hk (maxOver_spec hs.keys.1 (fun j => scale ℓ * size f16 0 ℓ d i j h b)).2
    (maxOver_spec hs.keys.1 (fun j => |input f16 ℓ d 7 j e h b|)).2

/-- **FA4 computes attention within the bound, for every host launch in range.** One decoding `d` of the text and,
for every host launch `x` with `x.Range`, three conclusions:
1. safe (`Prog.Safe`): nothing undefined, no race or other wrong step in any admitted execution, every run bounded,
   nothing faulty at the end, and no hang (under D-FAIR);
2. some complete run has an admitted execution, so the third conclusion is not vacuous;
3. if the inputs meet `Values`, every complete admitted execution is `Within` the bound: each logical O and LSE
   element, at every query row i < sq, column e < 128, head h < nh and batch b < nb whose row budget κ is at most
   2¹⁰, is finite and within its error estimate.

`Host.Range` gives `Contract` and `Shape` (`Host.Range.contract`, `Host.Range.shape`); `Host.values_iff` reduces
`Values` to the logical input entries. -/
theorem host_attention :
    ∃ d, decodeKernelText text = .ok d ∧ ∀ x : Host, x.Range →
      let ℓ := launch x
      (ℓ.prog d).Safe ∧
      (∃ (E : Type) (X : Exec _ E), CompleteExecution ℓ d X ∧ X.Admitted) ∧
      (Values f16 ℓ d → ∀ (E : Type) (X : Exec _ E), CompleteExecution ℓ d X → X.Admitted →
        Within ℓ d X x.sq x.nh x.nb) := by
  obtain ⟨d,hd,all⟩ := attention
  refine ⟨d,hd,fun x hx => ?_⟩
  obtain ⟨safe,existsRun,bound⟩ := all _ (hx.contract hd)
  refine ⟨safe,existsRun,?_⟩
  simpa only [hx.seqQ_eq,hx.heads_eq.1,hx.batches_eq] using bound (hx.shape hd)

/-- The coarser column-only estimate `epsO · M + 2⁻²⁵` follows from `Precision.half.error`, since A ≤ M, for each
output of either theorem. -/
theorem column_bound {ℓ : KLaunch} {d : KDecoded} {i e h b : Nat} {o : ℝ}
    (hs : TileShape ℓ d) (hv : Values f16 ℓ d) :
    let n := seqK ℓ
    let κ := κ f16 0 ℓ d n i h b
    let M := maxV f16 ℓ d n e h b
    |o - attnO f16 ℓ d n i e h b| ≤ Precision.half.error (keys ℓ) κ (meanAbsV f16 ℓ d n i e h b) M →
    |o - attnO f16 ℓ d n i e h b| ≤ epsO ℓ κ * M + 1 / 2^25 := by
  intro n κ M ho
  apply ho.trans
  exact error_le_epsO hs.keys.1 hv.κ_nonneg fun j hj => le_maxOver (f := fun k => |input f16 ℓ d 7 k e h b|) hj

#print axioms column_bound
#print axioms attention
#print axioms host_attention

end Lachesis.FA4.Out

namespace Lachesis.FA4

open Lachesis.Front

/-- **FA4's claim** (`KernelClaim`): the PTX decodes, the contract admits a launch (`two`), and every launch it admits
is safe and has a complete admitted execution. `claim_within`, `Out.attention` and `Out.host_attention` add the bound. -/
theorem claim : KernelClaim text Contract := by
  obtain ⟨d,hd,all⟩ := Out.attention
  exact ⟨d,hd,KDecoded.unfused_of (by native_decide) hd,⟨two,(contract_sat hd).1⟩,fun ℓ hc => ⟨(all ℓ hc).1,Out.Proof.realizable hd hc⟩⟩

/-- **FA4's claim and its bound**: `claim`, and at every launch the contract admits, under `Shape` and `Values` every
complete admitted execution is `Within` the bound (`Out.attention`). -/
theorem claim_within : KernelClaim text Contract ∧
    ∀ ℓ d, decodeKernelText text = .ok d → Contract ℓ d → Out.Shape ℓ d → Out.Values Float.f16 ℓ d →
      ∀ (E : Type) (X : Exec _ E), Out.CompleteExecution ℓ d X → X.Admitted →
        Out.Within ℓ d X (seqQ ℓ) (heads ℓ) (batches ℓ) := by
  refine ⟨claim,fun ℓ d hd hc hs hv E X hx ha => ?_⟩
  obtain ⟨d',hd',all⟩ := Out.attention
  injection hd.symm.trans hd' with h
  subst h
  exact (all ℓ hc).2.2 hs hv E X hx ha

#print axioms claim
#print axioms claim_within

end Lachesis.FA4
