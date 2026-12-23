import Proofs.FA4Clc.Statement
import Proofs.FA4Clc.Sample
import Proofs.FA4Clc.Output.Proof
import Proofs.FA4Clc.Output.Partial

/-!
# FlashAttention-4's causal forward kernel with cluster launch control

**The kernel.** `kernels/fa4-clc-causal.ptx` is the Blackwell forward kernel for bf16 inputs and head
dimension 128, with the edits recorded in `kernels/index.json`. Each running CTA starts with its own
tile and asks to cancel another cluster. On success it takes over that cluster's tile and can ask again.
On failure it finishes its current work and exits. Each cluster has one CTA of 512 threads.

**The launch.** `Contract` takes the B300, the shared memory, tensor maps and buffers of the forward kernels
(`FA4.Forward`) and the grid, sections, dividers and index bound for this scheduler. It allows arbitrary
input values and scale. The causal mask changes the number of key blocks from tile to tile. Even when the
signed count is zero or negative, the kernel executes its first iteration. The three launches in `Sample`
include a short final section and a query sequence longer than the key sequence.

**What is proved.** `causal` covers every launch in the contract and every cancellation schedule the model
admits. Safety includes prefixes stopped anywhere. The proof follows each tile from the cancellation response
through the barrier phases that order its transfers, and uses the scheduler's ownership of the tile to separate
the output stores. Existence of a complete execution is a separate conclusion. The output estimate has additional
shape and value premises, stated separately in `causal_attention`. The host corollary discharges the
contract and shape conditions, allowing padding in the key and value buffers. Even with a partial
grid, `Proof.tile_output` bounds each row whose tile the launch schedules under just the layout
and arithmetic conditions of `TileShape` and `Values`. A full grid matters. At 257 queries and
256 keys, `partial_grid` gives a launch in the contract which schedules just the last query
tile. Every complete admitted execution misses the estimates for rows 0 and 1, one empty and
one with a single retained key. The full-grid witness in `nonzero_inputs` meets all premises
with every entry equal to 191/256 and parameter 9 set to 0x3e0293ee.
`usual_scale` locates this word within half an f32 spacing of 1/(√128 · ln 2).
`unscaled_overflow` checks why the budget on scaled scores alone is insufficient and
`distance_edge` shows the signed mask subtraction wrapping just past the stated limit.

**The visit count.** For row i in query tile t = ⌊i/256⌋ the count from `TileShape.count` and
`visits` is

    B = max(1, min(⌈seqK/128⌉, ⌈(seqK − seqQ + 256(t+1))/128⌉)).

The signed difference accounts for the offset of the diagonal. B includes the mandatory first
iteration and any fully masked blocks, even when the retained prefix is empty.

**The error bound.** For each retained key, multiply the magnitudes of the query and key entries,
charging a nonzero subnormal at 2⁻¹²⁶ because the measured MMA uses the raw exponent. Sum over
the 128 coordinates and floor at 2⁻¹²⁶ to account for single-precision underflow. κ is the largest
such sum on the row times the decoded parameter 9. These charges enter the error estimate alone.
The reference uses the exact values of the input words. FA4's `κ_le` bounds κ using uniform
entry magnitudes and an upper bound on the decoded multiplier.

With A and M as in `causal_attention`, the two absolute errors are at most

    (9·2⁻¹⁰ + (B + κ)·2⁻¹⁷) A + 5B·2⁻²³ M + 2⁻¹³⁴
    2⁻¹³ + B·2⁻¹⁹ + κ·2⁻¹⁸ + |LSE*|·2⁻²²

respectively. The first includes rounding both the probabilities and the normalized result to
bf16. Each conversion has relative unit roundoff 2⁻⁸ and absolute floor 2⁻¹³⁴. The second uses the
unconverted f32 weights. On rows over budget, the two final words still exist uniquely.

**What is trusted.** Lean's kernel, the model and front end (`Lachesis/trusted.txt`), Lean's compiler for
the finite checks by `native_decide`, and the statement's own definitions, which are the specification to
read: `text` and `Contract` (`Contract.lean`); the output specification
(`Output/Statement.lean`), which reads FA4's `input`, `Values`, `κ`, `maxV`, `attnO`, `meanAbsV`, `attnL`,
`Precision.bfloat` with `Precision.error`, `logError`, `Swizzled` and `CompleteExecution` in `.bf16` over the kept
keys (`../FA4/Output/Statement.lean`); `Mapped` (`../FA4/Shape.lean`); `keyBlocks` (`../FA4/Schedule.lean`);
`Forward`, `arg`, `mapAt`, `lseAt` and `seqQ` (`../FA4/Contract.lean`); `mapRows` (`../FA4/Host.lean`); `Ends` and `bytesAt`
(`../Kit/Value/Final.lean`); and, for `host_attention`, `Host`, `Host.Range` and `launch`
(`../FA4/Host.lean`) with `grouped` (`Host.lean`). The result uses the model's departures from PTX (`Lachesis/SURFACE.md`),
including D15 for measured tensor-core arithmetic and D-FAIR for progress.
-/

namespace Lachesis.FA4Clc

open Front
open Lachesis.Float (bf16)

/-- **The kernel's claim** (`KernelClaim`): the PTX decodes and the contract admits a launch (`one`). For every launch
it admits, no execution races, reads uninitialized memory, takes an undefined step, faults or hangs, and some complete
run has an admitted execution. -/
theorem causal : KernelClaim text Contract := by
  cases hd : decodeKernelText text with
  | error => have h := decodes; rw [hd] at h; cases h
  | ok d => exact ⟨d,hd,KDecoded.unfused_of (by have h := warnings; revert h; cases decodeKernelText text <;> simp_all) hd,⟨one,(contract_sat hd).1⟩,fun _ hc => ⟨safe hd hc,complete hd hc⟩⟩

/-- All three grids admit a complete execution and satisfy the same safety guarantee. -/
theorem examples :
    ∃ d, decodeKernelText text = .ok d ∧ ∀ ℓ ∈ [one, two, three], (ℓ.prog d).Safe ∧ Realizable (ℓ.prog d) := by
  obtain ⟨d,hd,-,-,all⟩ := causal
  obtain ⟨a,b,c⟩ := contract_sat hd
  refine ⟨d,hd,fun ℓ mem => all ℓ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> assumption

/-- Every launch in the contract is safe and has a complete admitted run. With
a full grid covering the query rows, tensor maps covering all four tensors with
128-byte swizzle and 16-byte atoms, at most 2²⁰ keys, signed query and mask indices
(seqQ < 2³¹ and seqQ + 128 ≤ seqK + 2³¹), finite bf16 Q and K of magnitude at most
2¹⁶, finite bf16 V of magnitude at most 2¹⁵ and a finite positive scale,
every complete admitted run writes both outputs at every row. Row i keeps key j
exactly when j < seqK and j + seqQ ≤ i + seqK. Empty rows return zero and
negative infinity. On nonempty rows with κ ≤ 2¹⁰, O and LSE are finite and
within `estimate` of the exact weighted mean and log-sum-exp over the reals.

The unnormalized weight is 2^(c · dot(Q[i], K[j])), with an exact dot product on
the decoded bf16 inputs and c the decoded f32 parameter 9. For 8192 keys, scale
1/√128 (c about 0.1275) and |Q|, |K| ≤ 1, B ≤ 64 and κ ≤ 16.33. The bounds are
0.00941 A + 0.000039 M + 2⁻¹³⁴ for O and 0.00031 + |LSE*|/2²² for LSE (`common_size`). On this
column of the retained prefix, A is the weighted mean of |V| and M is the
maximum of |V| floored at 2⁻¹⁰⁴. -/
theorem causal_attention :
    ∃ d, decodeKernelText text = .ok d ∧ ∀ ℓ, Contract ℓ d →
      (ℓ.prog d).Safe ∧ Realizable (ℓ.prog d) ∧
      (Shape ℓ d → FA4.Out.Values bf16 ℓ d → ∀ (E : Type) (X : Exec _ E),
        FA4.Out.CompleteExecution ℓ d X → X.Admitted → Within ℓ d X) := by
  obtain ⟨d,hd,-,-,all⟩ := causal
  refine ⟨d,hd,fun ℓ hc => ⟨(all ℓ hc).1,(all ℓ hc).2,?_⟩⟩
  exact Proof.output hd hc

/-- For the host launch, the layout can be checked on the four buffers,
the grid dimensions and the section width. The logical key count may
be any prefix of the allocated K and V rows, including zero. The input
checks in `Values` apply to the physical tensors, including their padding. -/
theorem host_attention :
    ∃ d, decodeKernelText text = .ok d ∧ ∀ (x : FA4.Host) (w n : Nat), x.Range →
      n ≤ x.sk → x.sq + 128 ≤ n + 2^31 → x.nh ≤ 65535 → x.nb ≤ 65535 →
      0 < w → w*x.qBlocks < 2^32 →
      let ℓ := grouped x w n
      (ℓ.prog d).Safe ∧ Realizable (ℓ.prog d) ∧
      (FA4.Out.Values bf16 ℓ d → ∀ (E : Type) (X : Exec _ E),
        FA4.Out.CompleteExecution ℓ d X → X.Admitted → Within ℓ d X) := by
  obtain ⟨d,hd,all⟩ := causal_attention
  refine ⟨d,hd,fun x w n hx hn dist hh hb hw fit => ?_⟩
  obtain ⟨safe,live,outputs⟩ := all _ (grouped_contract hd hx hn hh hb hw fit)
  exact ⟨safe,live,outputs (grouped_shape hd hx w hn dist)⟩

open FA4.Out (Values input κ maxV attnO meanAbsV Precision)

/-- A bound using only M for the retained column. Replacing the mean
of the magnitudes with M adds the two coefficients of the O estimate. -/
theorem column_bound {ℓ : KLaunch} {d : KDecoded} {i e h b : Nat}
    (hv : Values bf16 ℓ d) (hn : 0 < kept ℓ i) :
    let n := kept ℓ i
    let M := max (1/2^104) (maxV bf16 ℓ d n e h b)
    let B : ℝ := visits ℓ i
    let K := κ bf16 (1/2^126) ℓ d n i h b
    ∀ o : ℝ, |o - attnO bf16 ℓ d n i e h b| ≤ Precision.bfloat.error B K (meanAbsV bf16 ℓ d n i e h b) M →
      |o - attnO bf16 ℓ d n i e h b| ≤ (9/2^10 + ((69/64)*B + K)/2^17)*M + 1/2^134 := by
  intro n M B K o ho
  have ha : meanAbsV bf16 ℓ d n i e h b ≤ M := FA4.Out.meanAbsV_le hn
    fun j hj => (FA4.Out.le_maxOver (f:=fun j => |input bf16 ℓ d 7 j e h b|) hj).trans (le_max_right ..)
  apply ho.trans
  apply (Precision.bfloat.error_column (visits ℓ i) hv.κ_nonneg ha).trans
  unfold FA4.Out.Precision.error
  simp only [FA4.Out.Precision.bfloat, B, K]
  exact le_of_eq (by ring)

#print axioms host_attention
#print axioms column_bound
#print axioms causal_attention
#print axioms causal
#print axioms examples

end Lachesis.FA4Clc
