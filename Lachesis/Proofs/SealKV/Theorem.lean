import Proofs.SealKV.Output

/-!
# SealKV's split-KV merge on B300 (narrow entry): safe, and each output column within a stated error

**What is proved.** `narrow_merge`: the front end decodes the kernel's PTX, and for every launch the contract admits
(`Contract`), the program is safe (`Prog.Safe`: no admitted execution races, faults or hangs), some complete run has
an admitted execution, and `NumericClaim` holds. `NumericClaim` is per column. In every complete admitted
execution, for each split row and each column e < 128 whose inputs meet `NumericInputs` with magnitude bound M, the
column's two output bytes end with one BF16 word w, from a single non-initial write that is coherence-last at both
bytes and the only value reads of them can return; w is finite, and

    |w − exactMerge| ≤ epsO(n) · max(M, 2⁻⁸⁰) + floorO,

where n is the row's piece count. The bound is absolute and scales with M; the percentages below are this error
divided by M, at its tightest the column's largest contributing partial magnitude.

**The reference.** `exactMerge` is the exact merge over the reals of the words the split decoder stored, so the bound
measures the merge's own arithmetic, not the error in producing the partials. Piece j has weight wⱼ = 2^Lⱼ for its
stored base-two LSE Lⱼ, or 0 when Lⱼ is −∞ (a masked piece), and the reference for column e is Σⱼ wⱼ Oⱼ[e] / Σⱼ wⱼ
over the stored f32 partials Oⱼ; it is 0 on an all-masked row.

**The bound's terms.** Let u = 2⁻²⁴ (f32's unit roundoff), b = 2⁻⁸ (BF16's) and γ = (1 + 20u)ⁿ − 1. Then

    epsO(n) = (1 + 2γ/(1 − γ)) (1 + u)² (1 + b) − 1,    floorO = (1 + b)·2⁻¹⁵⁰ + 2⁻¹³⁴.

Each piece's update is charged 20u, which covers 17u for its weight (the rounded LSE subtraction and the
`ex2.approx.f32` exponential) and at most 1.01u each for the incoming multiply and the fused update. 2γ/(1 − γ)
carries those through the numerator and the denominator, and (1 + u)²(1 + b) charges the final reciprocal, multiply
and conversion to BF16. floorO covers subnormal rounding in that last multiply and conversion, and the floor 2⁻⁸⁰ on M
absorbs the loop's absolute subnormal allowance. The bound has slack: it charges both factors of an update although an
unmasked update has at least one exact factor of 1 (`centered_weight_exact`), charges masked pieces, adds the
numerator's and denominator's errors, and gives the denominator the numerator's incoming-product allowance. In
`Sample.lean`, where M is 1, the BF16 term b·M is twice the half-spacing 2⁻⁹ of BF16 words near the result 11/15. With
M ≥ 2⁻⁸⁰ the bound is 0.392%·M + floorO at 5 pieces, 0.394%·M + floorO at 13 and 1.378%·M + floorO at 4096, of which
BF16's own rounding is 0.391%·M.

**The kernel.** `kernels/sealkv-reduce.ptx` is `sealkv_reduce_kernel` from SealKV
(`Dao-AILab/sealkv-kv-quant-inference` commit c8b0bc8, `sealkv/csrc/k4v4_decode.cu:1360–1407, 1584–1586`), compiled by
NVCC 13.3.73 with `-O3 -fmad=false` for `sm_103a`. The file is this entry's PTX from the compiler's output, without the
DWARF debug sections and with one debug file path made repository-relative. One warp per row merges the split decoder's
stored f32 partial outputs and base-two LSEs into a BF16 output row. The claim covers this narrow `sm_103a` entry only.
The upstream launcher picks it when `SEALKV_REDUCE_WIDE=0` or when `num_sms() * NWARP / (B * Hkv) < 12` in integer
arithmetic; the three wide variants (`<8>`, `<4>`, `<2>`), `sm_100a` builds and fast-math builds are outside the claim.

**Float arithmetic.** `-fmad=false` marks every float `add`, `sub` and `mul` `.rn` and leaves no fusing to the compiler, so
the source spells the merge loop's five accumulations `fmaf` (the edit E-fmaf, `kernels/index.json`); ptxas 13.3's
code is that of the unedited source built without the flag. The proof takes `ex2.approx.f32` within PTX's 2 ulp
(S:13457–13458) and `rcp.rn.f32` as correctly rounded.

**The launch** (`Contract`, with `sh` giving the batch count B, the split decoder's warp count W and the cache slot
count). A B300 launch of ⌈rows/8⌉ one-dimensional CTAs of 256 threads, no dynamic shared memory and scalar
arguments, with rows = B · Hkv · R for Hkv KV heads and R query heads per KV head (`rowShape`), and grid and slot
arithmetic that fits signed 32 bits (`gridRange`, `warpRange`). The buffers `Op [2W,R,128]` (f32), `Lse [2W,R]`,
`PTab [B,Hkv,4]` and the BF16 output `O [rows,128]` must be allocated and aligned, with O apart from every buffer the
merge reads. The decoder's bytes are premises: the sequence-length and slot words a launch uses, each live batch's
piece-table entry, each split row's LSE words and the partials of its unmasked pieces must be written, and each table
entry must select warps and a parity among the W the decoder ran (`pieces`). Rows that are not split, those with fewer
than two pieces or in a batch whose length is not positive, keep whatever bytes they hold: the merge writes none of them
(`non_split_preserved`), and they have no error claim.

**The premises on values** (`NumericInputs`, per row and column): at most 4096 pieces; every unmasked piece has a
finite LSE and a finite partial with |Oⱼ[e]| ≤ M ≤ 2¹⁵; and the unmasked LSEs differ pairwise by at most 32, so
the weights' arguments round within the range the proof covers. Rows whose unmasked LSEs spread further have no
error claim.

**What is trusted.** Lean's kernel, the model and front end (the modules `Lachesis/trusted.txt` lists), and Lean's
compiler for the finite `native_decide` checks, which `#print axioms` lists beside `propext`, `Classical.choice` and
`Quot.sound`. "No hang" assumes D-FAIR: the launch's CTAs are co-resident, scheduling is fair, and a waiting read
eventually sees the coherence-last write. `Sample.lean` checks a two-CTA launch with five pieces per row, one of them
masked, and bounds a nonzero result against the exact value 11/15.
-/

namespace Lachesis.SealKV

open Front

/-- Safety, a complete admitted execution, and `NumericClaim` for each launch in `Contract`. -/
theorem narrow_merge :
    ∃ d, decodeKernelText text = .ok d ∧ ∀ ℓ sh, Contract ℓ d sh →
      (ℓ.prog d).Safe ∧ Realizable (ℓ.prog d) ∧
      NumericClaim ℓ d := by
  obtain ⟨d, hdec, h⟩ := merge
  refine ⟨d, hdec, fun ℓ sh hc => ?_⟩
  obtain ⟨safe, complete⟩ := h ℓ sh hc
  exact ⟨safe, complete, merge_numeric hdec hc⟩

#print axioms narrow_merge

end Lachesis.SealKV
