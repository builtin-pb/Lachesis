# Matrix multiplication, sampling and FP8 casting

Four kernels that vLLM, SGLang and Megatron-LM call on Blackwell GPUs, each proved safe, after small edits, on every launch its `Contract` admits, with what it computes and how far that is from exact arithmetic. [DETAILS.md](../../../DETAILS.md) says what each theorem gives and asks.

| Kernel | Claim | What it computes | Error bound |
|---|---|---|---|
| vLLM's FP8 matrix multiplication | `Gemm.claimed` | `Gemm.Result.output` | `Gemm.claim_within` |
| FlashInfer's 4-bit matrix multiplication | `Fp4.claimed` | `Fp4.outputs` | `Fp4.claim_within` |
| FlashInfer's top-k top-p sampler | `Samp.kernel` | `Samp.samples` | `Samp.accurate`, `Samp.random_draws` |
| TransformerEngine's FP8 cast | `Cast.kernel_claim` | `Cast.kernel_output` | `Cast.kernel_accurate` |

Each folder's `Theorem.lean` ends in its theorems and prints their axioms: `propext`, `Classical.choice` and `Quot.sound`, with no `native_decide`. To read a claim, start with the launches it covers: `Contract` in [Fp8Gemm/Contract.lean](Fp8Gemm/Contract.lean), [Fp4Gemm/Contract.lean](Fp4Gemm/Contract.lean), [Sampling/Target.lean](Sampling/Target.lean) and [Fp8Cast/Target.lean](Fp8Cast/Target.lean), each clause beside the line of the host's code that establishes it, or a word that none does.

## Files

| Folder | For | Files | Lines |
|---|---|---|---|
| [Fp8Gemm/](Fp8Gemm/) | the FP8 matrix multiplication | 372 | 41,566 |
| [Fp4Gemm/](Fp4Gemm/) | the 4-bit matrix multiplication | 178 | 23,599 |
| [Sampling/](Sampling/) | the sampler | 90 | 17,143 |
| [Fp8Cast/](Fp8Cast/) | the FP8 cast | 39 | 9,391 |
| [Shared/](Shared/) | what the others build on | 153 | 12,985 |

[Shared/](Shared/) holds the general parts: reading a kernel's text into Lean by proof, following each thread through its phases, and the barrier and buffer protocols. The 4-bit product also imports parts of the FP8 one, and all four use the proof kit, [../Kit/](../Kit/).

## Building

From `Lachesis/`, after `lake exe cache get`:

```
lake build Proofs.Snapshot.Sampling.Theorem
```

or `Fp8Gemm`, `Fp4Gemm` or `Fp8Cast` in place of `Sampling`.
