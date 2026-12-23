<p align="center"><img src=".github/lachesis-banner.png" alt="Lachesis: proving GPU kernels in Lean" width="720"></p>
<p align="center"><a href="https://p-b-p-b.github.io/blog/2026/lachesis-part-1/">Blog post</a> · <a href="https://x.com/Builtin_Pb/status/2133002259948769389">Announcement on X</a></p>

Lachesis proves that real GPU kernels, FlashAttention-4 among them, are safe: no run of them races on memory, does anything PTX leaves undefined (such as an out-of-bounds access), or hangs. For several, it also proves that every output stays within an error bound of the exact result. Such bugs often show up only under rare timings that tests seldom reach, while a proof covers every run.

Lachesis is a formal model of PTX, the language that every NVIDIA GPU kernel compiles to: an exact definition, in the proof assistant Lean, of what PTX instructions may do.

## Kernels we proved

We proved the PTX that the compilers emit for one build of each of nine production kernels, for every launch that the conditions stated in its theorem allow:

| Kernel | What we proved |
|---|---|
| FlashAttention-4's forward pass for Blackwell GPUs | safe, every output within a proven error bound of exact attention, and the output bits deterministic and batch-invariant |
| FlashAttention-4's causal forward pass with persistent blocks | safe, and every output within a proven error bound of exact causal attention |
| vLLM's FP8 matrix multiplication | safe, and every output within a proven error bound of the exact product |
| FlashInfer's 4-bit matrix multiplication | safe, and every output within a proven error bound of the exact product |
| FlashInfer's top-k top-p sampler | safe, and it draws each token with its top-k top-p probability, within a proven error bound |
| NVIDIA TransformerEngine's FP8 cast | safe, and every FP8 value within a proven error bound of its input |
| NVIDIA TransformerEngine's FusedAdam optimizer | safe, and every updated weight within a proven error bound of the exact update |
| SealKV's narrow merge of split attention results | safe, and every merged value within a proven error bound of the exact merge |
| FlashInfer's DeepSeek-V3 expert router | safe, and it picks each token's top eight experts from its four best groups, by the scores it computes |

The error bounds and FlashAttention-4's bit-level results assume input values of moderate magnitude, the bit-level results also that each approximate instruction such as `ex2` computes one fixed function of its inputs, and that a kernel never hangs assumes fair scheduling with all its blocks running at once. Most of the kernels needed small edits, such as added fences and waits or explicit rounding; [`kernels/index.json`](kernels/index.json) gives the reason for each.

## Checking the model on real GPUs

A proof is only as good as the model it is checked against, so we tested Lachesis on more than 2,000 small programs that we ran on A100, H200 and B300 GPUs or whose behavior PTX's manual states. The model never rules out a behavior our GPUs showed, with one exception: a compiler fusing a multiply and an add, which the model flags.

The FlashAttention-4 error bound also holds on the hardware: on a B300, about 200 million outputs, from random inputs to real Mistral-7B activations, all stayed within it, the closest at about half the bound.

Lean checks every proof, running some of their finite checks as compiled code, so Lean's compiler is trusted too. Beyond Lean, what you trust is the model and its PTX parser, and that NVIDIA's compiler and GPUs follow PTX, which these tests probe.

## Build

Building re-checks every proof. With [elan](https://github.com/leanprover/elan) installed, it takes about 50 minutes on a 32-core machine with 64 GB of memory:

```
cd Lachesis
lake exe cache get
lake build Lachesis Sources evtchk
```

## Learn more

[DETAILS.md](DETAILS.md) describes each result in depth, the small kernels we also proved, how to run the tests, the repository's layout, and the model's assumptions and limits. [Lachesis/README.md](Lachesis/README.md) describes the model's design.

## License

Apache-2.0, except the production kernels and some hardware-test sources, which keep their own licenses ([NOTICE](NOTICE)).
