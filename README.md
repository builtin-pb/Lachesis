<p align="center"><img src=".github/lachesis-banner.png" alt="Lachesis: proving GPU kernels in Lean" width="720"></p>
<p align="center"><a href="https://p-b-p-b.github.io/blog/2026/lachesis-part-1/">Blog post</a> · <a href="https://x.com/Builtin_Pb/status/2133002259948769389">Announcement on X</a></p>

Lachesis proves that real GPU kernels, FlashAttention-4 among them, never race on memory, never hang, and never do what PTX leaves undefined, such as reading out of bounds. For most, it also proves what they compute. Such bugs often show up only under rare timings that tests seldom reach; a proof covers every run.

Lachesis is a formal model of PTX, the language that every NVIDIA GPU kernel compiles to, in the proof assistant Lean. You can also check a kernel without proving it: one tool walks a launch through the model and names the first line that goes wrong, and another searches small programs for a run that breaks them.

## Kernels we proved

Twenty-six production kernels, all proved safe. The last column says what else we proved; an error bound is against the exact result.

| Kernel | Used by | Also proved |
|---|---|---|
| **Attention** | | |
| FlashAttention-4, causal forward pass | bf16 training | error bound |
| FlashAttention-4, backward pass | bf16 training | error bound on every gradient |
| FlashAttention-4, attention over a long cached prompt | vLLM, DeepSeek-V3 | error bound |
| DeepGEMM, sparse-attention scores | vLLM, DeepSeek-V3.2 | |
| vLLM, top-k of sparse attention | vLLM, DeepSeek-V3.2 | picks the 2,048 best scores of each row |
| FlashMLA, sparse attention | vLLM, DeepSeek-V3.2 | error bound |
| FlashInfer, gated linear attention | vLLM, Qwen3.6-35B-A3B | follows the layer's recurrence |
| **Matrix multiplication** | | |
| CUTLASS, FP8 matrix multiplication | vLLM | error bound |
| CUTLASS, FP8 matrix multiplication | SGLang | error bound |
| FlashInfer, 4-bit matrix multiplication | vLLM | error bound |
| **Mixture of experts** | | |
| FlashInfer, DeepSeek-V3 expert router | vLLM and SGLang, DeepSeek-V3 | picks each token's eight experts, within a proven margin |
| FlashInfer, Llama 4 expert router | vLLM, Llama 4 Scout | gives each token of a local expert its own place in that expert's list |
| FlashInfer, Llama 4 expert router, a later version | Llama 4 Scout | the same |
| FlashInfer, token exchange between eight GPUs | vLLM, DeepSeek-V3-shaped models | each token reaches its experts and gets back the sum of their answers |
| DeepGEMM, grouped FP8 matrix multiplication, two sizes | vLLM, DeepSeek-V3 | error bound |
| DeepGEMM, Mega MoE on one GPU | vLLM, ZAYA1-8B | error bound |
| DeepGEMM, Mega MoE on eight GPUs | vLLM, DeepSeek-V4-Pro | error bound |
| **Between layers and GPUs** | | |
| DeepGEMM, Mega mHC | vLLM, DeepSeek-V4.1-Flash | follows the layer's formulas |
| FlashInfer, all-reduce with RMSNorm on eight GPUs | SGLang, DeepSeek-V3 | the same sum on every GPU, and an error bound |
| SGLang, all-reduce on eight GPUs | SGLang, Llama 3.3 70B | the same sum on every GPU, bit for bit |
| **Sampling and speculative decoding** | | |
| FlashInfer, top-k mask | vLLM | keeps each row's top k logits, ties included |
| FlashInfer, top-k top-p sampler | SGLang | the right probabilities, within an error bound |
| SGLang, check of drafted tokens | SGLang, speculative decoding | the model's own probabilities, within an error bound |
| **FP8 cast and optimizer** | | |
| TransformerEngine, FP8 cast | Megatron-LM | error bound |
| TransformerEngine, FusedAdam | Megatron-LM | error bound |

**Edits.** We edited all but the FP8 cast before proving them, mostly to add what PTX's rules ask for, such as a missing fence, or to make the code easier to judge. The proofs are about the edited kernels, which are in this repository.

**Cost.** At common sizes, a proved kernel usually takes about 1% longer than the library's, and at most about 5%.

**Moving a proof.** Fourteen times, our AI agents moved a finished proof to a new edit of its kernel, in 0.6 to 3.8 hours each.

[DETAILS.md](DETAILS.md) has each theorem's conditions, what each kernel's edits cost, and the library versions.

## What you trust

Lean checks every proof. Beyond Lean, you trust our model of PTX and its parser, and that NVIDIA's compiler and GPUs follow PTX. We tested the model on more than 2,000 small programs, on A100, H200 and B300 GPUs and against PTX's manual. [DETAILS.md](DETAILS.md) has the results and the model's known gaps.

## Build

With [elan](https://github.com/leanprover/elan) installed, this rechecks the proofs in about 80 minutes on 16 cores, with up to 80 GB of memory:

```
cd Lachesis
lake exe cache get
LEAN_NUM_THREADS=16 lake build Lachesis Kernels evtchk
```

[GUIDE.md](GUIDE.md) shows how to check or prove your own kernel. [Lachesis/README.md](Lachesis/README.md) describes the model's design.

## License

Apache-2.0, except the libraries' kernels and some hardware-test sources, which keep their own licenses ([NOTICE](NOTICE)).
