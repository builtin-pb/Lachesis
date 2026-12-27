<p align="center"><img src=".github/lachesis-banner.png" alt="Lachesis: proving GPU kernels in Lean" width="720"></p>
<p align="center"><a href="https://p-b-p-b.github.io/blog/2026/lachesis-part-1/">Blog post</a> · <a href="https://x.com/Builtin_Pb/status/2133002259948769389">Announcement on X</a></p>

Lachesis proves that real GPU kernels, FlashAttention-4 among them, are safe, nearly all after edits of ours: no run of them races on memory, does anything PTX leaves undefined (such as an out-of-bounds access), or hangs. For several, it also proves that every output stays within an error bound of the exact result. Such bugs often show up only under rare timings that tests seldom reach, while a proof covers every run.

Lachesis is a formal model of PTX, the language that every NVIDIA GPU kernel compiles to: an exact definition, in the proof assistant Lean, of what PTX instructions may do.

## Kernels we proved

We proved the PTX of one build of each of twenty-two production kernels, all but one of them edited, for every launch that the conditions stated in its theorem allow. For two of them we proved two different sets of edits:

| Kernel | Where it runs | What we proved | Code we proved |
|---|---|---|---|
| FlashAttention-4's causal forward pass with persistent blocks | bf16 training on a B300, head dimension 120 or 128 | safe, and every output within a proven error bound of exact causal attention | edited |
| FlashMLA's sparse attention | vLLM, DeepSeek-V3.2's prefill with a bf16 cache on B300s | safe, and every output within a proven error bound of exact attention over the cache rows that each token lists | edited |
| FlashInfer's gated linear attention (delta rule) | vLLM, Qwen3.6-35B-A3B's prefill on a B300, short prompts mostly (steps that save no state on the way) | safe, and each prompt's outputs and final state follow the layer's recurrence, rounded as the kernel rounds, whatever other prompts share the batch | edited |
| CUTLASS's FP8 matrix multiplication, with two different sets of edits | vLLM's FP8 linear layers on a B300 | safe, and every output within a proven error bound of the exact product | edited |
| CUTLASS's FP8 matrix multiplication | SGLang's FP8 linear layers on a B300 | safe, and every output within a proven error bound of the exact product | edited |
| FlashInfer's 4-bit matrix multiplication | vLLM's NVFP4 linear layers on a B300 | safe, and every output within a proven error bound of the exact product | edited |
| DeepGEMM's grouped FP8 matrix multiplication, in two sizes | vLLM, both products of DeepSeek-V3's experts on B300s | safe, and every output within a proven error bound of the exact product | edited |
| DeepGEMM's Mega MoE on one GPU | vLLM, ZAYA1-8B's expert layer on a B300 | safe, and every output within a computed error bound of the exact layer | edited |
| DeepGEMM's Mega MoE on eight GPUs | vLLM, DeepSeek-V4-Pro's expert layer on eight B300s | safe on all eight together, and every output within a proven error bound of the exact layer | edited |
| DeepGEMM's sparse-attention scores | vLLM, DeepSeek-V3.2's prefill on B300s | safe | edited |
| vLLM's top-k | DeepSeek-V3.2's sparse attention on a B200 | safe, and it picks the 2,048 best scores of each row | edited |
| FlashInfer's Llama 4 expert router | vLLM, Llama 4 Scout | safe, and it gives each token whose expert is on this GPU a place of its own in that expert's list | edited |
| FlashInfer's Llama 4 expert router, a later version that reads the number of tokens on the GPU | FlashInfer, Llama 4 Scout | safe, and it gives each token whose expert is on this GPU a place of its own in that expert's list | edited |
| FlashInfer's DeepSeek-V3 expert router | vLLM and SGLang, DeepSeek-V3 on B300s, up to 256 tokens a step | safe, and it picks each token's eight experts by DeepSeek's rule, up to a proven margin in the scores, and gives the token a place of its own in each one's list | edited |
| FlashInfer's exchange of tokens between eight GPUs | vLLM, a mixture-of-experts model of DeepSeek-V3's shape on eight B300s, when the busiest GPU has 257 to 16,384 tokens | safe on all eight together over any number of calls, whatever the experts answer; each token reaches every GPU that has one of its experts, bit for bit, and gets back the sum of their answers, as the kernel rounds it | edited |
| FlashInfer's all-reduce with RMSNorm | SGLang, DeepSeek-V3's sum after the experts on eight B300s, 75 to 2,048 tokens a call | safe on all eight together over any number of calls; all eight get the same sum, and every output is within a proven error bound of the exact one | edited |
| SGLang's all-reduce, with two different sets of edits | SGLang, Llama 3.3 70B on eight B300s, decode steps of 513 to 1,024 requests | safe on all eight together over any number of calls; all eight get the same bits, a rounded sum of the eight inputs | edited |
| FlashInfer's top-k mask | vLLM's sampling on a B300 | safe over any number of calls, and it keeps each row's top k logits, ties included, and masks the rest | edited |
| FlashInfer's top-k top-p sampler | SGLang on a B300 | safe, and it draws each token with its top-k top-p probability, within a proven error bound, if the random numbers are ideal | edited |
| NVIDIA TransformerEngine's FP8 cast | Megatron-LM's delayed scaling on a B300 | safe, and every FP8 value within a proven error bound of its input, clipped to FP8's range | as shipped |
| NVIDIA TransformerEngine's FusedAdam optimizer | Megatron-LM's default optimizer | safe, and every updated weight within a proven error bound of the exact update | edited |

*Edited* means that we changed the library's code before proving it. Some edits add what PTX's rules ask for, such as a missing fence; others only make the code easier for our model to judge, or fix how each operation rounds, which can change the last bits. An edit does not mean that the shipped kernel fails on a GPU. The proof is about our edited version, which is in this repository, and not about the code that the library ships today. *As shipped* means that we changed nothing. [DETAILS.md](DETAILS.md) counts the edits by kind, and `host.md`, beside each kernel in [`Lachesis/Kernels/`](Lachesis/Kernels/), gives the reason for each and names the orders that our model grants and PTX's text does not.

A proof can follow its kernel to another version of the compiler: moving the finished proof of the Llama 4 router to what a second version of NVIDIA's compiler emits took an AI agent 38 minutes, and then to a third version 8 minutes.

The error bounds assume input values of moderate magnitude. That a kernel never hangs assumes fair scheduling, with all its blocks running at once, which the largest calls of FlashInfer's all-reduce are too big for.

## Checking the model on real GPUs

A proof is only as good as the model it is checked against, so we tested Lachesis on more than 2,000 small programs that we ran on A100, H200 and B300 GPUs or whose behavior PTX's manual states. The model never rules out a behavior our GPUs showed, with two exceptions, both from NVIDIA's compiler: it may fuse a multiply and an add, which the model flags, and it miscompiled a few of the test programs.

Lean's kernel checks every proof of these kernels. Beyond Lean, what you trust is the model and its PTX parser, and that NVIDIA's compiler and GPUs follow PTX, which these tests probe. The model is known to call three faulty test programs clean; none of these proofs relies on one of them, as [DETAILS.md](DETAILS.md) explains.

## Build

Building re-checks every kernel's proof. With [elan](https://github.com/leanprover/elan) installed, it took an hour and a quarter on 16 cores with 80 GB of memory:

```
cd Lachesis
lake exe cache get
lake build Lachesis Kernels evtchk
```

## Prove your own kernel

[GUIDE.md](GUIDE.md) says what a finished proof consists of, and what here can help you or your agent write one: a checker for small programs, a tool that rechecks a file as you edit it, and finished proofs to start from, the smallest for a 15-line kernel.

## Learn more

[DETAILS.md](DETAILS.md) describes each result and its conditions, how to run the tests, the repository's layout, and the model's assumptions and limits. [Lachesis/README.md](Lachesis/README.md) describes the model's design.

## License

Apache-2.0, except the libraries' kernels and some hardware-test sources, which keep their own licenses ([NOTICE](NOTICE)).
