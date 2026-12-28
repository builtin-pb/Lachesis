# The call

vLLM's `cooperative_topk_cs8` (082951b789) is **this kernel** as vLLM calls it on a B200 to pick the 2,048 best scores of each row for DeepSeek-V3.2's sparse attention. Its text is edited, in eight places (`edits.patch`, below), so that our front end reads it and it is safe in our model, which orders a few things that PTX's letter does not (What the model orders, below). The claim is of one launch, whose inputs are written before it begins.

vLLM serves DeepSeek-V3.2 on a B200. In each layer of a decoding step an indexer scores every earlier token of every request, and `torch.ops._C.cooperative_topk` picks the 2,048 best a request (`index_topk` 2048). For BF16 scores, k 2048 and 5 to 8 requests, or up to 33 where so many clusters fit on the GPU, it launches `cooperative_topk_cs8`, a cluster of eight blocks for each request.

Files: `H` = `csrc/attention/dsa/topk/cooperative_topk.cu`, `C` = `cooperative_topk.cuh` beside it, `T` = `topk_histogram_4096.cuh` beside it, `I` = `vllm/model_executor/layers/indexer_topk.py`, `S` = `sparse_attn_indexer.py` beside it, `W` = vLLM's workspace manager (`workspace.py`), `D` = DeepGEMM 462baad06a's `csrc/apis/attention.hpp`, `L` = its `deep_gemm/include/deep_gemm/impls/sm100_mqa_logits.cuh`.

`S:` is a line of PTX's text (`reference/ptx-isa-9.4.txt`), and a name such as D-LO a place where our model differs from PTX or chooses a reading (`Lachesis/SURFACE.md`).

| Clause of `Contract` | The call | Host line |
|---|---|---|
| `grid`, `block`, `cluster` | 8 x 8 blocks of 1,024 threads, clusters of 1 x 8 | H:41-49, 157; T:19 |
| `dyn` | 156,416 bytes: the staging layout, 2,048 indices and 128 bytes | H:43, 157; C:280-291, 664-665 |
| `maps` | none: the only attribute is the cluster's shape | H:45-49 |
| `rows_` | 8; four or fewer take clusters of 16, more than 33 clusters of 2, and those between 9 and 33 that do not fit clusters of 4 | H:151-162 |
| `stride_`, divisibility | 164,352: DeepGEMM rounds a row to 1,024 bytes and to whole splits of 384 scores; the kernel's host checks for 8 | D:295-298; H:126-129 |
| `stride_`, bound | the row is as wide as the model's context: 163,840 (`max_position_embeddings`), rounded. vLLM refuses a longer `max_model_len` unless an environment variable allows it. The clause gives 2^26 | S:479-487; `deepseek_v2.py:732`; D:298 |
| `arrays`, `scores` | `rows x stride`, one tensor; PyTorch's blocks are aligned to more than 16 bytes | D:298; H:137 |
| `arrays`, `output` | `rows x 2048` 32-bit words, packed; the op checks the shape only, not the packing | `deepseek_v2.py:1380-1386`; S:516; H:204-206 |
| `arrays`, `lengths` | one 32-bit word a row, contiguous | I:506-527; H:194-204 |
| `arrays`, `workspace` | 1 MiB, enough for 64 rows of 2,048 pairs, at a view of 256-byte alignment | I:20, 547-549; W:203-233; H:145-149 |
| `apart` | four tensors | as above |
| `lengths` | each request's length, at most the context; `scores` gives 2^19, three times that. The kernel takes a negative one for 0 | S:489-514; C:545-548 |
| `scores` | the launch before writes a score for each token that a row has, and nothing behind it; the row was not cleared | L:490-500; D:298 |

**What ran before.** The scoring kernel, on the same stream; this launch sets no early start, so it begins when that has ended (H:40-50). The kernel waits for no other launch, only inside its clusters. The scores are the model's: any bits.

**What the arrays held before.** The output and the workspace: anything. So do the places behind a row's last score. A row's last bulk copy takes up to 14 bytes of them along, as its length is a multiple of 16; a read of such a byte gives some number, two reads maybe two (D-LO), and the kernel uses one only behind a test of the row's length.

**What the bound on the row keeps out.** The kernel has a second way through a long row, which streams it through two buffers and reads it again. A block goes that way only where its eighth of the row is longer than 65,536 scores (C:580-587), so never in rows of up to 2^19 scores. That copy of the code is about half of the text.

# The text

nvcc 13.3's output of the kernel, with the edits of `edits.patch`: the module's other entry and its unused globals are cut, and nothing else is done to it: every edit is in the source. As shipped it is not safe in our model, or not read:

- `E-force-inline`: vLLM's recovery code is kept out of line by five `__noinline__`, and nvcc's output calls it as nine functions; the front end reads no `.func`. The five are `__forceinline__` here, and the compiler writes the code in place.
- `E-one-extern`, `E-module-shared`: one name for the dynamic shared memory, and two flags of a function moved to a helper whose variables are the module's. The front end reads no more; the code does the same.
- `E-nan-bits`: PTX leaves a converted NaN's bits open, so two passes over the scores could disagree on its bin. In rows of more than 16,384 scores the bin now comes from two conversions, of the score and of its negative, each with `.relu`, which makes a NaN the canonical one (S:20109-20114); in shorter rows `min.NaN` with +∞ after the one conversion does it (S:14207-14208). BF16 widens by a shift. PTX does not give the canonical NaN's bits either; the model takes what the machines write, `0x7fff` (T1459), and with its sign 0 a NaN has the top bin. The bins of negative scores begin elsewhere than before, still in the scores' order, so an overflowing bin below 512 is refined by the general search, not by the one that goes by the bin's ends.
- `E-written`: registers set, and the unused fourth word of a struct that the compiler loads whole.
- `E-full-ballot`: all 32 lanes vote, those without a candidate for no (D-WARP).
- `E-strong-stage`: two threads could store different numbers to one slot at once, where a buffer filled from both ends overflows; now by atomic exchanges. PTX's text calls that a race too.
- `E-bound-store`: every store to the output stays in its row's 2,048 places, whatever the threads have read (D-NTA): most by a test, those of the scores above the pivot bin by the mask 8188 on the offset in bytes. With the true counts the mask changes no place.

**What the model orders and PTX's letter does not**. All threads of a block store the same 0 to one word (3482, for one), by PTX's letter a race (S:7116-7119), in our model none (D-SAME). And the setting up of a barrier comes before the signal of a copy issued behind it, which PTX does not say of a signal (D-INIT).

**What the model reads into PTX.** `.relu` "clamps the result to 0 if negative" (S:20113), which leaves open what becomes of -0. The model takes it to +0 (`Lachesis/Front/Compute.lean`), and the kernel needs that: were -0 kept, a score of 0 would fall into the lowest bin, below -∞. A B300 gives +0 in every form used here ([record](../../../hardware/b300-2026-12-27/nan-with-relu/README.md)).

**Time.** This kernel's own time, not a served model's, on a B300 with nothing else running, against the library's build: the mean of 3 to 5 processes, with the least and the greatest.

| Load | As shipped, µs | With the edits |
|---|---:|---:|
| 8 rows of 10000 | 5.7 | +0.8 % (+0.8 to +0.9) |
| 8 rows of 163840 | 11.4 | +0.2 % (+0.1 to +0.3) |
| 8 rows of 524288 | 17.6 | +0.8 % (+0.8 to +0.9) |

In our runs every output was right, rows with NaNs, zeros of both signs and equal scores among them.

**Whose build.** vLLM compiles this kernel ahead of time, so its released wheels and images, but the nightly ones for Rubin, carry the text of CUDA 13.2.1's nvcc, from the shipped source (read from its build files, `.buildkite/release-pipeline.yaml`, `CMakeLists.txt:680-684`; no released binary was opened). The proof is of 13.3.73's text of the edited source; 13.2.78's text of that same source differs from it, names aside, by 50 instructions taken out and 54 put in, and this claim is not of that text, nor of any text of the shipped source.

# Notes

- The bound that keeps a row from being streamed is on its **length** (C:580-587), not on the stride: `stride_` is now 8 ∣ stride ≤ 2^26 (a row's number times it is reckoned in 32 bits), and `scores` has length ≤ 2^19. vLLM's own test (`tests/kernels/test_top_k_per_row.py:1814-1837`) launches this instance with a stride of 1,048,576. Of a model with a longer context than 2^19 (Kimi K3.1, 1,048,576) the claim says nothing for longer rows: they are streamed.
- Rows are query tokens, not requests: four requests with one draft token each make eight rows.
- `E-nan-bits`: as shipped the kernel depends on ptxas for a NaN's bits (the pivot reads scores by a shift, the collection by `cvt.f32.bf16`); on the B300 ptxas makes the conversion a shift (T1478), so the two agree there.
- `E-strong-stage`: the shipped race changes no result: the ends of the buffer meet only when it overflows, and then every block rejects it unread and scans again.
