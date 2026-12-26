# The call

FlashAttention-4's causal forward pass (b038b4974f26) is **this kernel** as `flash_attn_func(q, k, v, causal=True)` calls it on a B300 in bf16. Its text is edited (`source.patch` and `bra.uni` in the text, below), so that it is safe in our model, which orders a few things that PTX's letter does not (What the model orders, below). The claim is of one launch, whose inputs are written before it begins.

The call is on a B300, in bf16, with a head dimension of 128 (or 120), more than 128 query rows and as many key heads as query heads: a training step's forward pass, or any call that asks for the log-sum-exp (`return_lse=True`). At its defaults the host then compiles this kernel, a block for each tile, tiles handed out by cluster launch control.

`S:` is a line of PTX's text (`reference/ptx-isa-9.4.txt`), and a name such as D-LO a place where our model differs from PTX or chooses a reading (`Lachesis/SURFACE.md`).

Files, under `flash_attn/cute/`: `I` = `interface.py`, `G` = `config.py`, `F` = `flash_fwd_sm100.py`, `T` = `tile_scheduler.py`, `U` = `utils.py`, `D` = `cute_dsl_utils.py`. `H` = the host's half of the same compilation, as CuTe DSL lowers it (`CUTE_DSL_KEEP=ir-debug`), which shows the launch's arguments in order. `call.py` makes the host's own call without a GPU; the text it gives is, line for line, the one that the host compiled on a B300 when we timed it there, and so is the edited one.

| Clause of `Contract` | The call | Host line |
|---|---|---|
| `arch` | a B300: device capability 10.3, for which CuTe DSL compiles to `sm_103a`. On a B200 the host compiles another text, with powers of two and row maxima in software | I:114-131; G:451-457, 544-585 |
| the text | bf16, dense, causal: cluster launch control by default; two Q stages above 128 rows; no packed heads where Q and K have as many; no two-block cluster, for a causal mask; the log-sum-exp is there where a gradient is asked for or `return_lse`. Compiled for eight calls, the text was the same for 1 to 40 heads, 129 to 131,072 rows, head dimensions 120 and 128, and with or without a gradient | G:882-952, 1601, 712-714, 790-822; I:857-862, 1257-1322 |
| `grid` | tiles of 256 rows, by heads, by sequences | F:888; T:635-651 |
| `block`, `cluster` | 512 threads; no cluster given | F:1066-1072 |
| `dyn` | 232,448 bytes, the size of `SharedStorage` | F:952-998; H |
| `sizes`, not zero | with no query or no key the host fills the outputs itself; zero sequences too | I:870-880 |
| `sizes`, 120 or 128 columns | a head dimension is a multiple of 8, and 16 threads of it are padded together: 120 and 128 give one text, 112 another | I:134-151, 814-816; G:185-190 |
| `words` | the scheduler's `Int32`s. Keys or queries within 256 of `2^31`, 480 GiB to a head, are left out. `2^31` tiles are more than 60 TiB of output. `group` times the tiles of a head stays below `2^31` but for calls with millions of queries to each key, which are left out | T:575-590 |
| `lengths`, `lse`, parameters 0 to 4 | the shapes of Q, K, V and the output, unread but for the rows of Q and K; the log-sum-exp's address, shape and strides | F:525-548; H |
| `lse`, `outputs`, packed | both are allocated by the host, for this call: `torch.empty` | I:841-862; `flash_attn_func` takes no output, I:3847-3872 |
| `outputs`, apart | fresh memory: no live tensor shares it | the same |
| `maps` | four maps, dimensions and strides the tensors', in the order column, row, head, sequence; 64 by 128 to a copy, swizzled within 128 bytes | F:749-800, 858; H |
| `maps`, the strides | any that torch has, multiples of 16 bytes, the columns adjacent; else the host copies the tensor first, but for a dimension of size one, whose stride it lets pass (left out where it is no multiple of 16 bytes) | I:685; D:75-99 |
| `inputs` | the caller's tensors | see below |
| `schedule` | parameters 14, 15, 17, 26. `group`: all heads of all sequences where there are at most 333 tiles; else the greatest power of two whose keys and values keep within 50 MiB, or 1. The contract takes any | T:575-618; G:955-1006; H |
| `dividers` | parameters 18, 20, 22, 24: CuTe DSL's `FastDivmodDivisorV2`, whose promise the clause is. The library is compiled; the form of its numbers is read from the kernel's own division (`kernel.ptx:257-288`), and the quotients of 105 pairs up to `2^31 - 1`, compiled for the CPU, came out right | T:593-604; H |

**Free.** The scale, parameter 9 (`softmax_scale · log₂ e`, U:246-258; I:817-822), and what is not read: 2, 3, 10 to 13, 16, 19, 21, 23, 25, 27 to 29.

**What ran before.** Whatever made Q, K and V, on the same stream. The host launches this kernel with programmatic start off (H: `programmatic_stream_serialization_allowed` 0), so it starts when they have ended, and nothing is started before its end.

**What the host does not establish.** That every row of Q, K and V is written: a tensor of `torch.empty` that nobody filled would break `inputs`; PTX gives such bytes some constant value, where our model lets each read see another (D-LO). And a reading of the model that the host does not ask for: that the blocks all run at once (D-FAIR), where a GPU runs some 148 of them at a time and starts, or cancels, the others as these end; no block of this kernel waits for another.

**Left out.** Fewer than 129 query rows, grouped heads, no log-sum-exp, other head dimensions and formats, a mask or score function, sequences of different lengths, more than 65,535 heads or sequences, inputs repeated by `expand` along a dimension: other texts. Inputs whose rows overlap in memory (`unfold`): the model's maps have no meaning for them. A B200: another text.

**The model.** `tcgen05.ld.red`, by which this text loads scores and takes a row's maximum at once, is read by the front end as a load, then `max.f32` over its registers, as a B300 ran it.

# The text

What FlashAttention's source with `source.patch` compiles to, by the host's options and one more, `nvvm-options=-fma=0`, which spells the rounding of every float operation. One edit is made in the text, `bra-uni`: the 50 guarded `bra.uni` of CuTe DSL's wait loops, whose guard is a lane's own `try_wait` answer, are `bra`: `.uni` promises that a warp's lanes agree on it (S:26346-26347), which PTX does not say of the answers (S:29886-29891), and a claim admits none (D-UNI). The script that compiled it names one machine's paths and is not kept here. Lines are of `kernel.ptx`; pull requests are FlashAttention's.

| Edit, in the source | In the text | Why |
|---|---|---|
| `flash_fwd_sm100.py`: one `setmaxnreg` for the last four warps, before they part, for one in each one's code; in builds with one Q stage the same for warps 4 to 7 | 238 | PTX: all warps of a warpgroup execute the same one, else undefined (S:46453-46457) |
| `tile_scheduler.py`: the coordinates of a cancelled block are read under a guard, and are 0 where none was cancelled. The guard is on the instruction, in inline assembly: around it, a branch does not hold, since the compiler moves the query out | 363 and on, 15 | PTX: undefined after a failed request (S:30511-30512). The 0 is for the model: the kernel goes on to compute with them before it leaves its loop, and a register that nothing wrote is an error (D82) |
| `pipeline.py`: before a stage of shared memory is filled again, a wait for its last fill | 547 and on, 7 | PTX: two copies to one place, which nothing orders, race; the products' commit, for which the kernel waits, orders what the products read, and not the fill before them (S:7240-7244). The seventh, at the loader's end (1023), is not needed: the wrapper has no other place. In a cluster of two, which this kernel has not, it covers the leader's fills alone |
| `flash_fwd_sm100.py`: `tcgen05.wait::ld` after reads of Tensor Memory, before their place or their registers are used again. For the output it is pull request 3008; for scores and rescaled sums it stands beside the wait for the stores | 3040, 4204, 4903; 5559, 5794; 6185, 6572 | PTX: S:41399-41405. A load and a later store of one thread are ordered by PTX (S:41193-41195), but the scores fill twice the columns that the probabilities take |
| `flash_fwd_sm100.py`: a proxy fence after the wait for a store's reads, before its staging is written again | 333, 337 | PTX: `.read` waits for the reads alone (S:23095-23100), with no fence of its own |
| `pipeline.py`: `tcgen05.fence::after_thread_sync` after the waits, and `::before_thread_sync` before the arrives, of the pipelines between the products and the warps that use Tensor Memory: pull request 3300, as it stands | 9 of the 21 after-fences, 12 of the 15 before-fences | PTX's patterns have them (S:41255-41265); that their absence is a race is the model's reading (D-ORD) |
| the same where 3300 has none: after the wait for the queries, keys and values (`pipeline.py`), after the wait inside a product's assembly (`blackwell_helpers.py`), after the named barrier before a rescale, and before the warp's own barrier when the last probabilities are stored (`flash_fwd_sm100.py`) | the others | the same |
| `-fma=0`: `.rn` on every addition, subtraction and product | 21 | the claim's form: PTX lets the compiler fuse unmarked ones (S:11662-11667), D-UNF. The option also splits two operations that CuTe DSL had fused by itself, in the log-sum-exp |

**What the model orders and PTX's letter does not**, as shipped. The 32 lanes of a warp store the same bytes of the result (314-316, 329-330), by PTX's letter a race (S:7116-7119), in our model none (D-SAME). The answer to a request is read behind the wait for it with no proxy fence, as in PTX's own example (S:30441-30449; D-CLCF). And `bar.warp.sync` orders a warp's lanes with each other (S:26861-26863); that one lane's arrive behind it then speaks for them all to another warp (3044, 3056, and twice more) is our reading (D-BW). Two more orders are our reading: a commit's signal hands on the products that it reports (D-CR), and a barrier's setting up comes before the signal of a copy issued behind it (D-INIT). DETAILS.md names the other departures that the claim rests on.

**What they cost: less than 1 %, no more than the noise.** On a B300 that others were using too, FlashAttention's own calls, the shipped source against the edited one, launched in turns in random order; and a second process of the shipped one, to show the noise. Medians of 500 rounds of about 30 ms (the middle half of them lies within 4 % for the first two calls, 7 to 14 % for the others):

| Call: sequences, heads, queries, keys | shipped, ms | edited / shipped | shipped / shipped |
|---|---|---|---|
| 4, 32, 4,096, 4,096 | 0.66 | 0.995 | 0.989 |
| the same, with scores that grow, so that sums are rescaled | 0.61 | 0.995 | 0.990 |
| 8, 32, 1,024, 8,192 | 1.32 | 0.995 | 0.989 |
| 1, 16, 32,768, 32,768 | 5.64 | 0.990 | 0.991 |
| 16, 32, 512, 512 | 0.115 | 1.005 | 1.006 |

By ptxas 13.3, with the text's `.version` lowered to its 9.3: 128 registers and no spill, as shipped; 4,344 instructions, then 4,480, of which 35 are more `NOP`s, to which the fences and waits of `tcgen05` compile.

**The numbers.** At four of the calls (not the longest) the outputs of both were held against attention in double precision on random inputs: the output's greatest error is the same to every digit printed (0.0031 of V's greatest magnitude at the worst), the log-sum-exp's within 9e-5 where rows are rescaled and 3e-6 else.

**Needless today,** though the old texts had them: no cache hints, since the front end reads them; one lane, not 32, for the stores of the output (D-SAME, above); `.maxnreg`, which the model does not read; fences beside the allocation and the freeing of Tensor Memory, which the model orders without them.
