# One token at a time

DeepSeek-V3.2 has 128 query heads. A B300 sees 32 of them padded to 64 on four ranks, or all 64 local heads on two ranks. The two halves have independent guarantees. Every head of a token shares a 2,048-position table with a count of at most 2,048. Another kernel has already converted request-relative numbers to physical cache slots, compacted the valid ones and written a length. Each cache row is 576 BF16 numbers. The first 512 are both key features and the value. The final 64 are rotary key features only.

A block of 384 threads starts on the token given by its block number. It examines the list 64 positions at a time, with **at least two tiles** even for an empty list. Its warps run different loops.

| Warps | Work and handoff |
|---|---|
| 4–7 | A leader in each warp reads 16 slot numbers. For each group of four it asks the tensor memory accelerator (TMA) for eight 64-feature strips. The slot selects the source, the list position selects the destination. |
| 10–11 | Copy the 64 rotary features separately, eight 16-byte pieces per key. They first wait for the rotary query to leave shared memory, then for the previous rotary multiply to release it. |
| 9 | Eight lanes turn the same indices and length into 64 validity bits. Lane 8 asks the scheduler for another token. |
| 8 | One leader loads the query, copies it to Tensor Memory, then starts the score products QK and the weighted-value products PV. It hands the scores to warps 0–3 and the used stages back to the loaders. |
| 0–3 | Combine the two parts of the scores, mask, update the softmax, write BF16 weights P, rescale accumulated values and signal warp 8. At the end normalize the values, write the maximum and log-sum-exp, and stage the answer for TMA stores issued by warps 0–1. |

For instance, in a tile the second loader takes slots at positions 4–7, 20–23, 36–39 and 52–55. With slot numbers [91, −1, 3, 91] in the second group, strip 2 copies features 128–191 into rows 20–23 of strip 2. The second row gets zeros. Slot 91 is counted twice. The 32 copies per loader may land in any order. Warp 8 counts bytes at two barriers per stage, one for each half of the feature dimension. After three tiles a loader can skip a wholly invalid group of 16 and give the barriers the same credit directly. That leaves old bytes. A valid position never skips. The mask keeps positions below length with nonnegative in-range slots. Padding gets no probability on ordinary finite inputs.

Three shared stages rotate across tokens. Warp 8 issues QK for tile i before PV for tile i−1. This lets warps 0–3 finish reading the scores before they wait for the old P buffer. They keep a running denominator and a vector numerator, changing their common exponential centre on a warp vote. Only the numerator uses BF16 weights. An empty row returns zero and positive infinity for log-sum-exp.

The scheduler can cancel an unstarted block and give its token number to this block. All 330 participants read one shared answer before it can be overwritten. No block reads another block's intermediate data. After a failed cancellation the block drains the stores' shared reads, frees Tensor Memory and ends. The caller keeps each real half and drops any padding. [host.md](host.md) gives the call, [Results.lean](Results.lean) what is computed, and [model.md](model.md) the measured Tensor Memory layout and the remaining limits of the model.
