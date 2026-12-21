# FlashAttention-4

Start with [`host_attention` and `attention`](Theorem.lean) for the launches, the error bounds and the assumptions on values; [`FA4.claim`](Theorem.lean) is the kernel's claim (`KernelClaim`). [`claim`](Output/Proof.lean) combines [safety](Statement.lean), a complete admitted execution and the output proof.

## Safety under D-UB

[`Book.next` and `Book.retire`](Flow/Next.lean) isolate the one instruction whose progress uses the value of a shared load. The [path certificate](Flow/Cases.lean) checks that a deallocation falls through to a silent path to exit. A faulted meeting can also retry, with its operands unchanged.

[`Warp.ordinary_of_inputs`](../Kit/Warp/Retry.lean) uses the [meeting cut](../Kit/Warp/Cut.lean) and the arrivals at returned waits to rule out a supplier past a failure, including a retry with conflicting addresses. The resulting ordinary failure contradicts the [allocation agreement](Allocator/Agreement.lean) and next-step proof for admitted runs.
