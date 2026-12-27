# Sparse prefill, December 27

[Output](run-me-results.txt) of one run on shared GPU 4, NVIDIA B300 SXM6 AC, 148 SMs. Other jobs held memory there with no reported compute load. [Results and build](../../../Lachesis/Kernels/SparseAttention/compare.md) · [Host](../../../Lachesis/Kernels/SparseAttention/compare.cu).

From the directory containing `repo` and the build directory `work`, with only that GPU visible, the recorded invocation was

```sh
( date; sha256sum work/compare work/shipped.ptx repo/Lachesis/Kernels/SparseAttention/kernel.ptx; timeout 300 nice -n 19 ./work/compare --gpu work/shipped.ptx repo/Lachesis/Kernels/SparseAttention/kernel.ptx; rc=$?; echo "compare exit $rc"; date; exit "$rc" ) >>run-me-results.txt 2>&1
```

The hashes identify this build. Fresh nvcc invocations can rename unused globals. Each comparison poisons the three output buffers differently before the two launches. Count −1 denotes a cycle through the six counts by token. The third call runs the edited text with only token zero switched from empty to one valid slot or from nonempty to empty. Head zero must change in all three arrays and other tokens must stay byte-identical.

The CPU check uses the stored BF16 inputs and double-precision softmax, counting each occurrence. Absolute tolerances are 0.01 for values and 0.001 for maximum and log-sum-exp. Empty rows require zero values, negative infinite maximum and positive infinite log-sum-exp. CUDA event intervals exclude transfers and four warmups per text. Each pair reverses the previous order.
