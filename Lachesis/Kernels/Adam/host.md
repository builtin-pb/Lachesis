# The call

TransformerEngine's `FusedAdam` (0e5243c54c, Apache-2.0), which Megatron-LM takes as its default optimizer, launches **this kernel** when gradients, parameters and moments are all FP32 and no tensor has 2³¹ − 1 numbers or more. Its text is edited: 52 rounding marks (`edits.patch`), so that PTX fixes each rounding and an error can be bounded. The claim is of one launch, whose inputs are written before it begins.

One launch is not one `optimizer.step()`. It updates at most 320 chunks of 65,536 numbers, wherever in a tensor they begin; the tensor of the recorded launch, 132,120,576 numbers, alone takes seven.

**Left out**, each another kernel: BF16 parameters, with or without FP32 master weights; the capturable kernels, whose learning rate is on the device; tensors of 2³¹ − 1 numbers or more; TransformerEngine's other optimizers. Left out too is the error that one step hands to the next, and that of the host's bias corrections, which the claim takes as given.

Files: `build_tools/utils.py` and `setup.py` are at the root of NVIDIA/TransformerEngine at `0e5243c54c5b0380165edfc07a3a520a52cd695f`; CMake is `transformer_engine/common/CMakeLists.txt`, the CUDA files are in `transformer_engine/common/multi_tensor/`, and the Python optimizer files in `transformer_engine/pytorch/optimizers/`.

`S:` is a line of PTX's text (`reference/ptx-isa-9.4.txt`), and a name such as D-LO a place where our model differs from PTX or chooses a reading (`Lachesis/SURFACE.md`).

## The image and the text

A B300 (compute capability 10.3, `Env.b300`) loads the **sm_100 cubin** of this kernel in the default CUDA 13 build. `setup.py:49,65` passes `cuda_archs()` to CMake. With no `NVTE_CUDA_ARCHS` override, `build_tools/utils.py:427–437` selects 75, 80, 89, 90, 100 and 120. CMake:89–120 puts 100 in the generic list and 100a and 103a in the architecture-specific list. Lines 279–281 place `multi_tensor/adam.cu` in the generic group. Lines 390–409 emit `--generate-code=arch=compute_100,code=sm_100` for that group, the only image with major version 10. The 103a option at lines 411–431 applies to the other group. CMake disables automatic architecture flags at 457–460. The generic PTX target runs on 10.3 under S:47975–47992 (`PTX.Target.Runs`). This identifies the default build from source, without examining an installed wheel.

`kernel.ptx` is the device instantiation from the production set's index's `te-fused-adam`, recompiled for that target. The extracted translation unit uses `multi_tensor_apply.cuh:17–28,30–31,38–44` and `adam.cu:15–20,22–27,294–381` verbatim, with standard and CUDA headers, namespace closures and an explicit instantiation as dispatched at `adam.cu:716–728`. No host code runs in the extraction. CMake:9,54–70,434,756–760,802–810 give the language, GNU flags, fast math and relaxed constexpr. To reproduce the text with NVCC 13.3.73, set `TE` to the pinned checkout and `ADAM` to this directory, both absolute paths. Run in an empty temporary directory.

```bash
mt="$TE/transformer_engine/common/multi_tensor"
{
  printf '#include <%s>\n' assert.h cstdint type_traits cuda_runtime.h
  sed -n '17,28p;30,31p;38,44p' "$mt/multi_tensor_apply.cuh"
  sed -n '15,20p;22,27p;294,381p' "$mt/adam.cu"
  cat <<'CU'
} }
using namespace transformer_engine::multi_tensor_adam;
using F = AdamFunctor<float, float, float, float, int32_t>;
template __global__ void multi_tensor_apply_kernel<TensorListMetadata<4>, F,
    float, float, float, float, float, float, adamMode_t, float>(
    int64_t, volatile int *, TensorListMetadata<4>, F,
    float, float, float, float, float, float, adamMode_t, float);
CU
} > te-fused-adam.cu
nvcc -ptx -std=c++17 --expt-relaxed-constexpr -O3 -DNDEBUG -Xcompiler=-fPIC,-fno-jump-tables,-fno-reorder-blocks-and-partition -Xfatbin -compress-all --compress-mode=size --threads 1 --use_fast_math -arch=sm_100 -o kernel.ptx te-fused-adam.cu
sha256sum kernel.ptx
patch -p1 < "$ADAM/edits.patch"
cmp kernel.ptx "$ADAM/kernel.ptx"
```

Before the patch the SHA-256 is `324773574b4b9775607090a25276da2227b5789308288b6710675675253de788`. The one edit, **E-mark-rn**, spells out round-to-nearest-even on 8 adds, 12 subtracts and 32 multiplies. PTX permits contracting unmarked operations (S:11663–11667,11777–11781,11893–11897). D-UNF makes the marks necessary for a kernel claim. The 24 explicit fused multiply-adds, 24 approximate divides, 8 approximate square roots and the flush-to-zero modifiers stay as compiled. Both `bra.uni` at lines 258 and 375 are unguarded branches to labels, so their uniformity is automatic (S:26346–26353, D-UNI). The proof is for the marked text.

**The shipped machine code does fuse.** ptxas 13.3 for `sm_100` makes 32 fused multiply-adds of the unmarked text and 24 of the marked one: the eight more are the last step, `p - rate * update`. So the bounds here are not proved of the code that a B300 loads today.

**Time.** This kernel's own time, not a served model's, on a B300 with nothing else running, against the library's build: the mean of 5 processes, with the least and the greatest.

| Load | As shipped, µs | With the edits |
|---|---:|---:|
| 20971520 numbers | 106.8 | −0.1 % (−0.1 to −0.1) |

## What the host gives

The non-capturable FP32 path gathers the four lists and calls the optimizer at `fused_adam.py:794–798,851–866,960–966`. `adam.cu:643–684,715–728` selects the four-list functor here with FP32 gradients, parameters and moments. The caller must provide FP32 moments throughout this instantiation. The host checks each pair's type and takes the first pair's type for dispatch. `multi_tensor_apply.cuh:17–31,38–44,62–70` gives the by-value metadata layout in argument 2. Four rows of 36 pointers precede 36 lengths, 320 slot bytes and 320 chunk numbers. The unused slots, padding, start tensor number and unused overflow pointer are free.

| Clause in Contract.lean | Host evidence and scope |
| --- | --- |
| `cluster`, `grid`, `block`, `maps` | `multi_tensor_apply.cuh:18–19,82–93`, `adam.cu:18–19,724–728` launch a one-dimensional grid with one block per occupied table entry, at most 320, 512 threads per block, plain arguments, no tensor maps and no clustering directive or attribute. The implicit cluster is 1×1×1 (S:1681–1685). |
| `mode` | `fused_adam.py:123,174,861` passes 0 for L2 or 1 for AdamW. See `adam.cu:22–25,351–368,728`. |
| `chunkSize` | `multi_tensor_apply.py:31–34` supplies 65,536. The theorem allows 1 through 2³¹ − 2048 to keep the signed loop increment in range (`adam.cu:329,336,372`). The C entry takes an int at line 1043 and can exceed that bound. |
| `work`, `unique` | `multi_tensor_apply.py:21–29` filters empty tensors. `multi_tensor_apply.cuh:18–19,67–114` assigns each chunk once, with its first element inside the tensor. A full block table can split a tensor between launches. Its next chunk continues in slot zero. |
| `small` | `adam.cu:620–628,687–700,715–728` switches to 64-bit indexing if any tensor reaches INT_MAX. `multi_tensor_apply.cuh:68` records the gradient's count. |
| `tensors`, `disjoint` | Caller obligations for all four views in each used slot. `multi_tensor_apply.cuh:68–70,103–106` copies pointers. `adam.cu:314–324,337–341,373–376` reads all four views and writes the last three in place. `fused_adam.py:460–461` initializes both moments. Capacity, four-byte alignment, initialization and mutual disjointness of these views are assumed. The launcher does not check them all. |

The front end also requires `KLaunch.Admits` for every claim, including launch dimensions, compatible device, argument sizes and disjoint allocations. `Values` is a separate hypothesis for the numeric result only. The host passes seven FP32 scalars at `adam.cu:637–641,727–728`, including the two bias corrections, each 1 if disabled. Their rounding on the host lies outside this device step.
