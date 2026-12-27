# Reading the sparse prefill text

K numbers are lines of the released PTX. S numbers refer to reference/ptx-isa-9.4.txt and D numbers to [SURFACE.md](../../SURFACE.md). The two instructions that used to stop decoding have different resolutions.

1. K4054,4504,5256,5438,5514,5819. Front/Memory.lean:76–89 refuses a strong b128 (S:6857–6858). All have just acquired the response barrier (K4043,4493,5245,5427,5504,5808). Use plain ld.shared.b128 as S:30441–30449 does. D-B128's indivisibility is immaterial because nobody can overwrite inside a read.
2. K4833,4843,4911,4922,4933,4944,4955,4966,4977,4988,5022,5033,5044,5055,5066,5077,5088,5099 and 5150,5161,5172,5182,5192,5202,5212,5222. S:38766–38788,42865–42892,43009–43030,44714–44823. S:44826–44845 expressly permits the floating form on sm_100f from PTX 8.8. The .ws layout is E. Dropping that qualifier gives F with only half the datapaths. For a Tensor Memory A it would also lose the two independent halves of the operand.

## Weight-stationary products

The [B300 record](../../../hardware/b300-2026-12-26/weight-stationary/README.md) gives the lane rule, controls and scope. The two products use different halves of A as follows.

| Product | First half of each D row | Second half of that row |
|---|---|---|
| QK, N = 128 | Q at Tensor Memory lane r against B columns 0–63 | Q at lane r+64 against columns 64–127 |
| PV, N = 256 | Shared P row r against B columns 0–127 | The same P row against columns 128–255 |

In [Step.lean](../../Model/Step.lean), `Mma.dAt` places these halves in lanes r and r+64. `Env.mmaReads` reads both halves of a Tensor Memory A and `Mma.aRow` selects by destination lane. With a shared A the two halves select the same logical row. Reads of old D when enabled and writes of new D use the same placement. The probe also covers both crossed widths and both orders of B.

`MmaKind.wsF16` carries this form through the existing instruction and operand descriptors. Only the accumulator layout distinction reaches the asynchronous issue. Equal dimensions alone cannot identify an accumulator across E and F, so the model grants no accumulator ordering between those layouts. Copy and A pairs keep the ordinary rule (S:41163–41195, D-C4). BF16 into f32 takes the existing B300 path. Four numerical controls support this use of D15 but leave the general arithmetic premise in force.

`Front.tcMma` accepts only group 1 with the implicit B0 discard. The kernel uses literal zero for the zero-column mask. Omission has the same effect. All other masks, including registers, stay refused. The model has no step outside the measured M, N, element types and A order or with nonzero shifts (D229). [The step tests](../../Tests/WeightStationary.lean) decide both sides of the split for both A sources and widths, with and without input D. They also check refusals and pipeline pairs.

From Lachesis, `.lake/build/bin/evtchk --time 5400 --check-s 720 ../litmus/tcgen05/mma-ws-*.litmus` exercises the [lane 16 observation](../../../litmus/tcgen05/mma-ws-layout-e.litmus) and the [reserved descriptor bit](../../../litmus/tcgen05/mma-ws-reserved-bit6-bad.litmus). Both pass on model `e1de2d87`. The search admits 4353.0 at lane 16 in its first execution. Replay exceeded 720 seconds, so this outcome is unchecked. The failed step for bit 6 is checked. The outcome admitted solely by undefinedness is unchecked.

G:145–155 instantiates the two forms with QK compressed in K and doubled in N, and PV with a transposed B. H:529–548 explicitly forges CuTe layouts to generate the addresses. In the pinned FlashMLA tree csrc/3rdparty/kerutils/include/kerutils/device/cuda/sm100/gemm.cuh:84–145,185–240 emits the two instructions. This is evidence for what the caller intends. It is insufficient to settle the interpretation of A on the device.

## Other edits, in order of the released lines

* K15 raises external shared alignment to 1024. D-TF needs 128 guaranteed and the fixed swizzle base needs bits 7–9 clear (S:5474–5517,39920–39963, D-LAY). This preserves the model's existing 0x400 start.
* K302 inserts bar.warp.sync after allocation so all lanes can check the address (D-TL). K318 computes warp×32 shifted by 16 once, folded into the 16 ld/st address definitions K415–432,1153–1958,2290–3611. S:41648–41676, Model/Step.lean:699–712 Env.tcCells.
* K378,676,832,2118,2735,3161,3584,4007 use barrier.sync for counted subsets. The bar.sync shorthand promises CTA alignment (S:26734–26737,26755–26757, D-APART). K313 is whole CTA.
* K853,1150 duplicate the known low register into an immediately discarded high word (D82). Floating add, sub and mul now spell .rn including packed pairs (D-UNF, S:11662–11667).
* Before K1140,2285,4823,5491,5683 bridge generic and asynchronous shared accesses with fence.proxy.async.shared::cta. These are P reuse, O over the last stage, rotary fill to MMA, CLC handle reuse and rotary storage reuse (S:41415–41421,30460–30471, D-CLCF). Before K4007 use tcgen05.fence::before_thread_sync for completed output loads to the freeing warp (D-ORD). At K4072 wait_group.read 0 drains the last O sources on the terminal branch only (D-EXIT).
* Before K4669,4700,4823,5133 fence.release.cta carries preceding fills through the next commit's strong arrival. This orders the fills themselves before reuses. A tracked operation's completion alone only carries that operation (S:7162–7165,7237–7244, D-CR, Model/Model.lean RelPattern and AloneBefore).
* K5611–5612 use mul.wide.s32 like K4123. The original sign extends only the low word of 2048×row (S:9582–9596). At row 1048576 the high bit is set. We found no host bound excluding this in the single-launch contract. This is a width repair for the stated domain, not evidence of a shipped failure.
* K5689–5785 express zero fill with ignore-src. The old fourth operand was 0 or 16 for a 16-byte copy. D57 accepts equality but S:20881–20889 says less. One unsigned comparison slot ≥ pool covers both negative and high signed slots, because 0 < pool < 2³¹. This saves the size selection and temporary registers.

Both the raw family build and the edited text assembled with CUDA 13.3 ptxas -v -arch=sm_103a at 151 registers, 16 barriers, zero stack and zero spill bytes. With nvdisasm -c -ndf, counting addressed instructions except NOP, we get 3039 in the original and 3035 after editing. Keeping nvcc's 0/16 selection and then comparing against zero for ignore-src instead gave 3067. nvdisasm warns of missing indirect-branch relocation information at PC 0x110. These are static counts only. Releases and barrier waits can still cost time.
