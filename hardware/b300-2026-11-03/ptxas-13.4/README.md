# ptxas 13.4: does it still issue a load before a true default mbarrier wait returns (compile only), November 7, 2026

T270 variant 0 and T287 variants 0–2 issue an `LDS` after a true default (`.acquire.cta`) `try_wait` without waiting on the query, and went stale on B300 (13.3) and H200 (13.2), an outcome PTX's text forbids (S:29940–29942, S:7196–7197). Result: **ptxas 13.4 compiles every one of these exactly as 13.3 does.** Each load still issues with no wait on the query's answer, the T287 hammocks are still if-converted, and no row of the ptxas-versions table changes. So the 13.3 hardware results carry over to 13.4 builds, and nothing needed a GPU run.

**Toolkit.** CUDA 13.4 Update 1, `cuda_13.4.2_linux.run` (4,191,001,977 bytes) from `developer.download.nvidia.com`, md5 `b712b790dfb5ca988d38cbed4d236488` as NVIDIA's `md5sum.txt` lists. `nvcc --version`: release 13.4, V13.4.92, build `cuda_13.4.r13.4/compiler.38855100_0`. Running 13.4 binaries would need an R615 driver; GPU 7 has 610.57.04, so this is compile-only.

**Builds (`sass/`).** On <b300-node>, `nvcc -O3 -std=c++17 -gencode arch=compute_<a>,code=sm_<a>` with 13.3 and with 13.4, for sm_103a, sm_100a and sm_90a. Every build was clean. Each binary's SASS was dumped with its own toolkit's `cuobjdump`.
- `T270-<v>-<a>.sass` and `T287-<v>-<a>.sass`, from `tests/T270/test.cu` and `tests/T287/test.cu` (identical to the filed sources).
- `T516-<v>-<a>.sass`, sm_103a and sm_100a only (sm_90a has no `tcgen05`).
- `ptxas-versions/probe.cu`, every row, into `../ptxas-versions/sass/` (`p-13.4-*`, and `p-13.3-100a-*` for comparison). The rebuilt 13.3 sm_103a rows match the filed ones.

Decoded with `../ptxas-sm100a/sass.py` and `../ptxas-versions/classify.py`.

**Results.**
- **T270, all three architectures.** The 13.4 kernel differs from 13.3's only before the variant dispatch (one predicate register and branch targets, shifting the arms by 0x10). Variant 0: `@!P2 TRYWAIT` (sm_103a 0x0790), then `@!P2 LDS` (0x07a0) with no wait on the query, as 13.3 (0x0780, 0x0790). Variants 1–3 keep their branch or `SEL` waiting on the query (compiler-ordered).
- **T287, all three architectures.** Variants 0–2: `TRYWAIT`, then `LDS` with no wait (sm_103a 0x07c0→0x07d0, 0x0890→0x08a0, 0x08f0→0x0900). The hammocks are still if-converted: `@P0 VIADD` (0x08b0) and `@P0 STS` (0x0910) after the load are the first instructions to wait on the query. Variant 3's branch waits on the query (compiler-ordered), as under 13.3.
- **T516, sm_103a and sm_100a.**
  - Arms 7 and 8 (`.acquire.cluster` `test_wait` and `try_wait`, predicated to lane 0) emit `@!P3 CCTL.IVALL` waiting on nothing under 13.4 as under 13.3. The predicated `CCTL` has not regained 12.9's wait on the query.
  - Under 13.4 the following `LDTM` waits on scoreboard 0. That is the query's operand-read scoreboard (`rb=0`): the `LDTM` overwrites R12, which the `PHASECHK` reads. It waits for the query's dispatch, not its answer, so arms 0, 7 and 8 stay hardware-decided.
  - Arm 6 (standalone `fence.acquire.cluster`) keeps its all-scoreboard `CCTL.IVALL` (compiler-ordered).
- **ptxas-versions probe.** All 12 rows on all three architectures lower under 13.4 exactly as under 13.3, `fence.sc.cta` and `fence.acq_rel.cta` included (`../ptxas-versions/lowering.txt` now has a 13.4 column and an sm_100a section). sm_100a matches sm_103a in every row.

**TMA ordering (13.4.1's release notes list a fixed "missing ordering between `UTMALDG` and `UTMACMDFLUSH`").** `tma/` holds sm_103a SASS from 13.3 and 13.4 for T509 `test-b.cu`, T499 `test-e.cu`, T505, T507, T508 and T515. Every `UTMALDG`, `UTMASTG`, `UBLKCP`, `UTMACMDFLUSH` and `DEPBAR` has the same count, position and control word under both. In T499's captured body the only change is uniform-register naming in `UTMALDG` operands. T509 is byte-identical. So none of these tests' TMA results depend on the fixed issue as far as their code shows.

**Licenses.**
- T270 variant 0 and T287 variants 0–2 are hardware-decided under every ptxas we have (12.9–13.4). The stale outcomes stand as hardware behaviour of that code, and a 13.4 build would not avoid them.
- The ptxas-versions table holds through 13.4 and on sm_100a.

Bug 7062442 (T270/T287, the default `try_wait`-then-load) and bug 7062445 (T516, the predicated `.acquire.cluster` query before `tcgen05.ld`).

**Limits.** Compile only; the release notes for 13.4.1 and Update 1 were not read beyond the line the design session quoted.
