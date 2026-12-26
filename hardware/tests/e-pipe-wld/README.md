# E-pipe-wld

This is a compile-only price of the kernel edit E-pipe-wld. It does not select, reserve, initialize, or touch a GPU, and it never connects to another machine. The orchestrator runs it on a cluster node with CUDA 12.9–13.4 installed. The edit is recorded in the first release's `kernels/index.json` (the `E-pipe-wld` fix in fa4-1cta's and fa4-clc-causal's entries).

**The edit.** D24 omits PTX's `tcgen05.ld` → `tcgen05.st` pipelined pair (S:41195), and reading a load's result orders nothing (S:41400–41405), so a store into the Tensor Memory cells an earlier load read races unless `tcgen05.wait::ld` comes between (`Composed.D12.war_hazard_races`). fa4-1cta's and fa4-clc-causal's O-rescale loads 16 columns, multiplies them and stores them back to the same address with no wait: 16 sites in each kernel (fa4-1cta lines 4238, 4264, 4290, 4316, 4342, 4368, 4394, 4420, 4468, 4494, 4520, 4546, 4572, 4598, 4624, 4650; fa4-clc-causal lines 5947, 5973, 5999, 6025, 6051, 6077, 6103, 6129, 6178, 6204, 6230, 6256, 6282, 6308, 6334, 6360), and none in any other kernel. The edit puts `tcgen05.wait::ld.sync.aligned;` at the start of each such store's line, so no line number moves. Each store is `.sync.aligned`, so the warp is converged there and the `.aligned` wait may go there too.

**Why it should be free.** Each store already depends on its load's registers through the multiply, and ptxas compiles `tcgen05.wait::ld` to a NOP that waits on nothing (T359, T627, T628); E-tcld-wld's two waits in fa4 gave identical non-NOP SASS (T1397). But T359 also saw ptxas move `tcgen05.ld` across stores, so the scheduling may change; this test measures it.

**Files.** `src/` holds the two kernels as `kernels/in-scope/` has them at the commit that adds this directory; `edited/` holds them with the edit. `go.sh` first checks that the edited files differ from `src/` only by the inserted wait at exactly the census sites, recomputing the census (a `tcgen05.st` to the address register of an earlier `tcgen05.ld` with no `tcgen05.wait::ld`, label, `bar.sync` or `ret` between), and that the edited files have no such site left.

**Running.** From this directory:

```sh
bash go.sh
```

For each ptxas version (`VERSIONS`, default `12.9 13.0 13.1 13.2 13.3 13.4`) and architecture (`ARCHS`, default `sm_100a sm_103a`), it compiles both variants of both kernels with `ptxas -v -arch=<arch>` (default `-O3`) and dumps their SASS with `cuobjdump -sass`. The kernels target `sm_103a`; for `sm_100a` both variants have their `.target` line alone rewritten. The CUDA root of version `v` is `$CUDA_ROOT_<v with _ for .>` if set (for example `CUDA_ROOT_13_4`), else `$CUDA_PREFIX<v>`, default `/usr/local/cuda-<v>`; a version without `ptxas` there is skipped and reported as not built, and a failed compile is reported with its exit status. `OUT` chooses the output directory (default `out/`, which is not committed: its listings and logs go to the hardware record).

**What it reports** (`summary.md`, `result.json`), per kernel, version and architecture, as T1397 did: registers before and after; instruction and NOP counts; with NOPs dropped and branch targets masked, whether the non-NOP instruction text is identical, and identical with `.reuse` hints also stripped; and how many of the aligned non-NOP control words differ, by field (stall, yield, write and read scoreboards, wait mask). Where the text differs, the opcode-count difference. The edit is free by measurement where registers, non-NOP text and non-NOP control words are all unchanged; anything else is its price, to be stated in the edit's `index.json` entry. Logs, listings and a `sha256.txt` manifest of the inputs and outputs are in `OUT`.

## Result (November 22, orchestrator's cluster run; ptxas 12.9–13.3, `sm_100a` and `sm_103a`)

All 20 kernel/ptxas/architecture pairs built (13.4 was not installed). In every pair, the edit changes the SASS in exactly two ways:
- It inserts 16 instructions, all `NOP`, each with stall 1 and no scoreboard wait.
- The 16 neighbouring `LDTM.x16` loads drop from stall 2 to stall 1.

Nothing else changes:
- No other instruction is inserted, deleted or reordered, and no scoreboard or wait mask changes.
- Registers stay at 128.
- The non-NOP text is identical except for 19 `WARPSYNC.COLLECTIVE` code addresses, each moved by the 256 inserted bytes; `compare.py` does not mask that instruction's target, so `summary.md` reports the text as different.

The total static stall count is identical in every pair; for example, fa4-1cta at 13.3 `sm_103a` has 8,440 before and after. So the edit issues in the same cycles: each `wait::ld` compiles to a NOP that fills a stall cycle its load already had. Price: free by measurement.
