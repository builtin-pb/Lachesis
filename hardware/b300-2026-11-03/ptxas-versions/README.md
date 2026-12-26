# ptxas versions: which fences after an mbarrier query each version orders by itself (compile only), November 6, 2026

These are compile facts, not hardware results. They tell which compiler-ordered rows another available ptxas makes hardware-decided. Only `fence.acq_rel.cta` changes: ptxas 12.9 and earlier lower it to a bare `MEMBAR.ALL.CTA`, and 13.0 and later add an all-scoreboard `NOP`. T398 rebuilt with 12.9 then showed that code built that way does not hold the query (`../T398/`).

**Toolkits available.**
- On <b300-node> (system `/usr/local/cuda-<v>`): CUDA 11.8, 12.6 (V12.6.85), 12.8 (V12.8.93), 12.9 (V12.9.86), 13.0 (V13.0.88), 13.1 (V13.1.115), 13.2 (V13.2.78), 13.3 (V13.3.73), and from November 7 13.4 (`../ptxas-13.4/`). The NVIDIA HPC SDK's copies (24.11 and 25.5) are 12.6 and 12.9 again.
- Della's login node lists `/usr/local/cuda-12.3` to `-12.5`, but those directories hold no compiler.
- No pip or conda `ptxas` was found under our home or the node's scratch.
- sm_103a needs 12.9 or later. 11.8 predates `cp.async.bulk` and is not probed. 12.6 rejects `.relaxed` queries and `fence.acquire.*` (`Illegal modifier '.relaxed'`), so it builds only rows 3, 4, 9, 10 and 11.

**Probe.** `probe.cu`: one thread arms a count-one barrier with `expect_tx` of 16 bytes and runs, in one asm statement, the row's query, the row's fence, then a 16-byte `cp.async.bulk` completing the phase, then a wait loop. The query's answer is consumed (`selp`) only after the wait. `build.sh` compiled each row with each toolkit (`-cubin`, `-O3`) for sm_90a, and for sm_103a from 12.9 on; the SASS is in `sass/`. 13.4's rows, and sm_100a's under 13.3 and 13.4, came from the same commands with that toolkit's nvcc and cuobjdump. `classify.py` decodes it with `../ptxas-sm100a/sass.py`. It marks a row compiler-ordered (CO) when an instruction between the query and the copy waits on the query's write scoreboard or on all scoreboards, and hardware-decided (HW) otherwise. The full table is `lowering.txt`.

**Lowering (identical on sm_103a, sm_100a and sm_90a unless noted; sm_100a probed with 13.3 and 13.4 only).**

| row: query, then | 12.6 (sm_90a) | 12.8 (sm_90a) | 12.9 | 13.0–13.4 |
|---|---|---|---|---|
| relaxed `test_wait` / `try_wait`, nothing | rejected | HW | HW | HW |
| default (`.acquire.cta`) `test_wait` / `try_wait`, nothing | HW | HW | HW | HW |
| relaxed, `fence.acquire.cta` | rejected | CO (`NOP` waits on all) | CO | CO |
| relaxed or default, `fence.acq_rel.cta` | HW (default only) | HW (`MEMBAR.ALL.CTA`) | **HW** (`MEMBAR.ALL.CTA`) | CO (`MEMBAR.ALL.CTA; NOP` waiting on all) |
| relaxed or default, `fence.sc.cta` | HW (default only) | HW (`MEMBAR.SC.CTA`) | HW | HW |
| relaxed, `fence.acquire.cluster` or `.gpu` | rejected | CO (`CCTL.IVALL` waits on all) | CO | CO |
| `test_wait.acquire.cluster`, nothing | CO (`CCTL.IVALL` waits on the query) | CO | CO | CO |

**What this licenses.**
- A zero behind `fence.acq_rel.cta` built by ptxas 13.0 or later is ptxas's. A 12.9 build makes that row hardware-decided on B300 and on H200, so such rows should be rerun with 12.9 before they are called undecidable.
- `fence.acquire.cta`, `fence.acquire.cluster`, `fence.acquire.gpu` and `test_wait.acquire.cluster` stay compiler-ordered in this probe under every ptxas we have, 13.4 included. A predicated `.acquire.cluster` query is the exception: in T516 (one lane queries, the warp then loads Tensor Memory) ptxas 13.3 and 13.4 emit `@!P3 CCTL.IVALL` waiting on nothing, so the load issues before the answer, while 12.9 makes that `CCTL` wait on the query (`../T516/`, `../ptxas-13.4/`).
- A gate a design takes from `fence.acq_rel.cta`'s all-scoreboard wait is a property of ptxas 13.x; ptxas 12.9 and earlier drop it, and whether that lowering is valid PTX is open (`../R19/`).

**Limits.** One probe shape, a query then a bulk copy in one asm statement. Lowering inside other code (loops, other signals such as `tcgen05.commit` or `cp.async.mbarrier.arrive`) can differ and is checked per test. T398's rows matched this table under both 12.9 and 13.3, before a commit as well as before a copy.
