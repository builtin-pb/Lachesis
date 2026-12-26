# D06T39

This is a compile-only recapture of d06 with Triton 3.9.0. It does not select, reserve, initialize, or touch a GPU, and it never connects to another machine. The orchestrator runs it on a cluster node that can reach the corpus environment and install Triton 3.9.0.

Run it from this directory:

```sh
bash go.sh
```

The control interpreter is `$CORPUS_VENV/bin/python`, which must import Triton 3.8.0; `CORPUS_VENV` names the corpus venv and has no default. The script creates the sibling venv `${CORPUS_VENV}.triton-3.9.0`, installs exactly `triton==3.9.0`, and uses its Python for the new compile and mini twin. `CORPUS_VENV`, `CONTROL_PY`, `VENV39`, `ours_PY`, and `BOOTSTRAP_PY` override those paths; `OUT` chooses the output directory. `SOURCE` can point at an actual checkout of Triton's `python/tutorials/05-layer-norm.py`; by default it uses the unchanged capture copy in `hardware/tests/minitwins/py/src/triton-c01b6774-05-layer-norm.py`.

The production compile extracts only `_layer_norm_bwd_dx_fused` with `ASTSource`, target `GPUTarget('cuda', 90, 32)` (`sm_90a`), `GROUP_SIZE_M=64`, `BLOCK_SIZE_N=1024`, and `num_warps=8` (the `.reqntid 256` recorded kernel). The runtime signature is `DX,DY,DW,DB,X,W,Mean,Rstd,Lock,stride,N`, with fp16 data pointers, fp32 `Mean`/`Rstd`, an i32 `Lock`, and i32 `stride`/`N`. These values come from the recorded PTX, the pinned capture source, and the TWINS1 builder in `hardware/tests/minitwins/py/triton_twins.py` (`c4aef58ef`).

The script compiles the same production form with 3.8.0 and 3.9.0, then invokes the TWINS1 builder under 3.9.0 with `TWIN_CC=90`; the d06 mini twin keeps `GROUP_SIZE_M=64`, changes `BLOCK_SIZE_N` to 64, uses `num_warps=2`, and applies TWINS1's recorded lane-0 store edit. It checks that the 3.8.0 output differs from the recorded PTX only by `bra-uni`, two `elect.sync` store edits, and 52 E-mark-rn spellings. It checks that 3.9.0 puts a `bar.sync 0` between the `Count` load and exchange, and writes a raw diff plus a diff after removing only that barrier so every other compiler difference is visible. `summary.md` states whether `bra-uni` remains needed on the 3.9.0 PTX.

Outputs under `out/` include `production-3.8.0.ptx`, `production-3.9.0.ptx`, the 3.9 mini twin PTX and JSON, metadata, `analysis.json`, complete diffs, `summary.md`, `go.log`, and the checked `sha256.txt` manifest. Expected runtime is about 2–10 minutes after the one-time 3.9.0 wheel install, depending on the cluster node and Triton cache; no GPU time is required.

## Price (November 22, our cluster run)

**No installed ptxas assembles the Triton 3.9.0 capture as written.** It declares `.version 9.4`. CUDA 13.3's ptxas reads up to PTX 9.3, and Triton 3.9.0's bundled ptxas is CUDA 12.9's. So `price.sh` ran with `.version 9.0` written into every variant alike, on ptxas 13.0–13.3 for `sm_90a`. 12.9 does not read PTX 9.0, and 13.4 is not installed.

Non-NOP SASS instructions and control words, without the edit → with it, the same at every version:
- **`bra-uni`:** 320 → 320, 328 → 328.
- **`E-mark-rn`:** 320 → 320, 328 → 328.
- **`E1-lane0st`:** 320 → 323, 328 → 336: the two stores' lane-0 guard. It is priced by its reason, not free.
- **All three:** 320 → 323, 328 → 336.

Counts only; the instruction text was not compared.
