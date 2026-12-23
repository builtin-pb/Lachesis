# T1781 (B300): `fns.b32` gives PTX's result everywhere but at offset −2^31, where it gives 0 (ptxas)

**Question.** Does `fns.b32 d, mask, base, offset` compute PTX's semantics block (S:10408–10431) at its corners: offset 0, negative offsets, base 31, no such bit? What comes of a base outside 0..31, which PTX leaves undefined (S:10406)?

**Answer.** The block's result in every defined case but one. At offset −2^31 the result is 0, where the block finds no bit and gives `0xffffffff`.

**Rows** ([fns.cu](../../tests/fns/fns.cu); the same counts in all six builds; the block runs on the host).

| operands | cases | wrong |
| --- | --- | --- |
| registers, the base as `.u32` and as `.s32`: 64 masks, every base 0..31, offsets −40..40, ±2^16, ±(2^31 − 1) | 174,080 (150,280 with no such bit) | **0** |
| immediates, the mask too or in a register: PTX's four examples and 22 corners | 26 | **0** |
| offset −2^31: 64 masks, every base | 2,048, each twice | **all**: 0 in 4,096 of 4,096 |
| base outside 0..31 (32, 33, 47, 63, 64, 255, 256, 2^20, 2^31 − 1, −1, −2, −32, −2^31), offsets as in the first row: undefined in PTX | 5,440 a base, each twice | always `0xffffffff`, the block run from that base; not the base mod 32 |

**Why −2^31.** `fns` is no machine instruction: ptxas expands it. For a negative offset the code reverses the mask, takes `31 - base` and negates the offset, shifts the mask, and searches by `POPC`. It then answers "none" where the mask's count is less than the offset by a signed compare (`ISETP.LT.AND`), and −(−2^31) is −2^31, less than any count.

**What it shows.** A model giving `0xffffffff` at offset −2^31 forbids what every build here does. The undefined bases need nothing: an undefined program admits every result.

**Caveats.** One machine, driver and target (sm_103a). The expansion is ptxas's, so another version may differ.

**Run.** 2026-12-22, 10:05:02 EST to 10:05:12, GPU 5 (B300), driver 620.70.10, agent-bus backfill, `rc=0` in every process: ptxas 12.9, 13.0–13.3 and the driver's JIT. A first run at 10:02 counted offset −2^31 among the first row's and showed only it wrong; the test then scored it apart. Rebuild and rerun with ring-restricted's scripts: `SRC=fns.cu BIN=<dir> build.sh`, then `NAME=fns BIN=<dir> OUT=<dir> run.sh`, both in [tests/ring-restricted](../../tests/ring-restricted/). Hashes in [sha256.txt](sha256.txt).
