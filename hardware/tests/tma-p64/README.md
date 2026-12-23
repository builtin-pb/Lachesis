# tma-p64: what a tile load through a `16U4_ALIGN16B` map leaves in shared memory

`test.cu` asks where each byte of a `.b4x16_p64` tile lands, what becomes of the padding PTX calls un-initialized (S:4419–4426) and what the copy credits its mbarrier. One line per load: bytes off the predicted place, padding bytes kept, zeroed or changed, bytes changed past the box, and whether the phase completed for an `expect_tx` of the data's bytes (256) or of data and padding (512). Recorded in [T1761](../../b300-2026-12-22/T1761/README.md).

```sh
CUDA_VISIBLE_DEVICES=<one GPU taken through the agent-bus board> ./run.sh <output directory on scratch>
```
