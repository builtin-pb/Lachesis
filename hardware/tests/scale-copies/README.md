# scale-copies: does a `tcgen05.cp` off the operand's address land before the same thread's next MMA reads its cells?

`test.cu`'s header defines the rows: the copies (`PLACE`), the kind, the queue ahead (`QT`) and the mode. The record is [T1730](../../b300-2026-12-21/T1730/README.md).

```sh
CUDA_VISIBLE_DEVICES=<one GPU taken through the agent-bus board> ./run.sh <new directory on scratch> [iterations [spin step]]
```

`DEFS=-DMORE` builds T1730's second set of rows. `BUILD_ONLY=1` stops before the GPU and `RUN_ONLY=1` runs an existing build. Each build takes about three minutes to compile and one to run, under 1 GB of device memory. `sass.py` checks that nothing between a question's last copy and its MMA waits for a completion. `summary.py` prints per row the question's stale cells and the calibration in the question's own offset bin: a zero counts only where that calibration, or `past` for bins after it, shows stale cells.
