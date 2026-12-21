# alloc-lb-dpa — does the paired tcgen05 allocation order the even CTA's earlier load before the odd CTA's later store?

Load buffering across a `cta_group::2` allocation, the shape that tells the model's reading (`Exec.Joins`: only the grant reaches the odd CTA's allocating lane) from **D-PA** (the hand-over a cluster release and acquire, everything the even CTA did before its `alloc` ordered before everything the odd CTA does after its own). [T1545](../../b300-2026-12-11/T1545/README.md) asked it with a store before and a load after and could not separate the order from the allocation's latency. Here the even's load is held back instead, so the window can outlast the hand-over. Behind this is [tcgen05-alloc.md](../../index/tcgen05-alloc.md).

## The program (`alloc_lb_dpa.cu`)

A cluster of two CTAs (rank 0 even, rank 1 odd), warp 0 of each running the trials, on SMs 2k and 2k+1 as `cta_group::2` requires. `X` is a global word, a fresh 128-byte line per trial (4 KiB apart, pushed out of L2 by a 1 GiB write before the launch), 0 before the trial. Each trial, after `barrier.cluster` (before both accesses):

- **REAL** (mode 0): even lane 0 runs `ld.relaxed.gpu.global X`, then the warp `tcgen05.alloc.cta_group::2`; the loaded value is first used after the alloc, through the base the alloc wrote (so the compiler cannot wait on it earlier). The odd warp's `alloc` waits for the even's hand-over; odd lane 0 then stores `X = 1` (`st.relaxed.gpu`, its value through the base it picked up, so it cannot be hoisted). Both free. A read of 1 is load buffering across the allocation, which D-PA forbids and the model admits.
- **CAL** (mode 1, spin `S`): no allocation; the even loads `X` the same way; the odd spins `S` cycles and stores `X = 1`. Only the opening barrier orders anything, so a read of 1 shows the window open at that store time; a spin matched to REAL's store time is the delay control.
- **Backlog `Q`** (0, 16, 32, 64, compile-time): before `X`'s load the even warp issues `Q` warp-wide loads of cold lines (32 lines each, in a 2 GiB ring), their values held in registers until after the alloc, so `X`'s request leaves the SM behind them. Without it no window opens: a cold load that reaches L2 first reads the old value, however late its data returns.
- **Page mode**: `X` in a fresh 2 MiB page per trial that the odd lane has just read another line of, to delay the even's translation alone. **Flood** `F`: `F` more clusters streaming global loads during the trials.

The odd records its store's clock offset from its post-barrier start, the even the offset of its first use of the load; both are histogrammed in 256-cycle buckets.

## Rebuild and rerun

```sh
nvcc -O3 -gencode arch=compute_103a,code=sm_103a -o lb-13.3.bin alloc_lb_dpa.cu   # likewise lb-12.9.bin with CUDA 12.9
OUT=./out BINDIR=. bash ./drive.sh                                                 # one board-held GPU
```

`alloc_lb_dpa.bin MODE SPIN TRIALS FLOOD BACKLOG PAGES`; `drive.sh` runs, per build, `REPS` REAL rows and the CAL spin sweep for each backlog in `QS`, with `FLOODS`, `PAGES`, `SPINS` and `N` (trials) from the environment. The record is [T1710](../../b300-2026-12-20/T1710/README.md).
