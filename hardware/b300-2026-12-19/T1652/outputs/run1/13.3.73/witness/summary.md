# 13.3.73 witness: 400 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13050`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=RX threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=DF threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `shape=witness batch=1 heads=1 seqlen_q=512 seqlen_k=768 grid=2x1x1 rounds=400`
- `calibration b_us=19.132 cycles_per_ns=1.93864 spin_cycles=371 launches_per_sample=169`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0']
- noise floor (A/A, R over B): 1.0011 [0.9954, 1.0067], sd per round 0.0577
- calibration (CAL, +1% start spin): 1.0326 [1.0295, 1.0357]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 19.15 | 19.16 | 1.0011 [0.9954, 1.0067] | - | - | 1.0003 [0.9999, 1.0007] | 0.0577 | 0.02 | control |
| RX | 19.15 | 14.64 | 0.7721 [0.7665, 0.7777] | 0.7744 [0.7658, 0.7830] | - | 0.7648 [0.7646, 0.7650] | 0.0569 | -0.00 | free within 1% (over R) |
| DF | 19.15 | 14.63 | 0.7676 [0.7632, 0.7719] | 0.7694 [0.7626, 0.7762] | - | 0.7640 [0.7638, 0.7642] | 0.0441 | -0.18 | free within 1% (over R) |
| CAL | 19.15 | 19.75 | 1.0326 [1.0295, 1.0357] | 1.0348 [1.0280, 1.0415] | - | 1.0318 [1.0315, 1.0321] | 0.0315 | -0.24 | control |
