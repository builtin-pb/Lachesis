# 13.3.73 f4k: 800 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13050`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=RX threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=DF threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `shape=f4k batch=1 heads=32 seqlen_q=4096 seqlen_k=4096 grid=16x32x1 rounds=800`
- `calibration b_us=216.94 cycles_per_ns=1.89519 spin_cycles=4111 launches_per_sample=18`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0']
- noise floor (A/A, R over B): 1.0041 [0.9998, 1.0085], sd per round 0.0625
- calibration (CAL, +1% start spin): 1.0115 [1.0064, 1.0166]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 217.82 | 217.91 | 1.0041 [0.9998, 1.0085] | - | - | 0.9998 [0.9985, 1.0007] | 0.0625 | -0.16 | control |
| RX | 217.96 | 144.84 | 0.6704 [0.6673, 0.6735] | 0.6694 [0.6659, 0.6729] | - | 0.6650 [0.6642, 0.6656] | 0.0442 | -0.03 | free within 1% (over R) |
| DF | 217.95 | 145.00 | 0.6709 [0.6675, 0.6742] | 0.6703 [0.6660, 0.6746] | - | 0.6653 [0.6647, 0.6662] | 0.0478 | 0.04 | free within 1% (over R) |
| CAL | 217.93 | 219.63 | 1.0115 [1.0064, 1.0166] | 1.0096 [1.0040, 1.0152] | - | 1.0079 [1.0071, 1.0091] | 0.0740 | 0.06 | control |
