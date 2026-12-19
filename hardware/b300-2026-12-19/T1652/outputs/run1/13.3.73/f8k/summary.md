# 13.3.73 f8k: 400 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13050`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=RX threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=DF threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `shape=f8k batch=1 heads=16 seqlen_q=8192 seqlen_k=8192 grid=32x16x1 rounds=400`
- `calibration b_us=400.72 cycles_per_ns=1.89724 spin_cycles=7603 launches_per_sample=10`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0']
- noise floor (A/A, R over B): 0.9983 [0.9915, 1.0051], sd per round 0.0690
- calibration (CAL, +1% start spin): 1.0082 [1.0009, 1.0155]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 397.73 | 397.50 | 0.9983 [0.9915, 1.0051] | - | - | 0.9993 [0.9964, 1.0016] | 0.0690 | -0.16 | control |
| RX | 397.59 | 256.58 | 0.6473 [0.6426, 0.6520] | 0.6511 [0.6451, 0.6571] | - | 0.6447 [0.6432, 0.6461] | 0.0476 | -0.08 | free within 1% (over R) |
| DF | 397.26 | 256.66 | 0.6428 [0.6383, 0.6473] | 0.6473 [0.6404, 0.6541] | - | 0.6454 [0.6439, 0.6472] | 0.0455 | -0.07 | free within 1% (over R) |
| CAL | 397.91 | 400.43 | 1.0082 [1.0009, 1.0155] | 1.0142 [1.0045, 1.0239] | - | 1.0054 [1.0023, 1.0084] | 0.0745 | -0.05 | control |
