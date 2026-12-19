# 12.9.86 f4k: 400 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13050`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=RX threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=DF threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=176 footprint=233472 per_sm=233472`
- `shape=f4k batch=1 heads=32 seqlen_q=4096 seqlen_k=4096 grid=16x32x1 rounds=400`
- `calibration b_us=372.635 cycles_per_ns=1.89899 spin_cycles=7076 launches_per_sample=18`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0']
- noise floor (A/A, R over B): 1.0150 [0.9968, 1.0332], sd per round 0.1848
- calibration (CAL, +1% start spin): 1.1900 [1.1648, 1.2153]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 363.19 | 363.69 | 1.0150 [0.9968, 1.0332] | - | - | 1.0003 [0.9985, 1.0023] | 0.1848 | 0.01 | control |
| RX | 363.50 | 296.42 | 0.7941 [0.7842, 0.8041] | 0.8038 [0.7876, 0.8200] | - | 0.8153 [0.8141, 0.8167] | 0.1014 | 0.01 | free within 1% (over R) |
| DF | 363.72 | 296.32 | 0.7892 [0.7777, 0.8006] | 0.7999 [0.7824, 0.8174] | - | 0.8137 [0.8124, 0.8155] | 0.1166 | 0.09 | free within 1% (over R) |
| CAL | 363.68 | 491.27 | 1.1900 [1.1648, 1.2153] | 1.2046 [1.1727, 1.2365] | - | 1.0727 [1.0242, 1.3408] | 0.2568 | -0.04 | control |
