# 13.3.73 production: 400 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13050`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=RX threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=DF threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `shape=production batch=4 heads=32 seqlen_q=8192 seqlen_k=8192 grid=32x32x4 rounds=400`
- `calibration b_us=2272.93 cycles_per_ns=1.90195 spin_cycles=43230 launches_per_sample=2`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x4'] (inc.)
- noise floor (A/A, R over B): 0.9983 [0.9938, 1.0027], sd per round 0.0456
- calibration (CAL, +1% start spin): 1.0084 [1.0029, 1.0139]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 2356.54 | 2356.61 | 0.9983 [0.9938, 1.0027] | - | - | 0.9994 [0.9984, 1.0010] | 0.0456 | -0.04 | control (inc.) |
| RX | 2355.04 | 1520.63 | 0.6458 [0.6423, 0.6494] | 0.6483 [0.6436, 0.6530] | - | 0.6472 [0.6465, 0.6486] | 0.0360 | 0.01 | free within 1% (over R) (inc.) |
| DF | 2351.66 | 1522.97 | 0.6481 [0.6446, 0.6517] | 0.6509 [0.6457, 0.6560] | - | 0.6483 [0.6473, 0.6493] | 0.0360 | -0.11 | free within 1% (over R) (inc.) |
| CAL | 2357.42 | 2375.50 | 1.0084 [1.0029, 1.0139] | 1.0116 [1.0054, 1.0177] | - | 1.0080 [1.0067, 1.0094] | 0.0560 | 0.00 | control (inc.) |
