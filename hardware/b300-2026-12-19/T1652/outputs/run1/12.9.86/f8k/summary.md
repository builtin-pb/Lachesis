# 12.9.86 f8k: 400 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13050`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=RX threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=DF threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=176 footprint=233472 per_sm=233472`
- `shape=f8k batch=1 heads=16 seqlen_q=8192 seqlen_k=8192 grid=32x16x1 rounds=400`
- `calibration b_us=656.899 cycles_per_ns=1.8965 spin_cycles=12458 launches_per_sample=10`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0247 [1.0047, 1.0447], sd per round 0.2033
- calibration (CAL, +1% start spin): 1.0970 [1.0711, 1.1228]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 658.97 | 659.32 | 1.0247 [1.0047, 1.0447] | - | - | 1.0015 [0.9983, 1.0044] | 0.2033 | -0.04 | control (inc.) |
| RX | 659.71 | 531.05 | 0.7402 [0.7276, 0.7528] | 0.7514 [0.7314, 0.7714] | - | 0.8002 [0.7949, 0.8032] | 0.1279 | 0.05 | free within 1% (over R) (inc.) |
| DF | 659.58 | 530.37 | 0.7519 [0.7401, 0.7638] | 0.7636 [0.7439, 0.7833] | - | 0.8012 [0.7972, 0.8035] | 0.1208 | 0.09 | free within 1% (over R) (inc.) |
| CAL | 659.54 | 662.28 | 1.0970 [1.0711, 1.1228] | 1.1094 [1.0761, 1.1427] | - | 1.0073 [1.0039, 1.0125] | 0.2631 | 0.03 | control (inc.) |
