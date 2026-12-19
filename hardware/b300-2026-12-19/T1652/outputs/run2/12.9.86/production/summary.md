# 12.9.86 production: 800 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13050`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=RX threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=DF threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=176 footprint=233472 per_sm=233472`
- `shape=production batch=4 heads=32 seqlen_q=8192 seqlen_k=8192 grid=32x32x4 rounds=800`
- `calibration b_us=2228.9 cycles_per_ns=1.90194 spin_cycles=42392 launches_per_sample=2`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x4'] (inc.)
- noise floor (A/A, R over B): 0.9996 [0.9940, 1.0053], sd per round 0.0817
- calibration (CAL, +1% start spin): 0.9992 [0.9943, 1.0041]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 2347.81 | 2346.71 | 0.9996 [0.9940, 1.0053] | - | - | 0.9994 [0.9987, 1.0002] | 0.0817 | -0.06 | control (inc.) |
| RX | 2342.54 | 1548.00 | 0.6613 [0.6586, 0.6639] | 0.6650 [0.6609, 0.6691] | - | 0.6624 [0.6618, 0.6630] | 0.0379 | 0.11 | free within 1% (over R) (inc.) |
| DF | 2342.64 | 1551.99 | 0.6628 [0.6596, 0.6660] | 0.6672 [0.6621, 0.6723] | - | 0.6636 [0.6628, 0.6642] | 0.0465 | -0.01 | free within 1% (over R) (inc.) |
| CAL | 2347.14 | 2356.38 | 0.9992 [0.9943, 1.0041] | 1.0043 [0.9979, 1.0108] | - | 1.0039 [1.0032, 1.0048] | 0.0706 | 0.02 | control (inc.) |
