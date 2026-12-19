# 13.3.73 f4k: 400 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13050`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=RX threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=DF threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `shape=f4k batch=1 heads=32 seqlen_q=4096 seqlen_k=4096 grid=16x32x1 rounds=400`
- `calibration b_us=218.151 cycles_per_ns=1.8961 spin_cycles=4136 launches_per_sample=18`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0']
- noise floor (A/A, R over B): 1.0002 [0.9949, 1.0054], sd per round 0.0535
- calibration (CAL, +1% start spin): 1.0080 [1.0020, 1.0139]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 217.87 | 218.13 | 1.0002 [0.9949, 1.0054] | - | - | 1.0000 [0.9987, 1.0027] | 0.0535 | -0.20 | control |
| RX | 218.18 | 145.25 | 0.6664 [0.6625, 0.6703] | 0.6678 [0.6624, 0.6731] | - | 0.6655 [0.6643, 0.6668] | 0.0394 | -0.03 | free within 1% (over R) |
| DF | 217.92 | 145.14 | 0.6653 [0.6629, 0.6678] | 0.6671 [0.6625, 0.6717] | - | 0.6665 [0.6652, 0.6676] | 0.0248 | 0.11 | free within 1% (over R) |
| CAL | 218.07 | 219.90 | 1.0080 [1.0020, 1.0139] | 1.0113 [1.0024, 1.0203] | - | 1.0090 [1.0072, 1.0109] | 0.0603 | 0.04 | control |
