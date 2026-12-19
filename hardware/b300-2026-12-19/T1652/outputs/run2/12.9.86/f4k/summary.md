# 12.9.86 f4k: 800 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13050`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=RX threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=DF threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=176 footprint=233472 per_sm=233472`
- `shape=f4k batch=1 heads=32 seqlen_q=4096 seqlen_k=4096 grid=16x32x1 rounds=800`
- `calibration b_us=213.518 cycles_per_ns=1.89536 spin_cycles=4047 launches_per_sample=18`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0']
- noise floor (A/A, R over B): 1.0049 [1.0004, 1.0094], sd per round 0.0649
- calibration (CAL, +1% start spin): 1.0088 [1.0048, 1.0128]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 214.62 | 214.73 | 1.0049 [1.0004, 1.0094] | - | - | 1.0002 [0.9989, 1.0013] | 0.0649 | 0.06 | control |
| RX | 214.62 | 146.44 | 0.6902 [0.6864, 0.6939] | 0.6894 [0.6845, 0.6943] | - | 0.6827 [0.6819, 0.6836] | 0.0541 | 0.17 | free within 1% (over R) |
| DF | 214.57 | 146.58 | 0.6898 [0.6867, 0.6928] | 0.6886 [0.6846, 0.6927] | - | 0.6835 [0.6827, 0.6842] | 0.0438 | 0.09 | free within 1% (over R) |
| CAL | 214.48 | 215.62 | 1.0088 [1.0048, 1.0128] | 1.0071 [1.0019, 1.0123] | - | 1.0043 [1.0033, 1.0057] | 0.0573 | 0.07 | control |
