# 12.9.86 f8k: 800 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13050`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=RX threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=DF threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=176 footprint=233472 per_sm=233472`
- `shape=f8k batch=1 heads=16 seqlen_q=8192 seqlen_k=8192 grid=32x16x1 rounds=800`
- `calibration b_us=388.451 cycles_per_ns=1.89987 spin_cycles=7380 launches_per_sample=10`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0']
- noise floor (A/A, R over B): 1.0009 [0.9976, 1.0042], sd per round 0.0476
- calibration (CAL, +1% start spin): 1.0001 [0.9967, 1.0036]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 386.60 | 386.29 | 1.0009 [0.9976, 1.0042] | - | - | 0.9988 [0.9974, 1.0007] | 0.0476 | 0.00 | control |
| RX | 386.09 | 259.59 | 0.6766 [0.6737, 0.6794] | 0.6776 [0.6737, 0.6815] | - | 0.6727 [0.6715, 0.6735] | 0.0413 | 0.02 | free within 1% (over R) |
| DF | 386.62 | 259.56 | 0.6772 [0.6735, 0.6808] | 0.6782 [0.6737, 0.6827] | - | 0.6714 [0.6705, 0.6723] | 0.0521 | 0.26 | free within 1% (over R) |
| CAL | 386.74 | 386.67 | 1.0001 [0.9967, 1.0036] | 1.0008 [0.9967, 1.0050] | - | 1.0001 [0.9985, 1.0014] | 0.0500 | 0.03 | control |
