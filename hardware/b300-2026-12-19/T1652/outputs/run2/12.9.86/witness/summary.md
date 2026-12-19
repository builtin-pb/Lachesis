# 12.9.86 witness: 800 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13050`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=RX threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=DF threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=176 footprint=233472 per_sm=233472`
- `shape=witness batch=1 heads=1 seqlen_q=512 seqlen_k=768 grid=2x1x1 rounds=800`
- `calibration b_us=19.4066 cycles_per_ns=1.94073 spin_cycles=377 launches_per_sample=167`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0']
- noise floor (A/A, R over B): 1.0034 [0.9988, 1.0079], sd per round 0.0655
- calibration (CAL, +1% start spin): 1.0284 [1.0237, 1.0332]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 19.38 | 19.38 | 1.0034 [0.9988, 1.0079] | - | - | 0.9999 [0.9997, 1.0001] | 0.0655 | 0.23 | control |
| RX | 19.38 | 14.75 | 0.7677 [0.7643, 0.7711] | 0.7686 [0.7633, 0.7739] | - | 0.7614 [0.7613, 0.7616] | 0.0487 | 0.05 | free within 1% (over R) |
| DF | 19.38 | 14.74 | 0.7678 [0.7634, 0.7723] | 0.7686 [0.7628, 0.7745] | - | 0.7608 [0.7606, 0.7609] | 0.0638 | -0.09 | free within 1% (over R) |
| CAL | 19.38 | 19.89 | 1.0284 [1.0237, 1.0332] | 1.0302 [1.0223, 1.0382] | - | 1.0259 [1.0257, 1.0261] | 0.0681 | 0.00 | control |
