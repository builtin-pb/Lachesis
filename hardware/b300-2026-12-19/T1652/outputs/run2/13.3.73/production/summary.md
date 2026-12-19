# 13.3.73 production: 800 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13050`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=RX threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=DF threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `shape=production batch=4 heads=32 seqlen_q=8192 seqlen_k=8192 grid=32x32x4 rounds=800`
- `calibration b_us=2268.72 cycles_per_ns=1.90215 spin_cycles=43154 launches_per_sample=2`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0003 [0.9964, 1.0041], sd per round 0.0554
- calibration (CAL, +1% start spin): 1.0095 [1.0050, 1.0140]; the timer sees 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 2381.95 | 2385.58 | 1.0003 [0.9964, 1.0041] | - | - | 0.9997 [0.9988, 1.0006] | 0.0554 | -0.08 | control (inc.) |
| RX | 2374.99 | 1528.55 | 0.6459 [0.6426, 0.6491] | 0.6472 [0.6434, 0.6509] | - | 0.6451 [0.6443, 0.6456] | 0.0469 | 0.03 | free within 1% (over R) (inc.) |
| DF | 2377.06 | 1531.47 | 0.6446 [0.6418, 0.6475] | 0.6465 [0.6426, 0.6504] | - | 0.6458 [0.6450, 0.6465] | 0.0410 | -0.05 | free within 1% (over R) (inc.) |
| CAL | 2381.77 | 2400.76 | 1.0095 [1.0050, 1.0140] | 1.0129 [1.0060, 1.0199] | - | 1.0091 [1.0081, 1.0101] | 0.0644 | -0.04 | control (inc.) |
