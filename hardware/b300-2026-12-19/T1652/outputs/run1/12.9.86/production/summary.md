# 12.9.86 production: 400 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13050`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=RX threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=DF threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=176 footprint=233472 per_sm=233472`
- `shape=production batch=4 heads=32 seqlen_q=8192 seqlen_k=8192 grid=32x32x4 rounds=400`
- `calibration b_us=2240.05 cycles_per_ns=1.90126 spin_cycles=42589 launches_per_sample=2`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0', '0x4'] (inc.)
- noise floor (A/A, R over B): 1.0040 [0.9945, 1.0135], sd per round 0.0966
- calibration (CAL, +1% start spin): 1.0037 [0.9962, 1.0112]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 2330.31 | 2322.38 | 1.0040 [0.9945, 1.0135] | - | - | 0.9996 [0.9984, 1.0006] | 0.0966 | -0.00 | control (inc.) |
| RX | 2320.46 | 1538.88 | 0.6624 [0.6575, 0.6673] | 0.6640 [0.6576, 0.6704] | - | 0.6649 [0.6635, 0.6661] | 0.0495 | -0.01 | free within 1% (over R) (inc.) |
| DF | 2324.62 | 1542.29 | 0.6648 [0.6599, 0.6697] | 0.6685 [0.6598, 0.6772] | - | 0.6657 [0.6641, 0.6670] | 0.0496 | 0.01 | free within 1% (over R) (inc.) |
| CAL | 2326.30 | 2337.98 | 1.0037 [0.9962, 1.0112] | 1.0081 [0.9959, 1.0204] | - | 1.0038 [1.0027, 1.0047] | 0.0761 | -0.00 | control (inc.) |
