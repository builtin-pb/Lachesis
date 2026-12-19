# 12.9.86 witness: 400 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13050`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=RX threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=DF threads=512 max_threads=512 regs=128 local_bytes=168 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=176 footprint=233472 per_sm=233472`
- `shape=witness batch=1 heads=1 seqlen_q=512 seqlen_k=768 grid=2x1x1 rounds=400`
- `calibration b_us=19.4017 cycles_per_ns=1.9423 spin_cycles=377 launches_per_sample=161`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0']
- noise floor (A/A, R over B): 1.0002 [0.9956, 1.0048], sd per round 0.0466
- calibration (CAL, +1% start spin): 1.0282 [1.0231, 1.0333]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 19.39 | 19.39 | 1.0002 [0.9956, 1.0048] | - | - | 1.0001 [0.9999, 1.0004] | 0.0466 | 0.03 | control |
| RX | 19.39 | 14.73 | 0.7715 [0.7660, 0.7770] | 0.7737 [0.7660, 0.7814] | - | 0.7603 [0.7601, 0.7604] | 0.0559 | 0.43 | free within 1% (over R) |
| DF | 19.39 | 14.75 | 0.7781 [0.7689, 0.7873] | 0.7798 [0.7696, 0.7901] | - | 0.7609 [0.7607, 0.7610] | 0.0933 | 0.28 | free within 1% (over R) |
| CAL | 19.39 | 19.88 | 1.0282 [1.0231, 1.0333] | 1.0306 [1.0229, 1.0383] | - | 1.0255 [1.0252, 1.0257] | 0.0518 | -0.02 | control |
