# 13.3.73 f8k: 800 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13050`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=RX threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=DF threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `shape=f8k batch=1 heads=16 seqlen_q=8192 seqlen_k=8192 grid=32x16x1 rounds=800`
- `calibration b_us=392.845 cycles_per_ns=1.89725 spin_cycles=7453 launches_per_sample=10`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0']
- noise floor (A/A, R over B): 1.0044 [0.9992, 1.0096], sd per round 0.0748
- calibration (CAL, +1% start spin): 1.0087 [1.0035, 1.0138]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 397.96 | 398.85 | 1.0044 [0.9992, 1.0096] | - | - | 1.0011 [0.9997, 1.0027] | 0.0748 | -0.00 | control |
| RX | 398.23 | 256.72 | 0.6440 [0.6412, 0.6467] | 0.6440 [0.6399, 0.6480] | - | 0.6450 [0.6440, 0.6458] | 0.0394 | -0.04 | free within 1% (over R) |
| DF | 398.49 | 256.68 | 0.6433 [0.6406, 0.6461] | 0.6434 [0.6394, 0.6475] | - | 0.6436 [0.6426, 0.6449] | 0.0400 | 0.02 | free within 1% (over R) |
| CAL | 398.27 | 401.05 | 1.0087 [1.0035, 1.0138] | 1.0075 [1.0015, 1.0134] | - | 1.0073 [1.0059, 1.0093] | 0.0747 | -0.04 | control |
