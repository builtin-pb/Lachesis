# 13.3.73 witness: 800 rounds

- `device=NVIDIA B300 SXM6 AC sm_count=148 driver=13050`
- `arm=B threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=R threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=RX threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=DF threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `arm=CAL threads=512 max_threads=512 regs=128 local_bytes=160 footprint=233472 per_sm=233472`
- `shape=witness batch=1 heads=1 seqlen_q=512 seqlen_k=768 grid=2x1x1 rounds=800`
- `calibration b_us=18.8454 cycles_per_ns=1.93962 spin_cycles=366 launches_per_sample=173`
- checks: all ok (match=bitwise); clock-event reasons seen: ['0x0']
- noise floor (A/A, R over B): 1.0035 [1.0003, 1.0067], sd per round 0.0462
- calibration (CAL, +1% start spin): 1.0210 [1.0190, 1.0231]; the timer does NOT resolve 1%

| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |
|---|---|---|---|---|---|---|---|---|---|
| R | 18.82 | 18.84 | 1.0035 [1.0003, 1.0067] | - | - | 1.0010 [1.0008, 1.0012] | 0.0462 | 0.06 | control |
| RX | 18.83 | 14.65 | 0.7818 [0.7788, 0.7848] | 0.7806 [0.7767, 0.7845] | - | 0.7784 [0.7783, 0.7785] | 0.0431 | 0.10 | free within 1% (over R) |
| DF | 18.83 | 14.63 | 0.7790 [0.7771, 0.7809] | 0.7778 [0.7747, 0.7808] | - | 0.7772 [0.7770, 0.7773] | 0.0276 | 0.03 | free within 1% (over R) |
| CAL | 18.83 | 19.24 | 1.0210 [1.0190, 1.0231] | 1.0191 [1.0159, 1.0224] | - | 1.0221 [1.0218, 1.0223] | 0.0298 | -0.05 | control |
