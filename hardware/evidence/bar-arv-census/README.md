# Generic `BAR.ARV` / `BAR.RED` discriminator census (audit3 I1)

The evidence behind I1's arrive-only fact in `BaseAcyclic.blocksInPo` (`design/Orders.md` §3.6, §6, §7; `ORDERS.md` §2 row 24): in every tested build, the scoreboard wait carrier sits at or before the `BAR` (`BAR.ARV`/`BAR.RED` waits on `SB0` after `tcgen05.wait::st` and separated `tcgen05.wait::ld`, and `DEPBAR.LE SB0, 0x0` precedes `BAR.ARV` after `wait_group.read 0`), while the `bar.arrive` twin without `tcgen05.wait::ld` is unheld. This directory supplies both the generic census and `fa4-1cta` H3 (`decoded-fa4-h3.txt`).

## Reproduce

Each script compiles its PTX with every installed `ptxas` from 12.9 to 13.3 (`/usr/local/cuda-<v>/bin/ptxas -arch=sm_100a`) and dumps SASS with `cuobjdump -sass`:

```
bash census.sh    # census.cu.ptx  -> census-<v>-sm_100a.sass (sm_103a is refused for a .target sm_100a module: census-<v>-sm_103a.err)
bash census2.sh   # census2.ptx    -> census2-<v>.sass
bash census3.sh   # census3.ptx    -> census3-<v>.sass
python3 decode.py census-1*-sm_100a.sass census2-1*.sass census3-1*.sass > decoded-scoreboard-waits.txt
```

`decode.py` reads each instruction's control word (the second 64-bit half) and prints, for the scoreboard-relevant opcodes, the write barrier (bits 46-48), the read barrier (bits 49-51) and the wait mask (bits 52-57). `decoded-scoreboard-waits.txt` is its full output for all 15 census SASS files; `decoded-fa4-h3.txt` is a 70-line excerpt of its 448-line output on `fa4.sass` (one snapshot of `kernels/in-scope/fa4-1cta.ptx` on `origin/main`, covering site H3 in the table's last row). No GPU is needed.

## Result

The standalone discriminator census in this directory (`census.cu.ptx`, `census2.ptx`, `census3.ptx`, decoded by `decode.py` across `ptxas` 12.9, 13.0, 13.1, 13.2, and 13.3 for `sm_100a`) places the scoreboard wait carrier at or before the `BAR` for `bar.arrive` and `bar.red` after narrow waits, just as for `bar.sync`, alongside `fa4-1cta` H3 (`decoded-fa4-h3.txt`):

| Kernel | PTX sequence | SASS & scoreboard control bits (all 5 builds 12.9–13.3; `fa4.sass` is one snapshot) |
|---|---|---|
| `st_arrive` (`census.cu.ptx`) | `tcgen05.st; tcgen05.wait::st; bar.arrive 1, 64` | `STTM; FENCE.VIEW.ASYNC.T (wr SB0); BAR.ARV 0x1, 0x40 (wait SB0)` |
| `st_sync` (`census.cu.ptx`) | `tcgen05.st; tcgen05.wait::st; bar.sync 1, 64` | `STTM; FENCE.VIEW.ASYNC.T (wr SB0); BAR.SYNC 0x1, 0x40 (wait SB0)` |
| `st_red` (`census3.ptx`) | `tcgen05.st; tcgen05.wait::st; bar.red.or.pred` | `STTM; FENCE.VIEW.ASYNC.T (wr SB0); BAR.RED.OR (wait SB0)` |
| `ld_arrive3` (`census2.ptx`, SHAPE 3) | `tcgen05.ld ×2; tcgen05.wait::ld; bar.arrive 1, 64; ld.volatile.shared; add` | `LDTM; LDTM (wr SB0); NOP; BAR.ARV 0x1, 0x40 (wait SB0)` |
| `ld_noarrive_wait` (`census2.ptx`) | same without `tcgen05.wait::ld` | `LDTM; LDTM (wr SB0); BAR.ARV 0x1, 0x40 (wait 000000)` — unheld |
| `ld_red` (`census3.ptx`, SHAPE 3) | `tcgen05.ld ×2; tcgen05.wait::ld; bar.red.popc; ld.volatile.shared; add` | `LDTM; LDTM (wr SB0); NOP; BAR.RED.POPC (wait SB0)` |
| `read_arrive` (`census.cu.ptx`) | `cp.async.bulk; commit_group; wait_group.read 0; bar.arrive 1, 64` | `UBLKCP.G.S; DEPBAR.LE SB0, 0x0; BAR.ARV 0x1, 0x40` |
| `fa4-1cta.ptx` H3 (`fa4.sass` `0x8c10..0x91b0`, pre-`E-tc-before-wg2` snapshot) | final `tcgen05.st; wait::st; …; bar.arrive 2, 416` | `STTM; FENCE.VIEW.ASYNC.T (wr SB2); NOP (wait SB2); @P0 SYNCS.ARRIVE…; …; BAR.ARV 0x2, 0x1a0` |

The unseparated `ld_arrive` (`census.cu.ptx`) is omitted from the table because `ptxas` schedules its consuming `IMAD.IADD` before `BAR.ARV` and places the `SB0` wait on that `IMAD` (filtered out by `decode.py`); `ld_arrive3` (`census2.ptx`) inserts a volatile shared load to keep the consumer after `BAR.ARV`.

Recorded in `docs/model/design/Orders.md` (§3.6, §6, §7) and `docs/model/ORDERS.md` (§2 row 24).

---
