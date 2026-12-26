#!/usr/bin/env python3
"""plan.py LAUNCHES: harness.cpp's plan. In each group the question's programs and those with one link cut alternate launch by launch."""
import sys

# P's stores beside its rows, then W's: lever and number per thread, found by a sweep.
FLOODS = [(1, 48, 1, 48), (2, 64, 2, 64), (1, 200, 8, 256), (8, 1024, 8, 64), (1, 0, 1, 400), (8, 256, 1, 0)]
PRIME, TELL, HEAR, HEARACQ, RELAXED, PRIMEOWN, NONE = 1, 2, 4, 8, 16, 32, -1
# Who reads the old rows first: K1 and B before P stores; W and K2 as they start (they can only find an old copy).
FULL = dict(P=0, K1=PRIME | TELL | HEARACQ, W=PRIME, K2=PRIME, B=PRIME | TELL)
def program(name, k2, wide=1, wearly=0, pfirst=0, **how): return name, k2, {**FULL, **how}, wide, wearly, pfirst

PROGRAMS = [
    program("q", "WAIT_LD"), program("q", "WAIT_COPY"), program("q", "WAIT_ATOM"),
    program("q_plain", "WAIT_LD", K1=TELL | HEARACQ, W=0, K2=0, B=NONE), program("q_plain", "NOWAIT_LD", K1=TELL | HEARACQ, W=0, K2=0, B=NONE),   # nobody reads the old rows
    program("q_narrow", "WAIT_LD", wide=0),                                                     # W on one SM only
    program("q_nowait", "NOWAIT_LD"), program("q_nowait", "NOWAIT_COPY"), program("q_nowait", "NOWAIT_ATOM"),   # W's rows calibrate
    program("cut_poll", "WAIT_LD", K1=PRIME | TELL | HEAR), program("cut_poll", "NOWAIT_LD", K1=PRIME | TELL | HEAR),
    program("cut_release", "WAIT_LD", P=RELAXED), program("cut_release", "NOWAIT_LD", P=RELAXED),
    program("cut_release", "NOWAIT_COPY", P=RELAXED), program("cut_release", "NOWAIT_ATOM", P=RELAXED),
    program("cut_k1", "WAIT_LD", pfirst=1, K1=NONE), program("cut_k1", "WAIT_COPY", pfirst=1, K1=NONE), program("cut_k1", "WAIT_ATOM", pfirst=1, K1=NONE),
    program("cut_start", "WAIT_LD", wearly=1), program("cut_start", "NOWAIT_LD", wearly=1),     # W may start early too, and does not wait
    # No K1; P stores while W runs, once B holds the old rows in every L1, or once W does; W polls the flag relaxed, then (EARLY) lets K2 start.
    program("line_b", "WAIT_LD", K1=NONE, W=TELL | HEAR, K2=0), program("line_b", "NOWAIT_LD", K1=NONE, W=TELL | HEAR, K2=0),
    program("line_w", "WAIT_LD", K1=NONE, W=PRIME | TELL | HEAR, K2=0, B=NONE), program("line_w", "NOWAIT_LD", K1=NONE, W=PRIME | TELL | HEAR, K2=0, B=NONE),
    # P stores once K2 holds the old rows in its own L1; K2 polls the flag relaxed. W on one SM, so that it does not evict them.
    *(program("line_k2", k2, wide=0, K1=NONE, W=0, K2=PRIME | TELL | HEAR, B=NONE) for k2 in ("WAIT_LD", "NOWAIT_LD", "WAIT_COPY", "NOWAIT_COPY")),
    # K2 reads W's own rows, still old, before its wait.
    *(program("own_line", k2, wide=wide, K1=TELL | HEARACQ, W=0, K2=PRIMEOWN, B=NONE) for wide in (1, 0) for k2 in ("WAIT_LD", "NOWAIT_LD"))]

if __name__ == "__main__":
    n = int(sys.argv[1])
    for home in (0, 1):
        for trigger in ("NEVER", "LAST", "EARLY"):
            for maps in ("AA", "AB"):
                for f in FLOODS:
                    for name, k2, how, wide, wearly, pfirst in PROGRAMS:
                        print(name, trigger, k2, *(how[k] for k in ("P", "K1", "W", "K2", "B")), wide, wearly, pfirst, home, maps, *f, n)
                    print()
