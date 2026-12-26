#!/usr/bin/env python3
"""plan.py LAUNCHES: harness.cpp's plan. The programs of a group alternate launch by launch; a group for each setting."""
import sys

# name, K1, the middles, K3, the attribute of each launch after K1 (a: may start early, o: an ordinary launch), K1's reductions; K1's limit, cycles
def program(name, middles, k3, early=None, k1="EARLY", reds=0, limit=2000000):
    return (name, k1, middles, k3, early or "a" * (1 if middles == "-" else 2 + middles.count(",")), reds), limit
def exits(n): return ",".join(["EXIT"] * n)
def reductions(m, k3, k1, early=None): return program("reds", m, k3, early, k1, 606208, 2000000 if k1 == "EARLY" else 20000)   # 16 for each thread of 148 SMs' CTAs
LOOK = ("WAIT_LD", "NOWAIT_LD")

CORE = [program("direct", "-", k3) for k3 in LOOK] + [program("three", m, k3) for m in ("EXIT", "GUARD", "WORK", "TALL") for k3 in LOOK]
CORE += [program("three", "EXIT", k3) for k3 in ("WAIT_COPY", "NOWAIT_COPY", "WAIT_STORE", "NOWAIT_STORE")]
CORE += [program("ordinary", "EXIT", "NOWAIT_LD", "ao"), program("four", "EXIT,EXIT", "WAIT_LD"), program("four", "EXIT,ALL", "WAIT_LD")]
CORE += [reductions(m, k3, "EARLY") for m in ("-", "EXIT") for k3 in ("WAIT_LD", "POLL_LD")] + [reductions(m, k3, "NEVER") for m in ("-", "EXIT") for k3 in LOOK] + [reductions("EXIT", "NOWAIT_LD", "NEVER", "ao")]
FULL = CORE + [program("three", m, k3) for m in ("HALF", "ONE", "ALL", "TEXIT", "TGUARD", "TWORK", "THALF", "TONE") for k3 in LOOK]
FULL += [program("three", m, k3) for m in ("GUARD", "TALL") for k3 in ("WAIT_COPY", "WAIT_STORE")]
FULL += [program("ordinary", m, k3, "ao") for m, k3 in (("EXIT", "NOWAIT_COPY"), ("EXIT", "NOWAIT_STORE"), ("GUARD", "NOWAIT_LD"), ("WORK", "NOWAIT_LD"), ("TALL", "NOWAIT_LD"))]
FULL += [program("never", "EXIT", k3, k1="NEVER") for k3 in LOOK] + [program("middle_ordinary", "EXIT", "WAIT_LD", "oa")]
FULL += [program("four", m, "WAIT_LD") for m in ("GUARD,GUARD", "WORK,WORK", "TALL,EXIT", "EXIT,TALL")]
FULL += [program("four", "EXIT,EXIT", "NOWAIT_LD"), program("four", "EXIT,EXIT", "NOWAIT_LD", "aao")]
FULL += [program("chain", exits(n), k3) for n in (6, 7) for k3 in LOOK]
GRAPH = CORE + [program("chain", exits(n), k3) for n in (14, 126) for k3 in LOOK]
SMALL = [program("direct", "-", k3) for k3 in LOOK] + [program("three", m, k3) for m in ("EXIT", "WORK") for k3 in LOOK] + [program("three", "TALL", "WAIT_LD"), program("ordinary", "WORK", "NOWAIT_LD", "ao")]
LATE = [(p, 80000000) for p, limit in SMALL]                              # launch 1 must outlast the host's 15 ms

if __name__ == "__main__":
    n = int(sys.argv[1])
    for programs, host, wide, midwide, hold, launches in (
            (FULL, "now", 1, 1, 40000, n), (CORE, "queued", 0, 1, 40000, n), (CORE, "now", 0, 0, 40000, n), (CORE, "now", 1, 1, 400000, n),
            (LATE, "late", 1, 1, 40000, n // 3), (LATE, "late", 0, 0, 40000, n // 3), (LATE, "asked", 1, 1, 40000, n // 3), (LATE, "memset", 1, 1, 40000, n // 3),
            (GRAPH, "graph", 1, 1, 40000, n), (GRAPH, "graph", 0, 0, 40000, n), (SMALL, "again", 1, 1, 40000, n), (SMALL, "graphset", 1, 1, 40000, n)):
        for p, limit in programs: print(*p, host, wide, midwide, hold, limit, launches)
        print()
