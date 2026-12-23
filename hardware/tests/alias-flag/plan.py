#!/usr/bin/env python3
"""plan.py two-gpu | one-gpu | one-location | cost | directed [LAUNCHES]: harness.cpp's plans. In each group the calibrations and the questions alternate."""
import sys

FENCES = [(0, 0), (1, 0), (0, 1), (1, 1)]                     # fence.proxy.alias at the writer, at the reader
MAPS = ["AA AA", "AA BA", "AA AB", "AA BB", "CC CC"]          # one address; data at two; flag at two; both; as the driver maps
n = int(sys.argv[2]) if len(sys.argv) > 2 else 200
out = []

def row(name, w, r, homes, maps, lever, prime=1, spin=0, launches=None):
    out.append(f"{name} {w} {r} {homes[0]} {homes[1]} {maps} {prime} {lever} {spin} {launches or n}")

def message(wd, rd, rel, rlx, acq, scope, homes, lever, maps):
    """One writer and reader, every fence placement at every pair of addresses, beside its calibrations."""
    w = lambda f, g=0: f"w_{wd}_{f}_{scope}_{g}"
    r = lambda p, g=0: f"r_{rd}_{p}_{scope}_{g}"
    for m in ("AA AA", "AA BB"):
        row("cal_writer", w(rlx), r(acq), homes, m, lever)    # the flag relaxed at the writer
        row("cal_reader", w(rel), r("RLX"), homes, m, lever)  # and at the reader
        row("cal_flight", w("EARLY"), r(acq), homes, m, lever)  # the flag before the data, or before their completion
    for m in maps:
        for a, b in FENCES: row("q", w(rel, a), r(acq, b), homes, m, lever)
        if (wd, rd) == ("BULK", "ST"):                        # PTX asks an asynchronous store to cross to a generic reader
            for a, b in FENCES: row("q", f"w_BULKF_{rel}_{scope}_{a}", r(acq, b), homes, m, lever)
    row("q_cold", w(rel), r(acq), homes, "AA BB", lever, prime=0)  # the reader never held the line
    out.append("")

def flag_line(homes, lever):
    """The reader's L1 holds the flag's line too, under the reader's address: .sys flags, .gpu flags and one of each."""
    for m in ("AA AA", "AA AB", "AA BB"):
        for ws in ("SYS", "GPU"):
            for rs in ("SYS", "GPU"):
                for rel, acq in (("RELST", "ACQ"), ("RELF", "ACQF")):
                    row("flag_line", f"w_ST_{rel}_{ws}_0", f"r_ST_{acq}_{rs}_0", homes, m, lever, prime=3)
                    if m == "AA BB": row("flag_line", f"w_ST_{rel}_{ws}_1", f"r_ST_{acq}_{rs}_1", homes, m, lever, prime=3)
        for s in ("SYS", "GPU"):
            row("cal_writer", f"w_ST_RLXST_{s}_0", f"r_ST_ACQ_{s}_0", homes, m, lever, prime=3)
            row("cal_reader", f"w_ST_RELST_{s}_0", f"r_ST_RLX_{s}_0", homes, m, lever, prime=3)
    out.append("")
    for m in ("AA AA", "AA AB"): row("cal_weakpoll", "w_ST_RELST_SYS_0", "r_ST_WEAK_SYS_0", homes, m, lever, prime=3, launches=5)
    out.append("")

mode = sys.argv[1]
if mode == "two-gpu":
    for homes in ("rr", "wr", "ww", "rw"):
        for lever in (0, 3):
            message("ST", "ST", "RELST", "RLXST", "ACQ", "SYS", homes, lever, MAPS)
            message("ST", "ST", "RELRED", "RLXRED", "ACQ", "SYS", homes, lever, MAPS)
            message("ST", "ST", "RELF", "RLXST", "ACQF", "SYS", homes, lever, MAPS)
        message("ST", "BULK", "RELRED", "RLXRED", "ACQ", "SYS", homes, 1, MAPS)
        for lever in (1, 8):
            message("BULK", "ST", "RELRED", "RLXRED", "ACQ", "SYS", homes, lever, MAPS)
            message("BULK", "BULK", "RELRED", "RLXRED", "ACQ", "SYS", homes, lever, MAPS)
    for lever in (0, 3): flag_line("rr", lever)
    # the alias fence and no release or acquire: what its own membar and L1 flush do
    for m in ("AA AA", "AA BB"):
        row("fence_only_writer", "w_ST_RLXST_SYS_1", "r_ST_ACQ_SYS_0", "rr", m, 1)
        row("fence_only_reader", "w_ST_RELST_SYS_0", "r_ST_RLX_SYS_1", "rr", m, 1)
        row("fence_only_both", "w_ST_RLXST_SYS_1", "r_ST_RLX_SYS_1", "rr", m, 1)
    row("cal_writer", "w_ST_RLXST_SYS_0", "r_ST_ACQ_SYS_0", "rr", "AA AA", 1)
    out.append("")
    for s in (0, 3000, 10000, 30000, 100000, 300000):         # a spin where the release stands
        row("delay", "w_ST_RLXST_SYS_0", "r_ST_ACQ_SYS_0", "rr", "AA BB", 1, spin=s, launches=n // 2)
    row("delay", "w_ST_RELST_SYS_0", "r_ST_ACQ_SYS_0", "rr", "AA BB", 1, launches=n // 2)
    out.append("")
    for m in ("AA AA", "AA BB", "CC CC"):                     # the word that is flag and data at once
        for lever in (0, 3): row("one_word", "w_ST_ALONE_SYS_0", "r_one", "rr", m, lever, prime=0)
    out.append("")
    for m in ("AA AA", "AA BB", "CC CC"):                     # and its reuse
        for lever in (0, 1):
            row("cal_reuse", "p_acq", "o_none", "rw", m, lever, prime=0, launches=n // 4)
            for p in ("p_plain", "p_acq", "p_acqalias"): row("reuse", p, "o_rel", "rw", m, lever, prime=0, launches=n // 2)
    out.append("")
    for m in ("AA AA", "AA BB", "CC CC"): row("atomic", "a_atom", "a_atom", "rr", m, 0, prime=0, launches=n // 4)
    row("cal_atomic", "a_split", "a_split", "rr", "AA BB", 0, prime=0, launches=5)
elif mode == "one-gpu":
    for lever in (0, 3):
        for scope in ("SYS", "GPU"):
            message("ST", "ST", "RELST", "RLXST", "ACQ", scope, "ww", lever, MAPS[:4])
            message("ST", "ST", "RELF", "RLXST", "ACQF", scope, "ww", lever, MAPS[:4])
        flag_line("ww", lever)
    for m in MAPS[:4]:                                        # the same under one L1; the .cta rows are the calibration: they lose the flag
        for scope in ("SYS", "GPU", "CTA"):
            for f, p in (("RELST", "ACQ"), ("RELST", "ACQF"), ("RELST", "RLX")):
                row("flag_line_one_cta", f"b_{f}_0_{p}_0_{scope}", "-", "ww", m, 0, prime=3, launches=n // 4)
    out.append("")
    for scope in ("SYS", "GPU", "CLUSTER", "CTA"):            # writer and reader in one CTA, so under one L1
        for m in MAPS[:4]:
            for f, a, p, b in [("RELST", 0, "ACQ", 0), ("RELST", 1, "ACQ", 0), ("RELST", 0, "ACQ", 1), ("RELST", 0, "ACQF", 0),
                               ("RLXST", 0, "ACQ", 0), ("RELST", 0, "RLX", 0), ("RLXST", 0, "RLX", 0), ("EARLY", 0, "ACQ", 0)]:
                row("one_cta", f"b_{f}_{a}_{p}_{b}_{scope}", "-", "ww", m, 0, launches=n // 4)
        out.append("")
    for m in ("AA AA", "AA BB"): row("atomic", "a_atom", "a_atom", "ww", m, 0, prime=0, launches=n // 4)
    row("cal_atomic", "a_split", "a_split", "ww", "AA BB", 0, prime=0, launches=5)
elif mode == "one-location":                                  # on one GPU (homes w) or two; WEAKLY and CTA are the calibrations
    for homes in ("ww", "rr"):
        for lever in (0, 1, 3, 7):
            for m in ("AA AA", "AA AB", "AA BA"):
                if m != "AA BA":
                    row("load_load", "w_ST_RLXST_SYS_0", "c_LOADS_MIXED", homes, m, lever, prime=2)
                    for op in ("RA", "STF", "REDF"): row("store_load", f"s_{op}_SYS", "-", homes, m, lever, prime=2)
                    row("load_load", "w_ST_RLXST_SYS_0", "c_LOADSF_SYS", homes, m, lever, prime=2)
                    for s in ("SYS", "GPU", "CTA"): row("own_loads", "w_ST_RLXST_SYS_0", f"c_OWN_{s}", homes, m, lever, prime=2)
                if m != "AA AB": row("store_store", "u_STORESF_SYS", "-", homes, m, lever, prime=0)
                for s in ("SYS", "GPU", "CTA", "WEAKLY"):
                    if m != "AA BA":
                        for op in ("ST", "RED"): row("store_load", f"s_{op}_{s}", "-", homes, m, lever, prime=2)
                        row("load_load", "w_ST_RLXST_SYS_0", f"c_LOADS_{s}", homes, m, lever, prime=2)
                    if m != "AA AB": row("store_store", f"u_STORES_{s}", "-", homes, m, lever, prime=0)
            out.append("")
elif mode == "cost":
    for homes in ("ww", "rw"): row("latency", "lat", "-", homes, "AA AA", 0, launches=50)
    out.append("")
    for homes in ("ww", "rw"):
        for grid in (0, 127):                                 # one CTA, or 128
            for stores in (0, 8):
                for step in range(9): row("step", f"t_{step}", "-", homes, "AA AA", grid, spin=stores, launches=20)
        out.append("")
elif mode == "directed":                                      # probe.cu built with -DPTX94: the fences are fence.proxy.alias.{release,acquire}.sys
    for lever in (0, 3): message("ST", "ST", "RELF", "RLXST", "ACQF", "SYS", "rr", lever, MAPS)
    for step in (0, 1, 2, 3): row("step", f"t_{step}", "-", "ww", "AA AA", 0, prime=0, launches=20)
print("\n".join(out))
