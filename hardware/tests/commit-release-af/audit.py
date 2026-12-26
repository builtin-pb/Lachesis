#!/usr/bin/env python3
"""SASS audit for commit-release: audit.py <test.sass> <npads> [flood]. Prints each kernel's key operations and checks, per row:
C  the reader's LDTM follows a TRYWAIT on its row's barrier (M 0x8000; R 0x8010 in relay and peer rows) with no MEMBAR,
   DEPBAR or FENCE between them (an acquire.cluster wait's own predicated CCTL.IVALL is listed, allowed);
A  the trial's UTCHMMA count is the row's (pads + target, or pads, commit, target, pads), and the signal after the target
   is the row's (UTCBAR for a commit, SYNCS.ARRIVE for an arrive, STS for the plain flag) with no wait, MEMBAR or DEPBAR
   between the target and that signal (in q_first the second pads lie between, by design);
B  in the other rows, B's UTCBAR (k_other_w1: its SYNCS.ARRIVE) follows its TRYWAIT on S (0x8018), or the flag poll's LDS,
   with no MEMBAR, DEPBAR or FENCE between;
N  in n_store, eight 4-byte STG then the UTCBAR with nothing ordering between; in c_store the STGs precede the arrive.
With flood 2 (rows other than n_store and c_store, which have no MMA flood) the flood warp's block (its UTCHMMA loop, the commit onto F at 0x8068 and the wait on F) is checked (four
UTCHMMA in a loop, then the UTCBAR, then the wait) and cut out of the listing before the row checks.
Exit status 1 if any check fails; the listing shows what was read."""
import re, sys

ROWS = ["q_direct", "k_direct", "k_direct_d", "q_relay", "k_relay", "q_first", "k_first", "q_peer", "k_peer",
        "q_other_w1", "q_other_w4", "q_other_lane", "k_other_w1", "q_other_nofence", "t_empty", "n_store", "c_store",
        "q_other_xsm", "k_other_xsm", "k_first_order", "q_first_order", "k_first_order2", "q_first_order2",
        "n_store_af", "s_store_af", "l_acq_af", "l_rlx_af",
        "lb_rlx", "lb_rlx_af", "lb_acq_af"]  # ours rows
KEY = re.compile(r"LDTM|UTCBAR|SYNCS\.ARRIVE|TRYWAIT|UTCHMMA|SR_CLOCK|MEMBAR|CCTL|DEPBAR|STG\.E |STG\.E\.STRONG|LDG|MAPA|ERRBAR|UCGABAR|FENCE|WARPSYNC|STS(\.\d+)? \[[^\]]*0x80[45]0\]|LDS R\d+, \[[^\]]*0x8050\]")
ORDERING = re.compile(r"MEMBAR|DEPBAR|FENCE|TRYWAIT")


def kernels(path):
    cur, out = None, {}
    for line in open(path):
        m = re.search(r"Function : _Z5probeILi(\d+)EE", line)
        if m:
            cur = int(m.group(1)); out[cur] = []; continue
        m = re.match(r"\s+/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;?\s*/\*", line)
        if cur is not None and m:
            out[cur].append((int(m.group(1), 16), m.group(2).strip().rstrip(";").strip()))
    return out


def cut_flood(ins, errs, notes):
    """Remove the flood warp's block: from the first UTCHMMA of the run before the commit onto F to the last wait on F."""
    fw = [i for i, (a, t) in enumerate(ins) if "TRYWAIT" in t and "0x8068" in t]
    if not fw: errs.append("F: no wait on F (0x8068)"); return ins
    fc = max((i for i in range(fw[0]) if ins[i][1].startswith("UTCBAR")), default=None)
    if fc is None: errs.append("F: no commit before the wait on F"); return ins
    lo = fc
    while lo > 0 and not re.search(r"UTCBAR|TRYWAIT|SR_CLOCK|SYNCS|LDTM", ins[lo - 1][1]): lo -= 1
    mm = [i for i in range(lo, fc) if "UTCHMMA" in ins[i][1]]
    if len(mm) != 4: errs.append(f"F: {len(mm)} UTCHMMA in the flood block, want 4 (a loop of 16)")
    first = mm[0] if mm else fc
    notes.append(f"F: flood block {ins[first][0]:04x}..{ins[fw[-1]][0]:04x}: {len(mm)} UTCHMMA, " + ins[fc][1] + ", " + ins[fw[0]][1])
    return ins[:first] + ins[fw[-1] + 1:]


def check(row, ins, npads, flood=0):
    errs, notes = [], []
    STORES = ("n_store", "c_store", "n_store_af", "s_store_af", "l_acq_af", "l_rlx_af", "lb_rlx", "lb_rlx_af", "lb_acq_af")
    ops = cut_flood(list(ins), errs, notes) if flood == 2 and row not in STORES else [(a, t) for a, t in ins]
    idx = lambda pat, start=0: next((i for i in range(start, len(ops)) if re.search(pat, ops[i][1])), None)
    store = row in STORES
    # trial-loop start: the second UCGABAR_WAIT (after the init target's cluster barrier); the init block has one UTCHMMA
    waits = [i for i, (a, t) in enumerate(ops) if "UCGABAR_WAIT" in t]
    start = waits[1] if len(waits) > 1 else 0
    mm = [i for i in range(start, len(ops)) if "UTCHMMA" in ops[i][1]]
    want = 0 if store or row == "t_empty" else (2 * npads + 1 if row in ("q_first", "k_first") else npads + 2 if row in ("k_first_order", "q_first_order") else 2 if row in ("k_first_order2", "q_first_order2") else npads + 1)
    if len(mm) != want: errs.append(f"A: {len(mm)} trial UTCHMMA, want {want}")
    if not store:
        # C: the LDTM and the last TRYWAIT before it
        li = idx(r"^LDTM", start)
        if li is None: errs.append("C: no LDTM")
        else:
            wi = max((i for i in range(start, li) if "TRYWAIT" in ops[i][1]), default=None)
            off = "0x8010" if row in ("q_relay", "k_relay", "q_peer", "k_peer") else "0x8000"
            if wi is None or off not in ops[wi][1]: errs.append(f"C: last TRYWAIT before LDTM is {ops[wi][1] if wi is not None else None}, want {off}")
            else:
                between = [t for a, t in ops[wi + 1:li]]
                bad = [t for t in between if ORDERING.search(t) and not t.startswith("@P0 CCTL.IVALL")]
                if bad: errs.append(f"C: ordering between wait and LDTM: {bad}")
                notes.append("C: " + ops[wi][1] + " .. " + " | ".join(between) + " .. " + ops[li][1])
        # A: signal after the target
        if want:
            ti = mm[npads] if row in ("q_first", "k_first", "k_first_order", "q_first_order") else mm[0] if row in ("k_first_order2", "q_first_order2") else mm[-1]
            sig = {"q_direct": "UTCBAR", "q_relay": "UTCBAR", "q_peer": "UTCBAR", "q_first": "UTCBAR", "k_direct": "SYNCS.ARRIVE",
                   "k_direct_d": "SYNCS.ARRIVE", "k_relay": "SYNCS.ARRIVE", "k_first": "SYNCS.ARRIVE", "k_peer": "SYNCS.ARRIVE",
                   "q_other_w1": "SYNCS.ARRIVE", "q_other_w4": "SYNCS.ARRIVE", "k_other_w1": "SYNCS.ARRIVE",
                   "q_other_nofence": "STS", "q_other_lane": "UTCBAR", "q_other_xsm": "SYNCS.ARRIVE", "k_other_xsm": "SYNCS.ARRIVE",
                   "k_first_order": "SYNCS.ARRIVE", "q_first_order": "UTCBAR", "k_first_order2": "SYNCS.ARRIVE", "q_first_order2": "UTCBAR"}[row]
            if row == "q_first":
                si = idx(r"^UTCBAR", mm[-1])
            else:
                si = next((i for i in range(ti + 1, len(ops)) if re.search(r"UTCBAR|SYNCS\.ARRIVE|^STS(\.\d+)? \[[^\]]*0x8050\]", ops[i][1])), None)
            if si is None or not ops[si][1].startswith(sig): errs.append(f"A: first signal after the target is {ops[si][1] if si else None}, want {sig}")
            else:
                lo = mm[-1] if row == "q_first" else ti
                bad = [t for a, t in ops[lo + 1:si] if ORDERING.search(t) and not (row in ("q_other_xsm", "k_other_xsm") and re.match(r"MEMBAR|ERRBAR|CGAERRBAR", t))]
                if bad: errs.append(f"A: ordering between target and signal: {bad}")
                ck = next((i for i in range(ti + 1, si) if "SR_CLOCK" in ops[i][1]), None)
                if ck is None: errs.append("A: no clock read between the target and the signal")
                notes.append("A: " + " | ".join(t for a, t in ops[ti:si + 1] if not t.startswith("UTCHMMA") or True)[:400])
        # B
        if row in ("q_other_w1", "q_other_w4", "k_other_w1", "q_other_nofence", "q_other_xsm", "k_other_xsm"):
            pat = r"LDS R\d+, \[[^\]]*0x8050\]" if row == "q_other_nofence" else r"TRYWAIT.*0x8018"
            bw = [i for i in range(start, len(ops)) if re.search(pat, ops[i][1])]
            sig = "SYNCS.ARRIVE" if row in ("k_other_w1", "k_other_xsm") else "UTCBAR"
            if not bw: errs.append("B: no wait on S / flag poll")
            else:
                bi = next((i for i in range(bw[-1] + 1, len(ops)) if re.search(r"UTCBAR|SYNCS\.ARRIVE", ops[i][1])), None)
                if bi is None or not ops[bi][1].startswith(sig): errs.append(f"B: signal after its wait is {ops[bi][1] if bi else None}, want {sig}")
                else:
                    bad = [t for a, t in ops[bw[-1] + 1:bi] if ORDERING.search(t)]
                    if bad: errs.append(f"B: ordering between wait and signal: {bad}")
                    notes.append("B: " + " | ".join(t for a, t in ops[bw[-1]:bi + 1]))
        if row == "q_other_lane":
            ui = [i for i in range(start, len(ops)) if ops[i][1].startswith("UTCBAR")]
            notes.append("B(lane): UTCBARs in trial: " + ", ".join(hex(ops[i][0]) for i in ui))
    else:
        if row.startswith("lb_"):  # load direction: A's 8 LDG, then the UTCBAR with no MEMBAR/DEPBAR/FENCE/TRYWAIT between; the value STGs after it
            ld = [i for i in range(start, len(ops)) if ops[i][1].startswith("LDG")]
            if len(ld) < 8: errs.append(f"LB: {len(ld)} LDG"); return errs, notes
            si = idx(r"^UTCBAR", ld[7])
            if si is None: errs.append("LB: no UTCBAR after the loads"); return errs, notes
            if idx(r"^UTCBAR", ld[0]) != si: errs.append("LB: a UTCBAR among the loads")
            bad = [t for a, t in ops[ld[7] + 1:si] if ORDERING.search(t)]
            if bad: errs.append(f"LB: ordering between loads and commit: {bad}")
            want = "LDG.E.STRONG.GPU"
            if any(not ops[i][1].startswith(want) for i in ld[:8]): errs.append("LB: loads not " + want)
            st = [i for i in range(si, len(ops)) if re.match(r"STG\.E desc.*\+0x[0-9a-f]*40\]|STG\.E desc\[UR\d+\]\[R\d+\.64\+0x40\]", ops[i][1])]
            if not st: errs.append("LB: no value store (offset 0x40) after the commit")
            notes.append("LB: " + " | ".join(t for a, t in ops[ld[0]:si + 1]))
            return errs, notes
        if row in ("l_acq_af", "l_rlx_af"):  # ours: SASS only; list the load through the commit and the value's store
            li = idx(r"^LDG", start)
            si = idx(r"^UTCBAR", li) if li is not None else None
            if li is None or si is None: errs.append("L: no LDG then UTCBAR")
            else: notes.append("L: " + " | ".join(t for a, t in ops[li:si + 1]))
            return errs, notes
        st = [i for i in range(start, len(ops)) if re.match(r"STG\.E(\.STRONG\.GPU)? desc", ops[i][1])]
        if len(st) < 8: errs.append(f"N: {len(st)} 4-byte STG")
        else:
            last = st[7]
            sig = "SYNCS.ARRIVE" if row == "c_store" else "UTCBAR"
            si = next((i for i in range(last + 1, len(ops)) if re.search(r"UTCBAR|SYNCS\.ARRIVE", ops[i][1])), None)
            if si is None or not ops[si][1].startswith(sig): errs.append(f"N: signal after stores is {ops[si][1] if si else None}, want {sig}")
            elif row != "c_store":
                bad = [t for a, t in ops[last + 1:si] if ORDERING.search(t)]
                if bad: errs.append(f"N: ordering between stores and commit: {bad}")
            notes.append("N: " + " | ".join(t for a, t in ops[st[0]:(si or last) + 1]))
    return errs, notes


def main():
    path, npads = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 8
    flood = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    ks = kernels(path)
    fails = 0
    for k in sorted(ks):
        row = ROWS[k]
        ins = ks[k]
        errs, notes = check(row, ins, npads, flood)
        print(f"== {row} (probe<{k}>): {'PASS' if not errs else 'FAIL'}")
        for n in notes: print("   " + n)
        for e in errs: print("   FAIL " + e)
        fails += bool(errs)
        print("   key ops: " + " ; ".join(f"{a:04x} {t}" for a, t in ins if KEY.search(t))[:6000])
    print(f"audit: {len(ks) - fails}/{len(ks)} PASS")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
