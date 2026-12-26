#!/usr/bin/env python3
"""ours (T1469): checks each kern<ARM,FLOOD> in a `cuobjdump -sass` listing keeps the order its row tests.

Each role is found by the barrier it waits on (`SYNCS.PHASECHK` at offset +0x8 EMPTY: W; +0x10 MID: B; +0x18 EMPTY2:
X; +0x0 FULL: C); its arrive is the first `SYNCS.ARRIVE` after its first wait, its region the instructions from its
last wait before that arrive to the arrive.
- W (direct rows): its 16 `ST.E.128` (st.shared::cluster.v4) in its region, with a `MEMBAR.ALL.GPU` (none in cal_rlx,
  whose arrive is relaxed); one `FENCE.VIEW.ASYNC.S` there exactly in wfence and both; two or more `MEMBAR.ALL.GPU` in
  wfence, both, wacq. cal_d0, cal_d2000: every store after W's arrive.
- X (local and chain rows): its 16 `STS.128` in its region with a `MEMBAR.ALL.GPU` (none in l_rcta); one
  `FENCE.VIEW.ASYNC.S` there exactly in l_xfence and c_xfence. c_cal, l_cal: every store after X's arrive.
- Cumulativity rows (l_cum, l_spin*, c_cum*): X's wait, its 16 `STS.128`, then its `BAR.SYNC 0x1, 0x40` with no arrive, fence or
  membar between; every other `BAR.SYNC 0x1, 0x40` (R's, one per unrolled copy) followed by an arrive with a
  `MEMBAR.ALL.GPU` and exactly in c_cum_rfence a `FENCE.VIEW.ASYNC.S` between; B's fence exactly in c_cum_bfence, two or
  more `MEMBAR.ALL.GPU` in B's region exactly in c_cum_bfence and c_cum_bacq.
- B (chain rows): one `FENCE.VIEW.ASYNC.S` in its region exactly in c_bfence; two or more `MEMBAR.ALL.GPU` exactly in
  c_bfence and c_bacq.
- C (every row): its `UBLKCP` after its last FULL wait and before its arrive; one `FENCE.VIEW.ASYNC.S` between them
  exactly in rfence, both and c_cfence.
Local and chain rows: exactly BACKLOG 32-bit `STS` (X's warp's conflicted backlog) between X's wait and its first
`STS.128`. Prints each function's key instructions and PASS or FAIL, then a summary line."""
import re
import sys

ARMS = ["none", "wfence", "rfence", "both", "cal_d0", "cal_d2000", "cal_rlx", "wacq", "wspin2000", "rspin2000",
        "l_none", "l_xfence", "l_spin1000", "l_spin3000", "l_rcta", "l_cal", "l_cum",
        "c_none", "c_xfence", "c_bfence", "c_cfence", "c_bacq", "c_bspin1000", "c_cal",
        "c_cum", "c_cum_bfence", "c_cum_rfence", "c_cum_cfence", "c_cum_bspin1000", "c_cum_bacq", "c_cum_bspin3000"]
BACKLOG = 96  # test.cu's default
CUM = {"l_cum", "l_spin1000", "l_spin3000", "c_cum", "c_cum_bfence", "c_cum_rfence", "c_cum_cfence",
       "c_cum_bspin1000", "c_cum_bacq", "c_cum_bspin3000"}
KEY = re.compile(r"ST\.E\.128|STS\.128|SYNCS\.ARRIVE|SYNCS\.PHASECHK|FENCE\.VIEW\.ASYNC|MEMBAR|UBLKCP|DEPBAR|BRA|BAR\.")


def parse(text):
    out, cur = {}, None
    for line in text.splitlines():
        m = re.search(r"Function : _Z4kernILi(\d+)ELi(\d+)E", line)
        if m:
            cur = (int(m.group(1)), int(m.group(2)))
            out[cur] = []
            continue
        m = re.match(r"\s*/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;", line)
        if cur is not None and m:
            out[cur].append((int(m.group(1), 16), m.group(2)))
    return out


def wait_offset(s):
    m = re.search(r"SYNCS\.PHASECHK\S*\s+\S+\s+\[[^\]+]*\+URZ(?:\+(0x[0-9a-f]+))?\]", s)
    return None if not m else int(m.group(1) or "0", 16)


def check(arm, ins):
    name = ARMS[arm]
    fam = "direct" if arm < 10 else "local" if arm < 17 else "chain"
    at = lambda pat: [i for i, (_, s) in enumerate(ins) if re.search(pat, s)]
    arr, fva, gpu = at(r"SYNCS\.ARRIVE"), at(r"FENCE\.VIEW\.ASYNC\.S"), at(r"MEMBAR\.ALL\.GPU")
    blk = at(r"UBLKCP")
    waits = {}
    for i, (_, s) in enumerate(ins):
        o = wait_offset(s)
        if o is not None:
            waits.setdefault(o, []).append(i)
    why = []

    def role(o):
        if o not in waits:
            return None
        later = [a for a in arr if a > waits[o][0]]
        if not later:
            return None
        a = later[0]
        return max(w for w in waits[o] if w < a), a

    count = lambda xs, lo, hi: sum(lo < x < hi for x in xs)
    if len(blk) != 1:
        return [f"{len(blk)} UBLKCP, not 1"]
    c = role(0x0)
    if not c or not (c[0] < blk[0] < c[1]):
        why.append("C: copy not between its wait and its arrive")
    else:
        want = 1 if name in ("rfence", "both", "c_cfence", "c_cum_cfence") else 0
        if count(fva, c[0], blk[0]) != want:
            why.append(f"C: FENCE.VIEW.ASYNC.S count != {want}")
    if fam != "direct":
        st, x0 = at(r"^STS\.128"), min(waits.get(0x18, [len(ins)]))
        nb = sum(x0 < i < min(st, default=0) for i in at(r"^STS \["))
        if nb != BACKLOG:
            why.append(f"X: {nb} backlog STS between its wait and its stores, want {BACKLOG}")
    if fam == "direct":
        st = at(r"^ST\.E\.128")
        w = role(0x8)
        if len(st) != 16 or not w:
            return why + ["W: stores or wait not found"]
        if name.startswith("cal_d"):
            if not w[1] < min(st):
                why.append("W: a store before its arrive")
        else:
            if not all(w[0] < x < w[1] for x in st):
                why.append("W: a store outside its region")
            ng = count(gpu, max(st), w[1])
            if (ng == 0) != (name == "cal_rlx"):
                why.append(f"W: {ng} MEMBAR.ALL.GPU after the stores")
            if name in ("wfence", "both", "wacq") and ng < 2:
                why.append("W: fence membar missing")
            want = 1 if name in ("wfence", "both") else 0
            if count(fva, max(st), w[1]) != want:
                why.append(f"W: FENCE.VIEW.ASYNC.S count != {want}")
    elif name in CUM:
        st, nb = at(r"^STS\.128"), at(r"BAR\.SYNC\S*\s+0x1, 0x40")
        if len(st) != 16 or 0x18 not in waits:
            return why + ["X: stores or wait not found"]
        xb = [b for b in nb if b > max(st)]
        if not xb or any(max(st) < i < xb[0] for i in arr + fva + gpu) or not min(waits[0x18]) < min(st):
            why.append("X: not wait, stores, then named barrier 1")
        rb = [b for b in nb if b != (xb[0] if xb else None)]
        if not rb:
            why.append("R: no named barrier")
        for b in rb:
            a = [i for i in arr if i > b]
            if not a or any(b < o < a[0] for o in nb):
                why.append(f"R: no arrive after barrier at {ins[b][0]:x}")
                continue
            want = 1 if name == "c_cum_rfence" else 0
            if count(fva, b, a[0]) != want or count(gpu, b, a[0]) == 0:
                why.append(f"R: fences after barrier at {ins[b][0]:x}")
        if fam == "chain":
            b = role(0x10)
            if not b:
                return why + ["B: wait or arrive not found"]
            want = 1 if name == "c_cum_bfence" else 0
            if count(fva, b[0], b[1]) != want:
                why.append(f"B: FENCE.VIEW.ASYNC.S count != {want}")
            ng = count(gpu, b[0], b[1])
            if (ng >= 2) != (name in ("c_cum_bfence", "c_cum_bacq")) or ng == 0:
                why.append(f"B: {ng} MEMBAR.ALL.GPU")
    else:
        st = at(r"^STS\.128")
        x = role(0x18)
        if len(st) != 16 or not x:
            return why + ["X: stores or wait not found"]
        if at(r"BAR\.SYNC\S*\s+0x1, 0x40"):
            why.append("X: a named barrier 1 in a row without R")
        if name in ("c_cal", "l_cal"):
            if not x[1] < min(st):
                why.append("X: a store before its arrive")
        else:
            if not all(x[0] < s < x[1] for s in st):
                why.append("X: a store outside its region")
            ng = count(gpu, max(st), x[1])
            if (ng == 0) != (name == "l_rcta"):
                why.append(f"X: {ng} MEMBAR.ALL.GPU after the stores")
            want = 1 if name in ("l_xfence", "c_xfence") else 0
            if count(fva, max(st), x[1]) != want:
                why.append(f"X: FENCE.VIEW.ASYNC.S count != {want}")
        if fam == "chain":
            b = role(0x10)
            if not b:
                return why + ["B: wait or arrive not found"]
            want = 1 if name == "c_bfence" else 0
            if count(fva, b[0], b[1]) != want:
                why.append(f"B: FENCE.VIEW.ASYNC.S count != {want}")
            ng = count(gpu, b[0], b[1])
            if (ng >= 2) != (name in ("c_bfence", "c_bacq")) or ng == 0:
                why.append(f"B: {ng} MEMBAR.ALL.GPU")
    return why


def main():
    fns = parse(open(sys.argv[1]).read())
    bad = 0
    for (arm, flood) in sorted(fns):
        ins = fns[(arm, flood)]
        why = check(arm, ins)
        print(f"== {ARMS[arm]}_f{flood}: {'PASS' if not why else 'FAIL: ' + '; '.join(why)}")
        for a, s in ins:
            if KEY.search(s):
                print(f"   {a:05x} {s}")
        bad += bool(why)
    print(f"audit: {len(fns)} functions, {bad} FAIL")


if __name__ == "__main__":
    main()
