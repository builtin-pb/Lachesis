"""T1652: the SASS of the 18 sites in PS, RX and DF, one toolchain. Usage: python3 -I -B sites.py DIR > DIR/sites.txt
DIR holds PS.sass, RX.sass and DF.sass. In each listing, in order:
- every remote arrive (SYNCS.ARRIVE*.RED*), with the fence-like instructions (MEMBAR, ERRBAR, CGAERRBAR, FENCE, CCTL)
  among the six instructions before it;
- every mbarrier wait probe (SYNCS.*PHASECHK*), with whether a CCTL.IVALL follows it within two instructions (an
  acquiring wait's invalidate).
The three listings hold the same number of each (audit.py checks it), so the k-th of one is the k-th of another; the
lines printed are those where PS and RX, or PS and DF, differ, then counts of the rest.
"""
import re, sys

INSN = re.compile(r"/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;")
OPCODE = re.compile(r"(?:@!?U?P[T0-9]+\s+)?([A-Z][A-Z0-9_.]*)")
FENCES = ("MEMBAR", "ERRBAR", "CGAERRBAR", "FENCE", "CCTL")


def listing(path):
    out = []
    for line in open(path, errors="replace"):
        m = INSN.search(line)
        if m:
            text = " ".join(m.group(2).split())
            op = OPCODE.match(text)
            out.append((m.group(1), text, op.group(1) if op else text))
    return out


def sites(insns):
    arrives, probes = [], []
    for i, (addr, text, op) in enumerate(insns):
        if op.startswith("SYNCS.ARRIVE") and ".RED" in op:
            before = [t for _, t, o in insns[max(0, i - 6):i] if o.startswith(FENCES)]
            arrives.append((addr, text, "; ".join(before) or "-"))
        elif op.startswith("SYNCS") and "PHASECHK" in op:
            cctl = any(o.startswith("CCTL.IVALL") for _, _, o in insns[i + 1:i + 3])
            probes.append((addr, text, "CCTL.IVALL after" if cctl else "-"))
    return arrives, probes


def main(d):
    got = {arm: sites(listing(f"{d}/{arm}.sass")) for arm in ("PS", "RX", "DF")}
    for kind, k in (("remote arrives (fences in the six instructions before)", 0), ("wait probes", 1)):
        ps = got["PS"][k]
        print(f"## {kind}: {len(ps)} in PS")
        same = 0
        for j, p in enumerate(ps):
            rx, df = got["RX"][k][j], got["DF"][k][j]
            if p[2] == rx[2] == df[2]:
                same += 1
                continue
            print(f"#{j + 1}\tPS /*{p[0]}*/ {p[1]} <- {p[2]}")
            print(f"\tRX /*{rx[0]}*/ {rx[1]} <- {rx[2]}")
            print(f"\tDF /*{df[0]}*/ {df[1]} <- {df[2]}")
        print(f"## {kind}: {len(ps) - same} differ, {same} alike in PS, RX and DF\n")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    main(sys.argv[1])
