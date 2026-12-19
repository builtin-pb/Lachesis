"""T1652's SASS audit of one arm against PS, one toolchain. Usage:
    python3 -I -B audit.py ARM arm.sass ps.sass arm.ptxas.log ps.ptxas.log > arm.audit

It reuses hardware/tests/cta2-whole/audit.py's listing parser (opcodes, spills) and its work rule, with PS as the base.
PASS needs every rule; the first line is PASS or FAIL.
- Nothing else changed: every work family (tcgen05, TMA, float and half, MUFU, LDTM, STTM, shared, global and atomic
  accesses) keeps PS's count on the paths a converged warp runs, CAL's clock words (one LDG, four STG) excepted; the
  mbarrier wait probes (SYNCS.*PHASECHK*) and remote arrives (SYNCS.ARRIVE*.RED*) keep PS's counts exactly in every
  arm (the 18 sites change qualifiers, not instructions).
- The edits present, stated before any build from earlier listings: a `.release.cluster` remote arrive lowers to
  MEMBAR.ALL.CTA and MEMBAR.ALL.GPU before it, one per site (T746, T1450's G1), a `.relaxed.cluster` arrive to a bare
  SYNCS.ARRIVE (T1449's G6), and an `.acquire.cluster` wait loop gains two CCTL.IVALL (T1450's A), a relaxed or
  default one none. So RX and DF hold at least 10 fewer MEMBAR.ALL.GPU and at least 16 fewer CCTL than PS; CAL
  keeps PS's MEMBAR and CCTL counts exactly. What the default `.release.cta` arrive lowers to is reported.
- The setmaxnreg plan is met at the entry count ptxas chose (cta2-whole's rule: the softmax asks 192, and the warps
  released to 48 and 80 free enough); spills are reported.
"""
import collections, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "tests", "cta2-whole"))
from audit import opcodes, spills  # noqa: E402  (cta2-whole's parser, not restated)

LESS = {"PS": (0, 0), "RX": (10, 16), "DF": (10, 16), "CAL": (0, 0)}  # fewer MEMBAR.ALL.GPU, fewer CCTL than PS
ALLOWED = {"CAL": {"LDG": 1, "STG": 4}}


def main(arm, sass, base_sass, log, base_log):
    if arm not in LESS:
        raise SystemExit(__doc__)
    full, fam, fall, plan = opcodes(sass)
    bfull, bfam, bfall, _ = opcodes(base_sass)
    lines, ok = [], True

    def rule(good, text):
        nonlocal ok
        ok &= good
        lines.append(f"{'ok  ' if good else 'FAIL'} {text}")

    for f in sorted(set(fam) | set(bfam)):
        want = bfam[f] + ALLOWED.get(arm, {}).get(f, 0)
        rule(fam[f] == want, f"work family {f}: {bfam[f]} in PS, {fam[f]} here ({want} expected)")

    def count(counter, pred):
        return sum(n for op, n in counter.items() if pred(op))

    same = [("mbarrier wait probes (SYNCS.*PHASECHK*)", lambda op: op.startswith("SYNCS") and "PHASECHK" in op),
            ("remote arrives (SYNCS.ARRIVE*.RED*)", lambda op: op.startswith("SYNCS.ARRIVE") and ".RED" in op)]
    for name, pred in same:
        a, b = count(full, pred), count(bfull, pred)
        rule(a == b, f"{name}: {b} in PS, {a} here (unchanged expected)")
    membar_less, cctl_less = LESS[arm]
    g, bg = count(full, lambda op: op == "MEMBAR.ALL.GPU"), count(bfull, lambda op: op == "MEMBAR.ALL.GPU")
    c, bc = count(full, lambda op: op.startswith("CCTL")), count(bfull, lambda op: op.startswith("CCTL"))
    rule(bg - g >= membar_less if membar_less else g == bg,
         f"MEMBAR.ALL.GPU: {bg} in PS, {g} here ({'at least ' + str(membar_less) + ' fewer' if membar_less else 'unchanged'}"
         f" expected)")
    rule(bc - c >= cctl_less if cctl_less else c == bc,
         f"CCTL: {bc} in PS, {c} here ({'at least ' + str(cctl_less) + ' fewer' if cctl_less else 'unchanged'} expected)")
    fences = sorted(op for op in set(full) | set(bfull)
                    if op.startswith(("MEMBAR", "CCTL", "ERRBAR", "CGAERRBAR", "FENCE")))
    lines.append("note fence-like opcodes (PS -> here): " + ", ".join(f"{op} {bfull[op]}->{full[op]}" for op in fences))
    regs, st, ld = spills(log)
    bregs, bst, bld = spills(base_log)
    a = max(plan["TRY_ALLOC"]) if len(plan["TRY_ALLOC"]) == 1 else None
    shaped = plan["DEALLOC"] == {48, 80} and a == 192
    met = shaped and regs is not None and 4 * (regs - 48) + 4 * (regs - 80) >= 8 * (a - regs)
    rule(met, f"setmaxnreg plan: entry {regs} registers (PS {bregs}), releases to {sorted(plan['DEALLOC'])}, softmax "
              f"asks {sorted(plan['TRY_ALLOC'])}: {'met' if met else 'NOT met'}; spill stores {st} B, loads {ld} B "
              f"(PS: {bst}, {bld}; reported)")
    for f in sorted(set(fall) | set(bfall)):
        lines.append(f"note work family {f} in collective fallback blocks: {bfall[f]} in PS, {fall[f]} here")
    print("PASS" if ok else "FAIL")
    print(f"arm {arm}: {sum(full.values())} instructions (PS {sum(bfull.values())})")
    print("\n".join(lines))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    if len(sys.argv) != 6:
        raise SystemExit(__doc__)
    main(*sys.argv[1:])
