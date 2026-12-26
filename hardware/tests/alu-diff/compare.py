#!/usr/bin/env python3
"""ours's comparison (README.md).

    compare.py GEN LITDIR MARKS TAGDIR...

GEN is `gen.py forms`'s output, LITDIR `gen.py litmus`'s (its index.tsv), MARKS the concatenated `evtchk` lines for
LITDIR's files, and each TAGDIR a toolchain's run (`run.sh`'s OUT/<tag>, its res/<id>.out). For each toolchain, every
row of every form is joined with the mark of the litmus file stating its result: PASS (the model admits the machine's
result and not its twin with every result's bit 0 flipped), OPEN (it admits both: a value it leaves open), FAIL (it does
not admit the machine's), REFUSED or NOTCOV (the front end refuses the form by name or does not cover it), UNWRITTEN (a
slot still all prefill), MISSING (no result or no mark). Writes TAGDIR/compare-<MARKS's file name>.txt (per form: rows and marks;
then every FAIL row: form, row, sources, the machine's result, the litmus file) and prints its summary. A control
(`ctl.*`) must FAIL on exactly the rows where its result differs from its original's (fired), or be OPEN on every row
(the model leaves the original open); else the comparison is void. Exit 1 on any FAIL outside the controls, any MISSING
or UNWRITTEN row, a void control, or no control fired.
"""
import collections
import json
import os
import struct
import sys


def rows(path, slots, n=None):
    """The rows of 8-byte slots in `path`; a form without sources has an empty input file and `n` rows."""
    data = open(path, 'rb').read()
    if slots == 0:
        return [() for _ in range(n or 0)]
    return [struct.unpack_from(f'<{slots}Q', data, 8 * slots * i) for i in range(len(data) // (8 * slots))]


NB = {'h': 2, 'r': 4, 'd': 8, 'p': 4}


def main(gen, litdir, marks_path, tagdirs):
    meta = json.load(open(f"{gen}/forms.json"))
    files = {}
    for line in open(f"{litdir}/index.tsv"):
        p = line.rstrip('\n').split('\t')
        if len(p) < 4:
            continue
        name, fid, row, vals = p
        files[(fid, int(row), tuple(int(v, 16) for v in vals.split()))] = name
    marks = {}
    for line in open(marks_path):
        p = line.rstrip('\n').split('\t')
        if len(p) >= 2:
            marks[os.path.basename(p[1])] = (p[0], p[3] if len(p) > 3 else '')
    status = 0
    for td in tagdirs:
        tag = os.path.basename(td.rstrip('/'))
        out = []
        tot = collections.Counter()
        fails = []
        controls = []
        mine = collections.defaultdict(dict)
        for m in meta['forms']:
            fid, ns, dsts = m['id'], len(m['srcs']), m['dsts']
            nb = [NB[k] for (_, k) in dsts]
            res_path = f"{td}/res/{fid}.out"
            ins = rows(f"{gen}/in/{fid}.bin", ns, m['rows'])
            c = collections.Counter()
            if not os.path.exists(res_path):
                c['MISSING'] = len(ins)
            else:
                outs = rows(res_path, len(dsts))
                for i, row in enumerate(ins):
                    if i >= len(outs):
                        c['MISSING'] += 1
                        continue
                    res = tuple(v & ((1 << (8 * b)) - 1) for v, b in zip(outs[i], nb))
                    name = files.get((fid, i, res))
                    mk = marks.get(name, ('MISSING', ''))[0] if name else 'MISSING'
                    if mk == 'PASS' and marks.get(name[:-7] + '.x.litmus', ('MISSING', ''))[0] != 'FAIL':
                        mk = 'OPEN'   # its twin, every result's bit 0 flipped, passes too: the model leaves it open
                    if any(v == 0xa5a5a5a5a5a5a5a5 for v in outs[i]):
                        mk = 'UNWRITTEN'   # a slot still all prefill
                    c[mk] += 1
                    if m.get('control_of'):
                        mine[fid].setdefault('fail', set())
                        if mk == 'FAIL':
                            mine[fid]['fail'].add(i)
                    if mk == 'FAIL' and not m.get('control_of'):
                        fails.append((fid, i, row, res, name))
                mine[fid]['res'] = outs
            tot.update(c)
            if m.get('control_of'):
                # fired: it FAILs on exactly the rows where its result differs from its original's
                o, r = mine[m['control_of']].get('res', []), mine[fid].get('res', [])
                differ = {i for i in range(min(len(o), len(r))) if o[i] != r[i]}
                fired = bool(differ) and mine[fid].get('fail', set()) == differ
                state = 'fired' if fired else 'OPEN' if c['OPEN'] == sum(c.values()) else 'VOID'
                controls.append((fid, c['FAIL'], len(differ), state))
            out.append(f"{fid}\t{m['family']}\t{len(ins)}\t" + ' '.join(f"{k}={v}" for k, v in sorted(c.items())))
        bad = sum(v for k, v in tot.items() if k in ('MISSING', 'UNWRITTEN')) + len(fails)
        # a control the model leaves open (a float control where floats are any value) decides nothing; at least one
        # must fire and none may be void
        ctl_ok = all(st != 'VOID' for *_, st in controls) and any(st == 'fired' for *_, st in controls)
        verdict = 'agree' if bad == 0 and ctl_ok else 'disagree' if fails else 'void' if not ctl_ok else 'missing'
        with open(f"{td}/compare-{os.path.basename(marks_path)}.txt", "w") as fh:
            fh.write(f"toolchain {tag}\n")
            fh.write("controls " + ' '.join(f"{f}:FAIL={a},differ={b},{st}" for f, a, b, st in controls) + "\n")
            fh.write("totals " + ' '.join(f"{k}={v}" for k, v in sorted(tot.items())) + "\n")
            fh.write("\n".join(out) + "\n")
            fh.write(f"FAIL rows (not controls): {len(fails)}\n")
            for fid, i, row, res, name in fails:
                fh.write(f"{fid}\trow {i}\tsrc {' '.join('0x%x' % v for v in row)}\tgpu {' '.join('0x%x' % v for v in res)}"
                         f"\t{name}\n")
            fh.write(f"verdict {verdict}\n")
        failforms = collections.Counter(f[0] for f in fails)
        print(f"{tag}: rows {sum(tot.values())} " + ' '.join(f"{k}={v}" for k, v in sorted(tot.items())) +
              f"; controls {' '.join(st for *_, st in controls)}; FAIL forms {dict(failforms)}; verdict {verdict}")
        if verdict != 'agree':
            status = 1
    return status


if __name__ == '__main__':
    if len(sys.argv) < 5:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:]))
