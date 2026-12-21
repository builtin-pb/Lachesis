#!/usr/bin/env python3
"""TRIFUZZ1's comparison (README.md).

    compare.py LITDIR MARKS...

LITDIR is `gen.py litmus`'s output (its index.tsv: file, program, row, toolchains, values), each MARKS a file of
`evtchk` lines over its files. Prints the marks per toolchain and the twins' share decided (a file PASS whose twin FAILs:
the model fixes the result there; both PASS: it leaves it open), then every file that is not PASS: FAIL (the model does
not admit the machine's result: a disagreement to localize with `gen.py slice`), and files without a mark (the checker
stopped on its batch). Exit 1 if any FAIL or unmarked file.
"""
import collections
import os
import sys


def main(litdir, marks_paths):
    marks = {}
    for mp in marks_paths:
        for line in open(mp):
            p = line.rstrip('\n').split('\t')
            if len(p) >= 2 and p[1].endswith('.litmus'):
                marks[os.path.basename(p[1])] = (p[0], p[3] if len(p) > 3 else '')
    by_tag = collections.defaultdict(collections.Counter)
    twins = collections.Counter()
    bad, unmarked = [], []
    n = 0
    for line in open(f"{litdir}/index.tsv"):
        f, prog, row, tags, vals = line.rstrip('\n').split('\t')
        n += 1
        m, verdict = marks.get(f, ('UNMARKED', ''))
        for t in tags.split(','):
            by_tag[t][m] += 1
        tw = f[:-7] + '.x.litmus'
        if os.path.exists(f"{litdir}/{tw}"):
            tm = marks.get(tw, ('UNMARKED', ''))[0]
            twins[(m, tm)] += 1
        if m == 'UNMARKED':
            unmarked.append(f)
        elif m != 'PASS':
            bad.append((m, f, prog, row, tags, vals, verdict))
    print(f"files {n}")
    for t, c in sorted(by_tag.items()):
        print(f"  {t}: " + ' '.join(f"{k} {v}" for k, v in sorted(c.items())))
    print("twins (file mark, twin mark): " + ', '.join(f"{a}/{b} {v}" for (a, b), v in sorted(twins.items())))
    for b in bad:
        print('\t'.join(b))
    print(f"unmarked {len(unmarked)}" + (': ' + ' '.join(unmarked[:20]) if unmarked else ''))
    return 1 if bad or unmarked else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1], sys.argv[2:]))
