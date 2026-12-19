#!/usr/bin/env python3
"""Row lists for tmem-release (T1651). Usage: rows.py PROFILE [LAUNCH_SCALE]
Each line: acc pos rel qn w geom qfar sq mma flood d0 dr launches trials af (test.cu's main reads them).
Profiles:
  tsmoke T1651: one launch of every st row of mbar and rlx (Q, F, C1, C2, C3, CD; Q and F also without the
         consumer's after-fence) and of st.release.cta's F;
  tcpat  T1651: the st rows of mbar (R1 F, R3 Q, R4 F af 0) and rlx (R2 F, and Q and F af 0), with C1, C2, C3 and
         the CD delay sweep beside them, under the default and combined levers and widths 64 and 128 (widest also
         under flood 3), st.release.cta's F and Q beside them;
  smoke  a few rows, one launch each: checks that every kind of row runs;
  sweep  every row (acc x release x Q F C1 C2 C3 x queue 0/4; widths 16, 64 and 128 for st.release.cta), the CD delay
         sweep, and each lever alone, then combined, on st.release.cta's Q, F, C2 and C3;
  stress the Q rows (with F, C2, C3 beside them) of every release whose store some build leaves unwaited, under the
         combined levers, with many launches;
  focus  the widest accesses (64 and 128 columns, which complete latest after the release) with st.release.cta, Q, F,
         C1 and C2, with 256 launches each."""
import sys

prof = sys.argv[1]
scale = int(sys.argv[2]) if len(sys.argv) > 2 else 1
rows = []


def row(acc, pos, rel, qn=4, w=1, geom=1, qfar=0, sq=0, mma=0, flood=0, d0=256, dr=0, launches=16, trials=2048, af=1):
    if acc == 'ld' and sq:
        qn = 0  # the store queue replaces the load queue in ld rows (registers)
    rows.append(f"{acc} {pos} {rel} {qn} {w} {geom} {qfar} {sq} {mma} {flood} {d0} {dr} {launches * scale} {trials} {af}")


ACCS = ['ld', 'st']
RELS = ['cta', 'acqrel', 'atom', 'cluster', 'gpu']
POS5 = ['Q', 'F', 'C1', 'C2', 'C3']


def combined(acc):
    return dict(sq=32, mma=8, flood=1 if acc == 'ld' else 2, w=16)


def wide(acc):  # width 64 (no load or store queue: registers), with the other combined levers
    return dict(combined(acc), w=64, qn=0, sq=0)


def widest(acc, **kw):  # width 128: two-CTA geometry (256 threads), no queue, no MMAs
    return dict(dict(w=128, qn=0, sq=0, geom=2), **kw)


TC = ['mbar', 'rlx']
if prof == 'tsmoke':
    for rel in TC:
        for pos in POS5 + ['CD']:
            row('st', pos, rel, launches=1)
        for pos in ['Q', 'F']:
            row('st', pos, rel, launches=1, af=0)
        row('st', 'F', rel, launches=1, **combined('st'))
        row('st', 'F', rel, launches=1, **widest('st'))
        row('st', 'C2', rel, launches=1, **widest('st'))
    row('st', 'F', 'cta', launches=1)
elif prof == 'tcpat':
    for lv in [dict(), combined('st'), wide('st'), widest('st'), widest('st', flood=3)]:
        for rel in TC:
            for pos, af in [('F', 1), ('Q', 1), ('F', 0), ('Q', 0)]:
                row('st', pos, rel, af=af, launches=64, **lv)
            for pos in ['C1', 'C2', 'C3']:
                row('st', pos, rel, **lv)
        for pos in ['F', 'Q']:
            row('st', pos, 'cta', **lv)
    for rel in TC:
        for dr in (0, 16, 32, 64, 128, 256, 512, 1024, 2048):
            row('st', 'CD', rel, dr=dr)
        for dr in (0, 64, 256, 1024):
            row('st', 'CD', rel, dr=dr, **widest('st'))
elif prof == 'smoke':
    for acc in ACCS:
        for pos in POS5 + ['CD']:
            row(acc, pos, 'cta', launches=1)
        row(acc, 'Q', 'gpu', launches=1)
        row(acc, 'Q', 'cta', launches=1, **combined(acc))
        row(acc, 'Q', 'cta', launches=1, **wide(acc))
        row(acc, 'Q', 'cta', launches=1, **widest(acc))
        row(acc, 'C2', 'cta', launches=1, **widest(acc))
        row(acc, 'Q', 'cta', geom=2, flood=3, launches=1)
elif prof == 'sweep':
    for acc in ACCS:
        for rel in RELS:
            for pos in POS5:
                for qn in (0, 4):
                    row(acc, pos, rel, qn=qn)
        for pos in POS5:
            for qn in (0, 4):
                row(acc, pos, 'cta', qn=qn, w=16)
            row(acc, pos, 'cta', qn=0, w=64)
            row(acc, pos, 'cta', **widest(acc))
            row(acc, pos, 'cta', **widest(acc, flood=3))
        for qn in (0, 4):
            for dr in (0, 16, 32, 64, 128, 256, 512, 1024, 2048):
                row(acc, 'CD', 'cta', qn=qn, dr=dr)
        for dr in (0, 64, 256, 1024):
            row(acc, 'CD', 'cta', qn=0, w=64, dr=dr)
            row(acc, 'CD', 'cta', dr=dr, **widest(acc))
        levers = [dict(sq=16), dict(sq=64), dict(mma=8), dict(flood=1), dict(flood=2), dict(flood=3), dict(qfar=1),
                  dict(geom=2), dict(geom=2, flood=3), dict(d0=0), dict(d0=4096), combined(acc), wide(acc)]
        for lv in levers:
            for pos in ['Q', 'F', 'C2', 'C3']:
                row(acc, pos, 'cta', **lv)
elif prof == 'stress':
    for acc in ACCS:
        for rel in ['cta', 'atom', 'cluster', 'acqrel']:
            lvs = [combined(acc), dict(combined(acc), w=1), dict(sq=64, flood=3), dict(geom=2, flood=3, w=16),
                   dict(mma=8, qfar=1)] + ([wide(acc), widest(acc), widest(acc, flood=3, d0=0)] if rel == 'cta' else [])
            for lv in lvs:
                for pos in ['Q', 'F', 'C2', 'C3']:
                    row(acc, pos, rel, launches=128 if pos == 'Q' else 16, **lv)
elif prof == 'focus':
    for acc in ACCS:
        for lv in [widest(acc), widest(acc, flood=3), widest(acc, d0=0), widest(acc, d0=4096), wide(acc)]:
            for pos in ['Q', 'F', 'C1', 'C2']:
                row(acc, pos, 'cta', launches=256, **lv)
else:
    sys.exit('unknown profile ' + prof)
print('\n'.join(rows))
