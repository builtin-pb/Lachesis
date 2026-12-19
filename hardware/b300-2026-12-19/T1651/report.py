#!/usr/bin/env python3
"""Tabulate tmem-release outputs. Usage: report.py [--by KEYS] OUT/<profile>-x<scale>-<tc>.txt ...
One TSV line per row and toolchain: the row's settings, its counts, the release's mean issue time and the access's
mean completion time (cycles from t0), trials whose consumer access issued before the producer's access reported
completion (open: gap < 0) and those more than 64 cycles before (open64: gap < -64), and wrong trials among them.
Gap bins split at -1024, -512, -256, -128, -64, -32, -16, 0, 16, 64, 256, 1024 cycles.
--by KEYS (comma-separated, from tc and the settings, e.g. acc,rel,pos) sums the counts and bins over the other keys.
T1651: rows carry af (0: no consumer after-fence)."""
import re, sys
keys = ['acc', 'rel', 'pos', 'qn', 'w', 'geom', 'qfar', 'sq', 'mma', 'flood', 'd0', 'dr', 'af', 'launches']
vals = ['trials', 'words', 'wrong', 'wrong_trials', 'garbage', 'tmo', 'resident_max', 'mmatmo', 'rel_issue', 'done']
args = sys.argv[1:]
by = None
audit = None
if args and args[0] == '--audit':
    audit = args[1]
    args = args[2:]
if args and args[0] == '--by':
    by = args[1].split(',')
    args = args[2:]
ckeys = ['op', 'sh', 'sy', 'cp', 'geom', 'flood', 'd0', 'e0', 'dr', 'launches']
cvals = ['trials', 'seen', 'wrong', 'lost', 'garbage', 'uwrong', 'mmatmo', 'resident_max', 'rel_issue', 'done']
rows, notes = [], []
if any(re.match(r'c(smoke|sweep|stress)-', f.split('/')[-1]) for f in args):
    keys, vals = ckeys + (['sass'] if audit else []), cvals
sass = {}


def sass_of(tc, d):
    if tc not in sass:
        sass[tc] = {}
        for i, l in enumerate(open('%s/caudit-%s.tsv' % (audit, tc))):
            c = l.rstrip('\n').split('\t')
            if i:
                sass[tc][tuple(c[1:5])] = 'waited' if c[8] == 'yes' else 'unwaited'
    return sass[tc][(d['op'], d['sy'], d['sh'], d['cp'])]



for f in args:
    tc = re.sub(r'\.txt$', '', f.split('/')[-1]).split('-')[-1]
    for l in open(f):
        if l.startswith('row '):
            d = dict(re.findall(r'(\w+)=([^\s|]+)', l))
            d['tc'] = tc
            if audit and 'op' in d:
                d['sass'] = sass_of(tc, d)
            d['b'] = [int(x) for x in d['gap_bins'].split(',')]
            d['wb'] = [int(x) for x in d['wrong_bins'].split(',')]
            rows.append(d)
        elif l.startswith(('exit=', 'WATCHDOG', 'CUDA error', 'unsupported', 'bad row')):
            notes.append('# %s %s' % (tc, l.strip()))
if by is None:
    print('\t'.join(['tc'] + keys + vals + ['open', 'open64', 'wrong_open', 'gap_bins', 'wrong_bins']))
    for d in rows:
        print('\t'.join([d['tc']] + [d[k] for k in keys] + [d[k] for k in vals] +
                        [str(sum(d['b'][:8])), str(sum(d['b'][:5])), str(sum(d['wb'][:8])), d['gap_bins'],
                         d['wrong_bins']]))
else:
    sums = ['trials', 'words', 'wrong', 'wrong_trials', 'garbage', 'tmo', 'mmatmo'] if keys[0] != 'op' else \
        ['trials', 'seen', 'wrong', 'lost', 'garbage', 'uwrong', 'mmatmo']
    agg = {}
    for d in rows:
        a = agg.setdefault(tuple(d[k] for k in by), {'rows': 0, 'b': [0] * len(d['b']), 'wb': [0] * len(d['b']),
                                                      **{s: 0 for s in sums}})
        a['rows'] += 1
        for s in sums:
            a[s] += int(d[s])
        a['b'] = [x + y for x, y in zip(a['b'], d['b'])]
        a['wb'] = [x + y for x, y in zip(a['wb'], d['wb'])]
    print('\t'.join(by + ['rows'] + sums + ['open', 'open64', 'wrong_open', 'gap_bins', 'wrong_bins']))
    for k in sorted(agg):
        a = agg[k]
        print('\t'.join(list(k) + [str(a['rows'])] + [str(a[s]) for s in sums] +
                        [str(sum(a['b'][:8])), str(sum(a['b'][:5])), str(sum(a['wb'][:8])),
                         ','.join(map(str, a['b'])), ','.join(map(str, a['wb']))]))
for n in notes:
    print(n)
