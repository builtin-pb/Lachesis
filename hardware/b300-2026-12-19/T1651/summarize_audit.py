#!/usr/bin/env python3
"""Collapse audit-<build>.tsv files into one table: for each acc/rel/pos/qn/w/af, each build's verdict
(W: the release store waits on the measured access's completion; -: it does not; a: access issued after the store;
c: wait::st after the store; ?: other; then q if the measured access itself waits on a scoreboard an earlier
Tensor Memory instruction of the trial set; then g if the consumer's LDTM follows a wait on its poll (REL 5, 6), u if
not). Usage: summarize_audit.py audit-*.tsv"""
import sys, collections
tab = collections.OrderedDict(); builds = []
for f in sys.argv[1:]:
    for i, l in enumerate(open(f)):
        if i == 0: continue
        c = l.rstrip('\n').split('\t')
        b, key, wt, cons = c[0], tuple(c[1:7]), c[11], c[13]
        if b not in builds: builds.append(b)
        v = 'W' if wt.startswith('yes') else '-' if wt == 'no' else 'a' if wt.startswith('n/a (access') else \
            'c' if wt.startswith('n/a: wait::st') else '?'
        if c[8].startswith('NO ') or c[9].startswith('NO '): v = '?'
        if 'access waits on the queue: ' in c[-1] and 'access waits on the queue: none' not in c[-1]: v += 'q'
        if cons.startswith('gated'): v += 'g'
        elif cons != '-': v += 'u'
        tab.setdefault(key, {}).setdefault(b, set()).add(v)
print('acc\trel\tpos\tqn\tw\taf\t' + '\t'.join(builds))
for key in sorted(tab, key=lambda k: (k[0], k[1], ['Q','F','C1','C2','C3','CD'].index(k[2]), int(k[3]), int(k[4]), k[5])):
    print('\t'.join(key) + '\t' + '\t'.join(''.join(sorted(tab[key].get(b, {'.'}))) for b in builds))
