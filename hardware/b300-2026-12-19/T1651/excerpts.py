#!/usr/bin/env python3
"""SASS excerpts for T1651: for each listing and each kernel named below (st rows, QN 4, W 1), the producer's measured
STTM through its release and the next two instructions, and the consumer's poll through its LDTM, each instruction
with its write and read scoreboards and wait mask (audit.py decodes the control bits).
Usage: excerpts.py <label>=<cuobjdump -sass listing> ..."""
import sys
from audit import parse, opname, KNAME, flag_poll

KERNELS = [  # (rel, pos, af, what)
    (5, 1, 1, 'R1: mbar F (arrive.relaxed.cluster after the before-fence; consumer after-fence)'),
    (6, 1, 1, 'R2: rlx F (st.relaxed flag after the before-fence; consumer after-fence)'),
    (5, 0, 1, 'R3: mbar Q (no before-fence)'),
    (5, 1, 0, 'R4: mbar F, no consumer after-fence'),
    (6, 0, 1, 'rlx Q (no before-fence)'),
]


def show(code, lo, hi):
    for i in code[lo:hi + 1]:
        print('  %04x  %-64s wr=%s rd=%s wait=%s' % (i["addr"], i["op"], '-' if i["wr"] is None else i["wr"],
                                                     '-' if i["rd"] is None else i["rd"],
                                                     ','.join(map(str, i["wait"])) or '-'))


for arg in sys.argv[1:]:
    label, path = arg.split('=', 1)
    funcs = parse(path)
    for rel, pos, af, what in KERNELS:
        name = '_Z1kILi1ELi%dELi%dELi4ELi1ELi%dEEv6Params' % (rel, pos, af)
        code = funcs.get(name)
        print('== %s  %s  (%s)' % (label, what, name))
        if code is None:
            print('  not in this listing')
            continue
        if rel == 5:
            sites = [k for k, i in enumerate(code) if opname(i["op"]).startswith('SYNCS.ARRIVE')]
            polls = [k for k, i in enumerate(code) if opname(i["op"]).startswith('SYNCS.PHASECHK')]
        else:
            fp = flag_poll(code)
            fa = code[fp]["op"].split('[')[1].split(']')[0]
            sites = [k for k, i in enumerate(code) if opname(i["op"]) == 'STS' and not i["op"].startswith('@') and
                     '[%s]' % fa in i["op"]]
            polls = [fp]
        for s in sites:
            a = max(x for x in range(s) if opname(code[x]["op"]) == 'STTM')
            print(' producer')
            show(code, a, s + 2)
        p = polls[0]
        ld = next(x for x in range(p + 1, len(code)) if opname(code[x]["op"]).startswith('LDTM'))
        print(' consumer')
        show(code, p, ld)
