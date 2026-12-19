#!/usr/bin/env python3
"""TRIHWALU1's SASS audit (README.md): did each form's instruction reach the machine?

    sass.py GEN TAGDIR

For each form, its entry's SASS (TAGDIR/sass/<id>.sass): the global loads (`LDG`) against its sources, each of which the
form reads (a form whose result ptxas computed without loading a source folded it), and whether an instruction of its
family's class appears (FAMILY below; `mov`, the pack and unpack, and `cvt` may be register moves alone). Writes
TAGDIR/sass.txt (per form: loads, sources, family class found, the SASS opcodes) and prints a summary; the forms with a
source not loaded or no instruction of their class are listed by name.
"""
import collections
import json
import re
import sys

FAMILY = {
    'add': r'IADD|LEA|IMAD', 'sub': r'IADD|IMAD|LEA', 'mul': r'IMAD|IMUL|LEA|SHF|IADD', 'mul.hi': r'IMAD|SHF|IADD|SEL',
    'mad.lo': r'IMAD|IADD|LEA', 'mul.wide': r'IMAD', 'mad.wide': r'IMAD',
    'div': r'I2F|MUFU|IMAD\.HI|CALL|SHF|LOP3|SEL|IADD|ISETP', 'rem': r'I2F|MUFU|IMAD|CALL|LOP3|SEL|IADD|ISETP',
    'min': r'VIMNMX|IMNMX|SEL|ISETP', 'max': r'VIMNMX|IMNMX|SEL|ISETP', 'neg': r'IADD|IMAD|LOP3',
    'and': r'LOP3|PLOP3|LOP|PRMT', 'or': r'LOP3|PLOP3|LOP|PRMT', 'xor': r'LOP3|PLOP3|LOP|PRMT', 'not': r'LOP3|PLOP3|LOP',
    'shl': r'SHF|SHL|IMAD\.SHL|LEA|SEL|IMAD\.U32|PRMT|LOP3', 'shr': r'SHF|SHR|SEL|PRMT|SGXT|LOP3|IMAD',
    'bfe': r'SHF|SGXT|BMSK|PRMT|LOP3|SHR|IADD|SEL|IMAD',
    'bfi': r'BMSK|LOP3|SHF|SEL|IADD|PRMT|IMAD|BFI', 'brev': r'BREV', 'bfind': r'FLO', 'popc': r'POPC', 'clz': r'FLO',
    'shf': r'SHF|PRMT|IMAD|LOP3|SEL|MOV', 'prmt': r'PRMT|LOP3|IMAD|MOV|SHF|SEL',
    'lop3': r'LOP3|PLOP3|LOP|MOV|IMAD\.MOV|SEL|CS2R', 'setp': r'ISETP|PLOP3|SEL|LOP3|ISETP\.\w+\.X',
    'selp': r'SEL|FSEL|ISETP', 'cvt': None, 'mov': None, 'pack': None, 'unpack': None, 'chain': r'.',
    'control': r'.',
    'abs': r'IABS|IADD3|SEL', 'dp4a': r'IDP\.4A', 'dp2a': r'IDP\.2A', 'narrow': r'F2FP|F2F', 'rs': r'F2FP\.\S*\.RS',
    'float': r'FADD|FMUL|FFMA|FMNMX|FSETP|FSET|HADD2|HFMA2|HMUL2|HMNMX2|HSETP2|F2F|F2FP|I2F|F2I|MUFU|DADD|DFMA|'
             r'DMUL|DSETP|DMNMX|FCHK|CALL|LOP3|PRMT|IMAD|FSEL|SEL|FMUL2|FADD2|FFMA2|FRND|I2FP|F2IP|HADD2\.F32',
}


def opcodes(path):
    ops = []
    for line in open(path):
        m = re.match(r'\s+/\*[0-9a-f]{4}\*/\s+(@!?U?P\w+\s+)?([A-Z][A-Z0-9_.]*)', line)
        if m:
            ops.append(m.group(2))
    return ops


def main(gen, td):
    meta = json.load(open(f"{gen}/forms.json"))
    out, flagged = [], collections.defaultdict(list)
    counts = collections.Counter()
    for m in meta['forms']:
        fid = m['id']
        try:
            ops = opcodes(f"{td}/sass/{fid}.sass")
        except FileNotFoundError:
            flagged['no SASS'].append(fid)
            continue
        loads = sum(1 for o in ops if o.startswith('LDG'))
        nsrc = len(m['srcs'])
        body = [o for o in ops if not re.match(r'(LDC|LDCU|S2R|S2UR|EXIT|BRA|NOP|LDG|STG)', o)]
        # the harness's own: the thread index, its bound and the two row addresses; a predicate source's
        # `setp.ne.u32` and a predicate destination's `selp.u32` (both sides run them; ptxas may merge them away)
        for h in ['IMAD', 'ISETP.GE.U32.AND', 'IMAD.WIDE.U32', 'IMAD.WIDE.U32']:
            if h in body:
                body.remove(h)
        pat = FAMILY.get(m['family'])
        if any(c == 'pred' for (_, c, _) in m['srcs']) and m['family'] in ('and', 'or', 'xor', 'not', 'mov'):
            pat = r'ISETP|PLOP3|SEL|LOP3'   # predicate logic merges into the compares and selects around it
        found = None if pat is None else any(re.match(pat, o) for o in body)
        if loads < nsrc:
            flagged['a source not loaded'].append(f"{fid} ({loads} of {nsrc})")
        if found is False:
            flagged['no instruction of its class'].append(fid)
        counts['forms'] += 1
        counts['all sources loaded' if loads >= nsrc else 'a source folded'] += 1
        counts['class found' if found else 'class n/a' if found is None else 'class missing'] += 1
        out.append(f"{fid}\t{m['family']}\tLDG {loads}/{nsrc}\t{'class' if found else 'n/a' if found is None else 'MISSING'}"
                   f"\t{' '.join(body)}")
    with open(f"{td}/sass.txt", 'w') as fh:
        fh.write("summary " + ' '.join(f"{k}={v}" for k, v in sorted(counts.items())) + "\n")
        for k, v in flagged.items():
            fh.write(f"{k}: {len(v)}: {' '.join(v)}\n")
        fh.write("\n".join(out) + "\n")
    print(f"{td}: " + ' '.join(f"{k}={v}" for k, v in sorted(counts.items())) +
          ''.join(f"; {k}: {len(v)} ({' '.join(v[:12])}{' ...' if len(v) > 12 else ''})" for k, v in flagged.items()))


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    main(sys.argv[1], sys.argv[2])
