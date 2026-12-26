#!/usr/bin/env python3
"""SASS audit for tmem-release: for every kernel k<ACC,REL,POS,QN,W>, where the producer's measured Tensor Memory
access and its completion sit relative to the flag's release, and whether anything waits for the access before the
release's store issues.

Usage: audit.py <cuobjdump -sass listing> [build label]   (prints one TSV line per kernel and release site)

Control bits (Volta and later, bits 105-127 of each 128-bit instruction): write scoreboard (set-wr), read scoreboard
(set-rd), wait mask over SB0-SB5. The completion of a tcgen05.ld is its LDTM's set-wr scoreboard; the completion of a
tcgen05.st is the set-wr scoreboard of the FENCE.VIEW.ASYNC.T that wait::st compiles to (ours, T694, T568).
A DEPBAR on the scoreboard also counts as a wait.

Columns: build acc rel pos qn w | site (address of the release's store) | release (the instructions from the MEMBAR
to the store) | access (the measured LDTM/STTM) | completion scoreboard | waited_before_store (yes: by which
instruction; no) | order (issue order of access and store) | notes.
"""
import re
import sys

ACC = {0: "ld", 1: "st"}
REL = {0: "st.release.cta", 1: "fence.acq_rel+st.relaxed", 2: "atom.release.cta", 3: "st.release.cluster",
       4: "st.release.gpu.global"}
POS = {0: "Q", 1: "F", 2: "C1", 3: "C2", 4: "C3", 5: "CD"}


def parse(path):
    funcs = {}
    cur = None
    ins = None
    for l in open(path):
        m = re.match(r'\s*Function : (\S+)', l)
        if m:
            cur = m.group(1)
            funcs[cur] = []
            continue
        m = re.match(r'\s*/\*([0-9a-f]{4,6})\*/\s+(.*?);\s*/\* (0x[0-9a-f]+) \*/', l)
        if m:
            ins = (int(m.group(1), 16), m.group(2).strip())
            continue
        m = re.match(r'\s*/\* (0x[0-9a-f]+) \*/', l)
        if m and ins is not None and cur is not None:
            c = int(m.group(1), 16) >> 41
            wb = (c >> 5) & 7
            rb = (c >> 8) & 7
            wm = (c >> 11) & 63
            funcs[cur].append({
                "addr": ins[0], "op": ins[1],
                "wr": wb if wb != 7 else None, "rd": rb if rb != 7 else None,
                "wait": [i for i in range(6) if wm >> i & 1]})
            ins = None
    return funcs


def opname(op):
    s = re.sub(r'^@!?U?P[T0-9]+\s+', '', op)
    return s.split()[0] if s else ''


def waits_on(i, sb):
    """True if the instruction waits for every operation on scoreboard sb: its wait mask, or DEPBAR.LE SBn, 0.
    A DEPBAR.LE SBn, k with k > 0 waits only until k operations remain, which proves nothing about the last one."""
    if sb in i["wait"]:
        return True
    m = re.search(r'DEPBAR(?:\.\w+)*\s+SB(\d),\s*(0x[0-9a-f]+|\d+)', i["op"])
    return bool(m and int(m.group(1)) == sb and int(m.group(2), 0) == 0)


def is_branch(op):
    n = opname(op)
    return n.startswith('BRA') or n.startswith('BSYNC') or n.startswith('BSSY') or n.startswith('EXIT') or \
        n.startswith('CALL') or n.startswith('RET') or n.startswith('WARPSYNC')


def queue_waits(code, a):
    """The scoreboards the measured access at index a waits on that an earlier Tensor Memory instruction of the same
    trial (since the last BAR) set: a hidden wait on the queue, e.g. for a queued store to read registers the access
    reuses (the critic's finding on b3)."""
    out = []
    for sb in code[a]["wait"]:
        for x in range(a - 1, -1, -1):
            n = opname(code[x]["op"])
            if n.startswith('BAR'):
                break
            if n.startswith(('LDTM', 'STTM', 'UTC')) and sb in (code[x]["rd"], code[x]["wr"]):
                out.append('SB%d=%s@%04x.%s' % (sb, n, code[x]["addr"], 'rd' if code[x]["rd"] == sb else 'wr'))
                break
    return 'access waits on the queue: ' + (','.join(out) if out else 'none')


def audit(funcs, build):
    rows = []
    for name, code in funcs.items():
        m = re.match(r'_Z1kILi(\d)ELi(\d)ELi(\d)ELi(\d+)ELi(\d+)EEv6Params', name)
        if not m:
            continue
        acc, rel, pos, qn, w = map(int, m.groups())
        # Release sites: a MEMBAR followed (within 64 instructions, no branch between) by the flag's store.
        store_ops = ('STS', 'ATOMS', 'STG') if rel != 4 else ('STG',)
        sites = []
        for k, i in enumerate(code):
            if opname(i["op"]).startswith('MEMBAR'):
                for j in range(k + 1, min(k + 65, len(code))):
                    n = opname(code[j]["op"])
                    if is_branch(code[j]["op"]) and n != 'WARPSYNC.ALL':
                        break
                    if n.startswith(store_ops):
                        sites.append((k, j))
                        break
        seen = set()
        sites = [s for s in sites if not (s[1] in seen or seen.add(s[1]))]
        # st.release.cluster and .gpu compile to MEMBAR.ALL.CTA; MEMBAR.ALL.GPU: report the site from the first.
        if not sites:
            rows.append([build, ACC[acc], REL[rel], POS[pos], qn, w, '-', 'NO RELEASE FOUND', '', '', '', '', ''])
            continue
        for (km, ks) in sites:
            rel_txt = ' ; '.join(code[x]["op"] for x in range(km, ks + 1))
            notes = []
            if pos in (0, 1, 2):
                # The measured access is the last LDTM/STTM before the MEMBAR in straight-line code.
                acc_op = 'LDTM' if acc == 0 else 'STTM'
                a = None
                for x in range(km - 1, -1, -1):
                    if is_branch(code[x]["op"]) and opname(code[x]["op"]) not in ('WARPSYNC',):
                        notes.append('branch between access and release at %04x' % code[x]["addr"])
                        break
                    if opname(code[x]["op"]).startswith(acc_op):
                        a = x
                        break
                if a is None:
                    rows.append([build, ACC[acc], REL[rel], POS[pos], qn, w, '%04x' % code[ks]["addr"], rel_txt,
                                 'NO ACCESS FOUND', '', '', '', ';'.join(notes)])
                    continue
                if acc == 0:
                    sb = code[a]["wr"]
                    comp_at = a
                else:
                    # completion: the first FENCE.VIEW.ASYNC.T after the STTM (wait::st), if before the store
                    comp_at = None
                    for x in range(a + 1, len(code)):
                        if opname(code[x]["op"]).startswith('FENCE.VIEW.ASYNC.T'):
                            comp_at = x
                            break
                    sb = code[comp_at]["wr"] if comp_at is not None else None
                    if comp_at is not None and comp_at > ks:
                        notes.append('wait::st (FENCE.VIEW.ASYNC.T at %04x) after the store' % code[comp_at]["addr"])
                waited = 'no'
                if acc == 1 and (comp_at is None or comp_at > ks):
                    waited = 'n/a: wait::st after the store'
                elif sb is None:
                    waited = 'no scoreboard'
                else:
                    lo = comp_at + 1 if comp_at is not None and comp_at < ks else a + 1
                    for x in range(lo, ks + 1):
                        if waits_on(code[x], sb):
                            waited = 'yes: %04x %s' % (code[x]["addr"], code[x]["op"])
                            break
                order = 'access %04x before store %04x' % (code[a]["addr"], code[ks]["addr"])
                notes.append(queue_waits(code, a))
                rows.append([build, ACC[acc], REL[rel], POS[pos], qn, w, '%04x' % code[ks]["addr"], rel_txt,
                             '%04x %s' % (code[a]["addr"], code[a]["op"]), 'SB%s' % sb, waited, order,
                             ';'.join(notes)])
            else:
                # Calibrations C2, C3, CD: the measured access is the first LDTM/STTM after the store.
                acc_op = 'LDTM' if acc == 0 else 'STTM'
                a = None
                skip = qn if pos == 4 else 0   # C3: the queue follows the release, the measured access is last
                for x in range(ks + 1, len(code)):
                    if opname(code[x]["op"]).startswith(acc_op):
                        if skip == 0:
                            a = x
                            break
                        skip -= 1
                order = ('store %04x before access %04x' % (code[ks]["addr"], code[a]["addr"])) if a is not None \
                    else 'NO ACCESS AFTER STORE'
                # Count the accesses of this kind before the store since the last BAR (the queue in C2/CD).
                nq = 0
                for x in range(km - 1, -1, -1):
                    if opname(code[x]["op"]).startswith('BAR'):
                        break
                    if opname(code[x]["op"]).startswith(acc_op):
                        nq += 1
                notes.append('%d %s before the release since the rendezvous' % (nq, acc_op))
                if a is not None:
                    notes.append(queue_waits(code, a))
                rows.append([build, ACC[acc], REL[rel], POS[pos], qn, w, '%04x' % code[ks]["addr"], rel_txt,
                             ('%04x %s' % (code[a]["addr"], code[a]["op"])) if a is not None else '-', '-',
                             'n/a (access after release)', order, ';'.join(notes)])
    return rows


def same_as_q(funcs):
    """For each C1 kernel, whether its code (instructions and scoreboard bits) equals its Q twin's once NOPs are
    dropped and immediates and branch targets masked."""
    norm = {}
    for name, code in funcs.items():
        m = re.match(r'_Z1kILi(\d)ELi(\d)ELi(\d)ELi(\d+)ELi(\d+)EEv6Params', name)
        if m:
            ops = [(re.sub(r'0x[0-9a-f]+', 'X', i["op"]), i["wr"], i["rd"], tuple(i["wait"])) for i in code
                   if opname(i["op"]) != 'NOP']
            norm[tuple(map(int, m.groups()))] = ops
    out = {}
    for (acc, rel, pos, qn, w), ops in norm.items():
        if pos == 2 and (acc, rel, 0, qn, w) in norm:
            out[(acc, rel, qn, w)] = ops == norm[(acc, rel, 0, qn, w)]
    return out


if __name__ == '__main__':
    funcs = parse(sys.argv[1])
    build = sys.argv[2] if len(sys.argv) > 2 else sys.argv[1]
    if len(sys.argv) > 3 and sys.argv[3] == '--c1':
        for (acc, rel, qn, w), same in sorted(same_as_q(funcs).items()):
            print('\t'.join([build, ACC[acc], REL[rel], str(qn), str(w), 'C1 == Q (but NOPs)' if same else 'C1 differs']))
        sys.exit(0)
    print('\t'.join(['build', 'acc', 'rel', 'pos', 'qn', 'w', 'store', 'release', 'access', 'completion_sb',
                     'waited_before_store', 'order', 'notes']))
    for r in sorted(audit(funcs, build), key=lambda r: (r[1], r[2], r[3], r[4], r[5])):
        print('\t'.join(str(x) for x in r))
