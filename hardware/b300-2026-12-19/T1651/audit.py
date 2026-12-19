#!/usr/bin/env python3
"""SASS audit for tmem-release (T1651: with REL 5 and 6 and the consumer's AF): for every kernel k<ACC,REL,POS,QN,W,AF>, where the producer's measured Tensor Memory
access and its completion sit relative to the flag's release, and whether anything waits for the access before the
release's store issues.

Usage: audit.py <cuobjdump -sass listing> [build label]   (prints one TSV line per kernel and release site)

Control bits (Volta and later, bits 105-127 of each 128-bit instruction): write scoreboard (set-wr), read scoreboard
(set-rd), wait mask over SB0-SB5. The completion of a tcgen05.ld is its LDTM's set-wr scoreboard; the completion of a
tcgen05.st is the set-wr scoreboard of the FENCE.VIEW.ASYNC.T that wait::st compiles to (TRIBEFORE1, T694, T568).
A DEPBAR on the scoreboard also counts as a wait.

REL 5's release is its SYNCS.ARRIVE; REL 6's is the STS to the address the consumer's spin-loop LDS reads.
For REL 5 and 6 the consumer side is audited too (column consumer): the consumer's poll (its TRYWAIT, or its spin
loop's flag LDS), the first LDTM after it, and the first instruction from the poll to that LDTM that waits on the
poll's scoreboard (the loop's exit test), with any branch between and the NOPs (the after-fence) between.

Columns: build acc rel pos qn w af | site (address of the release's store) | release (the instructions from the MEMBAR
to the store) | access (the measured LDTM/STTM) | completion scoreboard | waited_before_store (yes: by which
instruction; no) | order (issue order of access and store) | notes.
"""
import re
import sys

ACC = {0: "ld", 1: "st"}
REL = {0: "st.release.cta", 1: "fence.acq_rel+st.relaxed", 2: "atom.release.cta", 3: "st.release.cluster",
       4: "st.release.gpu.global", 5: "mbarrier.arrive.relaxed.cluster", 6: "st.relaxed.cta"}
KNAME = r'_Z1kILi(\d)ELi(\d)ELi(\d)ELi(\d+)ELi(\d+)ELi(\d)EEv6Params'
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


def bracket(op):
    m = re.search(r'\[([^\]]*)\]', op)
    return m.group(1) if m else None


def target(op):
    m = re.search(r'0x([0-9a-f]+)\s*$', op)
    return int(m.group(1), 16) if m else None


def flag_poll(code):
    """REL 6: the consumer's spin-loop LDS (a backward branch within 10 instructions after it), or None."""
    for k, i in enumerate(code):
        if opname(i["op"]) == 'LDS':
            for j in range(k + 1, min(k + 11, len(code))):
                t = target(code[j]["op"]) if opname(code[j]["op"]).startswith('BRA') else None
                if t is not None and t <= i["addr"]:
                    return k
    return None


def consumer(code, rel):
    """REL 5 and 6: the consumer's poll, its LDTM, and what between them waits on the poll's answer."""
    if rel == 5:
        polls = [k for k, i in enumerate(code) if opname(i["op"]).startswith('SYNCS.PHASECHK')]
    elif rel == 6:
        k = flag_poll(code)
        polls = [k] if k is not None else []
    else:
        return '-'
    best = None
    for k in polls:
        ld = next((x for x in range(k + 1, len(code)) if opname(code[x]["op"]).startswith('LDTM')), None)
        if ld is not None and (best is None or ld - k < best[1] - best[0]):
            best = (k, ld)
    if best is None:
        return 'NO POLL/LDTM FOUND'
    k, ld = best
    sb = code[k]["wr"]
    wt = next((x for x in range(k + 1, ld + 1) if sb is not None and waits_on(code[x], sb)), None)
    br = [x for x in range((wt if wt is not None else k) + 1, ld) if is_branch(code[x]["op"]) and
          opname(code[x]["op"]) != 'WARPSYNC.ALL']
    nops = sum(1 for x in range(k + 1, ld) if opname(code[x]["op"]) == 'NOP')
    return '%s: poll %04x %s SB%s; %s; LDTM %04x %s; branches after the wait %s; NOPs %d' % (
        'gated' if wt is not None else 'UNGATED', code[k]["addr"], code[k]["op"], sb,
        ('waited at %04x %s' % (code[wt]["addr"], code[wt]["op"])) if wt is not None else 'no wait on it',
        code[ld]["addr"], code[ld]["op"], ','.join('%04x' % code[x]["addr"] for x in br) or 'none', nops)


def audit(funcs, build):
    rows = []
    for name, code in funcs.items():
        m = re.match(KNAME, name)
        if not m:
            continue
        acc, rel, pos, qn, w, af = map(int, m.groups())
        start = len(rows)
        sites = []
        if rel == 5:
            # The arrive is the release: SYNCS.ARRIVE (the consumer's poll is SYNCS.PHASECHK).
            sites = [(k, k) for k, i in enumerate(code) if opname(i["op"]).startswith('SYNCS.ARRIVE')]
        elif rel == 6:
            # The flag's store: an unpredicated STS to the address the consumer's spin-loop LDS reads.
            fp = flag_poll(code)
            fa = bracket(code[fp]["op"]) if fp is not None else None
            sites = [(k, k) for k, i in enumerate(code) if fa is not None and opname(i["op"]) == 'STS' and
                     not i["op"].startswith('@') and bracket(i["op"]) == fa]
        else:
            # Release sites: a MEMBAR followed (within 64 instructions, no branch between) by the flag's store.
            store_ops = ('STS', 'ATOMS', 'STG') if rel != 4 else ('STG',)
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
        cons = consumer(code, rel) if acc == 1 else '-'
        if not sites:
            rows.append([build, ACC[acc], REL[rel], POS[pos], qn, w, af, '-', 'NO RELEASE FOUND', '', '', '', '', cons,
                         ''])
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
                    # ptxas may hoist a relaxed release above the access (C1): report the access after the store.
                    acc_op2 = 'LDTM' if acc == 0 else 'STTM'
                    b2 = next((x for x in range(ks + 1, min(ks + 400, len(code))) if
                               opname(code[x]["op"]).startswith(acc_op2)), None)
                    rows.append([build, ACC[acc], REL[rel], POS[pos], qn, w, af, '%04x' % code[ks]["addr"], rel_txt,
                                 ('%04x %s' % (code[b2]["addr"], code[b2]["op"])) if b2 is not None else
                                 'NO ACCESS FOUND', '-', 'n/a (access after release)' if b2 is not None else '',
                                 ('store %04x before access %04x (hoisted)' % (code[ks]["addr"], code[b2]["addr"]))
                                 if b2 is not None else '', ';'.join(notes)])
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
                rows.append([build, ACC[acc], REL[rel], POS[pos], qn, w, af, '%04x' % code[ks]["addr"], rel_txt,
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
                rows.append([build, ACC[acc], REL[rel], POS[pos], qn, w, af, '%04x' % code[ks]["addr"], rel_txt,
                             ('%04x %s' % (code[a]["addr"], code[a]["op"])) if a is not None else '-', '-',
                             'n/a (access after release)', order, ';'.join(notes)])
        for r in rows[start:]:
            if len(r) == 14:
                r.insert(13, cons)
    return rows


def same_as_q(funcs):
    """For each C1 kernel, whether its code (instructions and scoreboard bits) equals its Q twin's once NOPs are
    dropped and immediates and branch targets masked."""
    norm = {}
    for name, code in funcs.items():
        m = re.match(KNAME, name)
        if m:
            ops = [(re.sub(r'0x[0-9a-f]+', 'X', i["op"]), i["wr"], i["rd"], tuple(i["wait"])) for i in code
                   if opname(i["op"]) != 'NOP']
            norm[tuple(map(int, m.groups()))] = ops
    out = {}
    for (acc, rel, pos, qn, w, af), ops in norm.items():
        if pos == 2 and (acc, rel, 0, qn, w, af) in norm:
            out[(acc, rel, qn, w, af)] = ops == norm[(acc, rel, 0, qn, w, af)]
    return out


if __name__ == '__main__':
    funcs = parse(sys.argv[1])
    build = sys.argv[2] if len(sys.argv) > 2 else sys.argv[1]
    if len(sys.argv) > 3 and sys.argv[3] == '--c1':
        for (acc, rel, qn, w, af), same in sorted(same_as_q(funcs).items()):
            print('\t'.join([build, ACC[acc], REL[rel], str(qn), str(w), str(af),
                             'C1 == Q (but NOPs)' if same else 'C1 differs']))
        sys.exit(0)
    print('\t'.join(['build', 'acc', 'rel', 'pos', 'qn', 'w', 'af', 'store', 'release', 'access', 'completion_sb',
                     'waited_before_store', 'order', 'consumer', 'notes']))
    for r in sorted(audit(funcs, build), key=lambda r: (r[1], r[2], r[3], r[4], r[5], r[6])):
        print('\t'.join(str(x) for x in r))
