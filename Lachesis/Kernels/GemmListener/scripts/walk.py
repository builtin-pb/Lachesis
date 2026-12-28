"""Writes walks through the text: for a stretch of lines, one rule of Rules/Meets/Copies/Products/WalkArith a line, with every register's number.

A value is a Lin (a number, or a sum of named numbers), an Adr (byte `o` of rank `r`'s block) or an Ind (0 or 1 by a proposition). What the script cannot reckon a caller gives in `over`: line -> value, or (value, proof)."""
import re, os
D = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.dirname(D)
LINES = [l.rstrip('\n').split(': ', 1)[1] for l in open(D + '/lines.txt')]

def top(s):
    out, d, cur = [], 0, ''
    for ch in s:
        if ch in '([{': d += 1
        if ch in ')]}': d -= 1
        if ch == ',' and d == 0: out.append(cur.strip()); cur = ''
        else: cur += ch
    out.append(cur.strip()); return out
class I: pass
def parse(l):
    x = I(); g = top(l[1:-1])[0]; ins = l[1:-1][len(g) + 1:].strip().replace('Instr.', '', 1)
    m = re.match(r'some \((\d+), (true|false)\)', g); x.g = int(m.group(1)) if m else None; x.gs = m and m.group(2) == 'true'
    x.s = ins; x.k = ins.split()[0]; x.src = [int(r) for r in re.findall(r'Src\.(?:reg|disp) (\d+)', ins)]; x.dst = []; x.to = None
    if x.k == 'alu':
        m = re.match(r'alu \((.*)\) (\d+) \[([^\]]*)\]$', ins); x.op = m.group(1).replace('AluOp.', ''); x.dst = [int(m.group(2))]; x.args = [a.replace('Src.', '') for a in top(m.group(3))] if m.group(3) else []
    elif x.k in ('ld', 'tcLd', 'unpack'): x.dst = [int(r) for r in re.search(r'\[([\d, ]+)\]', ins).group(1).split(',')]
    elif x.k in ('shfl', 'elect'): m = re.match(r'\w+ (?:\([^)]*\) )?(\d+) (\d+)', ins); x.dst = [int(m.group(1)), int(m.group(2))]
    elif x.k in ('waitLoop', 'arrive'): x.dst = [int(re.search(r'\) (\d+) \(Src\.disp', ins).group(1))]
    elif x.k == 'test': x.dst = [int(ins.split(') ', 1)[1].split()[0])]
    elif x.k in ('mapa', 'clcQuery'): x.dst = [int(ins.split()[1])]
    elif x.k == 'bra': x.to = int(ins.split()[1])
    return x
CODE = [parse(l) for l in LINES]
LIVE = [set() for _ in range(len(CODE) + 1)]
# registers read only on ways that no launch enters
NEVER = {243, 454, 455, 479, 634, 973, 974, 975, 999}
ch = True
while ch:
    ch = False
    for i in reversed(range(len(CODE))):
        x = CODE[i]
        su = [] if x.k == 'exit' else ([x.to] + ([i + 1] if x.g is not None else []) if x.k == 'bra' else [i + 1])
        if i in (288, 565, 1162): su = [x.to]
        o = set().union(*[LIVE[j] for j in su]) if su else set()
        n = (o if x.g is not None and x.k != 'bra' else o - set(x.dst)) | set(x.src) | ({x.g} if x.g is not None else set())
        if n != LIVE[i]: LIVE[i] = n; ch = True

class Lin:
    def __init__(s, c=0, t=None): s.c = c; s.t = {a: q for a, q in (t or {}).items() if q}
    def lit(s): return s.c if not s.t else None
    def __str__(s):
        if not s.t: return str(s.c)
        ps = [a if q == 1 else f'{q} * {a}' for a, q in s.t.items()] + ([str(s.c)] if s.c else [])
        return ps[0] if len(ps) == 1 and '*' not in ps[0] else '(' + ' + '.join(ps) + ')'
    def __add__(s, o):
        t = dict(s.t)
        for a, q in o.t.items(): t[a] = t.get(a, 0) + q
        return Lin(s.c + o.c, t)
    def mul(s, n): return Lin(s.c * n, {a: q * n for a, q in s.t.items()})
class Adr:
    def __init__(s, r, o): s.r = r; s.o = o if isinstance(o, Lin) else L(o)
    def __str__(s): return f'(adr {s.r} {s.o})'
    def lit(s): return None
class Ind:
    def __init__(s, p, v=None): s.p = p; s.v = v          # v: its truth on this way, with a proof term
    def __str__(s): return f'(ind ({s.p}))'
    def lit(s): return None
class Unk:
    """An election's predicate, or a query's: 0 or not, by what the thread was told."""
    def __init__(s, n, v=None): s.n = n; s.v = v
    def __str__(s): return s.n
    def lit(s): return None
def A(name): return Lin(0, {name if re.match(r'^[\w.]+$', name) or name[0] == '(' else f'({name})': 1})
def L(n): return Lin(n)
RK = '(rk k t.1)'

def ev(op, a):
    o = op.split()[0]; w = 2 ** int(op.split()[1]) if len(op.split()) > 1 and op.split()[1].isdigit() else 2 ** 32
    if o == 'mov': return a[0]
    if o == 'add': return (a[0] + a[1]) % w
    if o == 'sub': return (a[0] - a[1]) % w
    if o == 'mulLo': return a[0] * a[1] % w
    if o == 'madLo': return (a[0] * a[1] + a[2]) % w
    if o == 'mulHi': return a[0] * a[1] // w
    if o == 'and': return (a[0] & a[1]) % w
    if o == 'or': return (a[0] | a[1]) % w
    if o == 'xor': return (a[0] ^ a[1]) % w
    if o == 'shl': return (a[0] << min(a[1], 64)) % w
    if o == 'shr' and 'false' in op: return (a[0] % w) >> min(a[1], 64)
    if o == 'selp': return a[1] if a[2] == 0 else a[0]
    if o == 'not': return w - 1 - a[0] % w
    if o == 'neg': return (-a[0]) % w
    if o == 'cvt': return a[0] % 2 ** int(op.split()[2]) % w
    if o == 'setp':
        m = re.match(r'setp \(Cmp\.(\w+)\) (\d+) (\w+)', op); c = m.group(1); w = 2 ** int(m.group(2)); x, y = a[0] % w, a[1] % w
        if m.group(3) == 'true': x, y = [z - w if z >= w // 2 else z for z in (x, y)]
        return int({'eq': x == y, 'ne': x != y, 'lt': x < y, 'ge': x >= y, 'le': x <= y, 'gt': x > y}[c])
    raise Exception(op)

HM = '(by omega)'
# the parameter's fields that the contract gives, with proofs from `hh : …` (`Setup.half`)
KNOWN = {1956: 0, 1968: A('(field k 1968 4)'), 1932: 2, 1936: 2 ** 31, 1940: 0, 1944: 2, 1948: 2 ** 31, 1952: 0}
KP = {1956: 'h.host.swizzle', 1968: 'rfl', 1932: 'hh.1', 1936: 'hh.2.1', 1940: 'hh.2.2.1', 1944: 'hh.2.2.2.1', 1948: 'hh.2.2.2.2.1', 1952: 'hh.2.2.2.2.2'}
class Walk:
    """A stretch from line `pc` with the registers `regs`; `st` is what the thread was told (`q`), `m` the meetings; what is left at its end is the goal of the last `?_`."""
    def __init__(s, pc, regs, m='m', st='q', over=None, hi='rfl', **o):
        s.pc = pc; s.r = dict(regs); s.m = m; s.dm = 0; s.st = st; s.over = over or {}; s.o = o; s.out = []; s.n = 0; s.since = 0; s.vars = 0
    def regs(s, r=None): return '[' + ', '.join(f'({a}, {v})' for a, v in (s.r if r is None else r).items()) + ']'
    def emit(s, rule, dst=(), intro='', left='?_'):
        s.out.append(f'  refine {rule} {intro}{left}'); s.n += 1; s.since += 1
        for a, v in dst: s.r = {a: v, **{b: c for b, c in s.r.items() if b != a}}
    def opd(s, a):
        k = a.split()
        if k[0] == 'reg': return s.r[int(k[1])]
        if k[0] == 'imm': return L(int(k[1]))
        if k[0] == 'shared': return 'SHARED'
        raise Exception(a)
    def sel(s, live):
        keep = {a: s.r[a] for a in sorted(s.r) if a in live}
        s.out.append(f"  refine Go.sel (b' := {s.regs(keep)}) {'⟨' + 'rfl, ' * len(keep) + 'trivial⟩' if keep else 'trivial'} ?_"); s.r = keep; s.since = 0
    def run(s, stop):
        while True:
            s.step()
            if s.pc == stop: s.sel((LIVE[s.pc] - NEVER) | s.o.get('keep', set())); return s
            if s.since >= 24: s.sel(LIVE[s.pc] | s.o.get('keep', set()))
            if s.n > 5000: raise Exception('too long')
    def alu(s, x):
        pc = s.pc; op = x.op; a = [s.opd(z) for z in x.args]; dst = x.dst[0]; o = op.split()[0]
        ns = '[' + ', '.join(f'{RK} * 2 ^ 24 + 1024' if z == 'SHARED' else str(z) for z in a) + ']'
        def go(v, pf='rfl'): s.emit(f'Go.alu (pc := {pc}) (ns := {ns}) (w := {v}) h rfl rfl rfl rfl rfl {pf}', [(dst, v)])
        if pc in s.over:
            z = s.over[pc]
            if isinstance(z, tuple): go(*z); return
            if z == 'any': s.emit(f'Go.any (pc := {pc}) (ns := {ns}) h rfl rfl rfl rfl {s.o["any"](op, a)} fun v{dst} e{dst} =>', [(dst, A(f'v{dst}'))], intro=' '); return
            v = z
        else: v = None
        lits = [z != 'SHARED' and z.lit() is not None for z in a]
        if v is None and all(lits): go(L(ev(op, [z.c for z in a]))); return
        if o == 'mov' and a[0] == 'SHARED': go(Adr(RK, 0), 'sMov'); return
        if o == 'mov': go(a[0]); return
        if o == 'selp' and isinstance(a[2], Ind):
            if v is None and a[2].v is not None and not (s.o.get('ind') and a[0].lit() == 1 and a[1].lit() == 0):
                t, pf = a[2].v; v = a[0] if t else a[1]; go(v, f'(selInd ({"ite_eq_left" if t else "ite_eq_right"} {pf}).symm)'); return
            if v is None and a[0].lit() == 1 and a[1].lit() == 0: go(a[2], '(a_sel_ind ..)'); return
            go(v, '(selInd (by split <;> omega))'); return
        if o == 'selp' and isinstance(a[2], Unk): s.emit(f'Go.any (pc := {pc}) (ns := {ns}) h rfl rfl rfl rfl ⟨_, (gives_apply rfl).2 rfl⟩ fun v{dst} _ =>', [(dst, A(f'v{dst}'))], intro=' '); return
        if o == 'selp' and lits[2]: go(a[1] if a[2].c == 0 else a[0]); return
        if o == 'xor' and isinstance(a[1], Ind): go(v, '(xorInd (by decide) (by omega) (by split <;> omega))'); return
        if o == 'setp':
            m = re.match(r'setp \(Cmp\.(\w+)\) (\d+) (\w+)', op); c = m.group(1)
            if isinstance(a[0], Ind) and lits[1] and c in ('eq', 'ne'):
                neg = (a[1].c == 0) == (c == 'eq'); p = a[0].p; tv = a[0].v
                if tv is not None and neg: tv = (not tv[0], f'(not_not_intro {tv[1]})' if tv[0] else tv[1])
                go(Ind(f'¬({p})' if neg else p, tv), f'ind{c.capitalize()}{a[1].c}'); return
            if v is not None:
                if isinstance(v, Ind): go(v, f'({c}Ind (by omega))'); return
                go(v, f"((a_{c if c in ('eq', 'ne') else c + 'u'} ..).trans ({'ind_one' if v.c else 'ind_zero'} (by omega)))"); return
        if op == 'or 1' and lits[0] and a[0].c == 1 and isinstance(a[1], Ind): go(L(1), 'ind1Or'); return
        if op in ('or 1', 'and 1') and isinstance(a[0], Ind) and v is None:
            n = o.capitalize()
            if lits[1]:
                k_ = (1, None) if op == 'or 1' and a[1].c else (0, None) if op == 'and 1' and not a[1].c else None
                go(L(k_[0]) if k_ else a[0], f'ind{n}{a[1].c}'); return
            go(Ind(f"({a[0].p}) {'∨' if o == 'or' else '∧'} ({a[1].p})"), f"ind_{o}"); return
        if o == 'add' and isinstance(a[0], Adr): go(v or Adr(a[0].r, a[0].o + a[1]), f'(sAdd (by omega) (by omega) (by omega))'); return
        if o == 'and' and isinstance(a[0], Adr) and a[1].lit() == 4278190072: go(Adr(f'(lead {a[0].r})', a[0].o), '(sLead (by omega) (by omega) (by omega))'); return
        if o == 'add': go(v or a[0] + a[1], '((a_add ..).trans (by omega))'); return
        if o == 'madLo': go(v or a[0].mul(a[1].c) + a[2], '((a_mad ..).trans (by omega))'); return
        if o == 'shl': go(v or a[0].mul(2 ** a[1].c), f'((a_shl (P := {2 ** a[1].c}) (by decide)).trans (by omega))'); return
        if o == 'shr': go(v, f'((a_shr_div (P := {2 ** a[1].c}) (by decide)).trans (by omega))'); return
        if o == 'sub': go(v, '((a_sub_nat (by omega) (by omega)).trans (by omega))'); return
        if o == 'mulLo': go(v or a[0].mul(a[1].c), '((a_mul ..).trans (by omega))'); return
        if o == 'cvt': go(v or a[0], '((a_cvt ..).trans (by omega))'); return
        raise Exception((pc, op, [str(z) for z in a]))
    def truth(s, r):
        """The truth of a predicate on this way: (whether, a proof that the register is not 0, or is 0)."""
        z = s.r[r]
        if z.lit() is not None: return bool(z.c), '(by decide)' if z.c else 'rfl'
        if isinstance(z, Unk): return z.v
        t, pf = z.v; return t, f'(ind_ne.2 {pf})' if t else f'(ind_zero {pf})'
    def ent(s): return f"(hi := rfl) (hm := {HM})"
    def step(s):
        pc = s.pc; x = CODE[pc]; P = f'(pc := {pc})'; reg = lambda p: s.r[int(re.search(p, x.s).group(1))]
        SM = '(by unfold smBytes; omega)'; PL = '(by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega)'
        s.pc += 1
        if x.k == 'alu' and x.g is None: s.pc = pc; s.alu(x); s.pc += 1; return
        if x.k == 'bra':
            if x.g is None: s.emit(f'Go.jump {P} h rfl rfl'); s.pc = x.to; return
            t, pf = s.truth(x.g)
            if t: s.emit(f'Go.taken {P} h rfl rfl rfl {pf}'); s.pc = x.to
            else: s.emit(f'Go.past {P} h rfl rfl rfl {pf}')
            return
        if x.g is not None:
            t, pf = s.truth(x.g)
            if t != x.gs: s.emit(f"Go.{'past' if x.gs else 'overNot'} {P} h rfl rfl rfl {pf}"); return
            if x.k == 'alu':
                a = s.opd(x.args[0]); assert x.op == 'mov' and a.lit() is not None
                if x.gs: s.emit(f'Go.aluYes {P} (ns := [{a}]) (v := {a}) h rfl rfl rfl rfl rfl rfl rfl {pf}', [(x.dst[0], a)])
                else: s.emit(f'Go.movNot {P} h rfl rfl rfl {pf}', [(x.dst[0], a)])
                return
            if x.k == 'clcQuery':
                u = s.r[x.src[0]]; l = re.search(r'\(some \((\d+), (\d+)\)\)', x.s).groups(); v = A(f'(bits {u} {l[0]} {l[1]})')
                s.emit(f'Go.field {P} h rfl rfl rfl {pf} rfl {s.o["yes"]}', [(x.dst[0], v)]); return
            if x.k == 'mapa':
                a, z = [s.r[q] for q in x.src]; v = Adr(z, a.o); s.emit(f'Go.mapaYes {P} (r := {a.r}) (o := {a.o}) h rfl rfl rfl {pf} rfl rfl (by omega) {SM} (by omega)', [(x.dst[0], v)]); return
            if x.k == 'arrive': s.arrive(x, pc, pf); return
            raise Exception((pc, x.s))
        if x.k == 'clcQuery':
            u = s.r[x.src[0]]; s.emit(f'Go.yes {P} h rfl rfl rfl', [(x.dst[0], Ind(f'more {u} = true', s.o['more']))]); return
        if x.k == 'fence': s.emit(f'Go.fence {P} h rfl rfl rfl {HM} {s.o["lead"] if s.ents and s.ents[-1][3] == "true" else "nofun"}'); return
        if x.k == 'waitLoop':
            a = reg(r'disp (\d+)'); p = re.search(r'\(Phase\.parity\) \(Src\.reg (\d+)\)', x.s); u = s.r[int(p.group(1))]
            s.emit(f"Go.wait {P} (r := {a.r}) (o := {a.o}) (u := {u}) h rfl rfl rfl {HM} (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl {SM} {PL} (by rw [parity_odd] <;> omega)", [(x.dst[0], L(1))]); return
        if x.k == 'test':
            a = reg(r'disp (\d+)'); u = s.r[int(re.search(r'\(Phase\.parity\) \(Src\.reg (\d+)\)', x.s).group(1))]
            s.emit(f"Go.query {P} (r := {a.r}) (o := {a.o}) (u := {u}) h rfl rfl rfl {HM} (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl {SM} {PL} (by rw [parity_odd] <;> omega) fun v{x.dst[0]} =>", [(x.dst[0], Unk(f'v{x.dst[0]}'))], intro=' '); return
        if x.k == 'arrive': s.arrive(x, pc, None); return
        if x.k == 'mapa':
            a, z = [s.r[q] for q in x.src]; s.emit(f'Go.mapa {P} (r := {a.r}) (o := {a.o}) h rfl rfl rfl rfl (by omega) {SM} (by omega)', [(x.dst[0], Adr(z, a.o))]); return
        if x.k == 'elect' and s.o.get('open'):
            s.emit(f"Go.elect0 {P} h rfl rfl rfl {HM} rfl", [(x.dst[0], A('(el t)')), (x.dst[1], Ind('ln t = el t', s.o['flag']))]); s.dm += 1; return
        if x.k == 'elect':
            s.emit(f"Go.elect {P} h rfl rfl rfl {HM} rfl fun u{pc} z{pc} =>", [(x.dst[0], A(f'z{pc}')), (x.dst[1], Unk(f'u{pc}', s.o.get('flag')))], intro=' '); s.dm += 1
            if s.o.get('split'): s.args = f' u{pc} z{pc}'
            return
        if x.k == 'barWarp': s.emit(f'Go.wbar {P} h rfl rfl rfl {HM} rfl'); s.dm += 1; return
        if x.k == 'exit': s.out.append(f'  exact Go.mono (Go.exit (n := 0) {P} h rfl rfl) (by omega)'); s.n += 2; return
        if x.k == 'ld' and 'Space.param' in x.s and '(Src.imm' in x.s:
            o = int(re.search(r'\(Src\.imm (\d+)\)', x.s).group(1)) - 262144; w = int(re.search(r'param\)\) (\d+) \[', x.s).group(1))
            if len(x.dst) == 2: s.emit(f'Go.param2 {P} (o := {o}) h rfl rfl rfl rfl (by decide) (by decide)', [(x.dst[i], A(f'(field k {o + 4 * i} 4)')) for i in range(2)]); return
            s.emit(f'Go.param {P} (o := {o}) h rfl rfl rfl rfl (by decide) (by decide) (by decide)', [(x.dst[0], A(f'(field k {o} {w})'))]); return
        if x.k == 'prefetchMap':
            v = reg(r'disp (\d+)').c; s.emit(f'Go.prefetch {P} (o := {v - 2 ** 42 - 2 ** 18}) h rfl rfl rfl rfl (by decide)'); return
        if x.k == 'shfl': s.emit(f'Go.shfl {P} h rfl rfl rfl {HM} rfl rfl rfl rfl', [(x.dst[0], A('(wp t)')), (x.dst[1], L(1))]); s.dm += 1; return
        if x.k == 'mbInit':
            a = reg(r'disp (\d+)'); c = s.r[x.src[1]]
            s.emit(f"Go.init {P} (o := {a.o}) (cnt := {c}) h rfl rfl rfl {HM} {s.o['lead']} (dA rfl (by omega) (by omega) (by decide) rfl) rfl {SM} (by omega) (by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega) rfl"); return
        if x.k == 'cluArrive': s.emit(f'Go.cluArr {P} h rfl rfl rfl {HM}'); s.dm += 1; return
        if x.k == 'cluWait': s.emit(f'Go.cluWait {P} h rfl rfl rfl {HM}'); s.dm += 1; return
        if x.k == 'ld' and 'Space.param' in x.s:
            o = int(re.search(r'\(Src\.disp 10 64 (\d+)\)', x.s).group(1)); hd = '(by decide)'
            if len(x.dst) == 1: s.emit(f"Go.known {P} (o := {o}) (z := {KNOWN[o]}) h rfl rfl rfl rfl (by decide) (by decide) {KP[o]}", [(x.dst[0], KNOWN[o] if isinstance(KNOWN[o], Lin) else L(KNOWN[o]))]); return
            zs = [KNOWN[o + 4 * i] for i in range(4)]
            s.emit(f"Go.known4 {P} (o := {o}) {' '.join(f'(z{i} := {z})' for i, z in enumerate(zs))} h rfl rfl rfl rfl (by decide) (by decide) {' '.join(KP[o + 4 * i] for i in range(4))}", [(x.dst[i], L(zs[i])) for i in range(4)]); return
        if x.k == 'alloc': s.emit(f'Go.alloc {P} h rfl rfl rfl {HM} (dA rfl (by omega) (by omega) (by decide) rfl) rfl'); s.dm += 1; return
        if x.k == 'relinquish': s.emit(f'Go.relinquish {P} h rfl rfl rfl {HM} (Nat.succ_pos _)'); s.dm += 1; return
        if x.k == 'dealloc': s.emit(f'Go.dealloc {P} h rfl rfl rfl {HM} (Nat.succ_pos _) rfl rfl fun q\' =>', intro=' '); s.dm += 1; return
        if x.k == 'bar' and 'arrive' in x.s:
            i, c = [s.r[q].c for q in x.src]; s.emit(f'Go.barArr {P} (id := {i}) (c := {c}) h rfl rfl rfl {HM} rfl rfl rfl (by decide)'); s.dm += 1; return
        if x.k == 'ld' and '(Src.shared 1408)' in x.s:
            s.emit(f'Go.ptr {P} h rfl rfl rfl {HM} ptrOpd fun e{pc} =>', [(x.dst[0], A(f'e{pc}'))], intro=' '); s.args += f' e{pc}'; return
        if x.k == 'unpack':
            v = s.opd(re.search(r'\((Src\.reg \d+)\)', x.s).group(1).replace('Src.', '')); s.emit(f'Go.unpack {P} (v := {v}) h rfl rfl rfl', [(x.dst[0], L(v.c % 2 ** 32)), (x.dst[1], L(v.c >> 32))]); return
        if x.k == 'mma':
            q, st, tl, acc = s.o['mma']; en = s.r[x.src[-1]]
            s.emit(f"Go.mma {P} (s := {st}) (c := {tl}) (g := {q}) (acc := {acc}) (e := {en}) h rfl rfl rfl {HM} {s.o['lead']} rfl rfl rfl rfl rfl {'(by simp [ind])' if en.lit() is None else 'rfl'} (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx; rw [hx]; rfl) (by omega) (by omega) (by decide) rfl"); return
        if x.k == 'commit':
            a = reg(r'disp (\d+)'); u = s.r[x.src[1]]
            s.emit(f"Go.commit {P} (ds := {s.o['commit'][pc]}) (o := {a.o}) (u := {u}) h rfl rfl rfl {HM} {s.o['lead']} (dA rfl (by omega) (by omega) (by decide) rfl) rfl (by decide) (by decide) (by decide) {SM} (by simp only [emptyAt, tfullAt] <;> omega)"); return
        if x.k == 'policy': s.emit(f'Go.policy {P} h rfl rfl rfl (by decide)'); return
        if x.k == 'cpBulk' and 'Win.cluster' in x.s:
            D_, B = [s.r[int(q)] for q in re.findall(r'disp (\d+)', x.s)][:2]; cx, cy, cz = [s.r[int(q)] for q in re.search(r'\[\[Src\.reg (\d+), Src\.reg (\d+), Src\.reg (\d+)\]\]', x.s).groups()]
            act = s.o['load'][pc]
            s.emit(f"{act['rule']} {P} (ds := {act['ds']}) (o := {D_.o}) (o' := {B.o}) (x := {cx}) (y := {cy}) (z := {cz}) (p := {act['p']}) h rfl rfl {HM} {s.o['fl']} (dA rfl (by omega) (by omega) (by decide) rfl) rfl {act['arr']} (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl (by omega) (by omega) (by omega) {act['mask']} (by unfold smBytes; omega) (by unfold smBytes; omega) (by simp only [rowsAt, colsAt] <;> omega) (by simp only [fullAt] <;> omega) (by omega)")
            return
        if x.k == 'tryCancel':
            a, z = [s.r[int(q)] for q in re.findall(r'disp (\d+)', x.s)]
            s.emit(f"Go.ask {P} (s := {s.o['slot']}) h rfl rfl rfl {HM} {s.o['lead']} (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (dA rfl (by omega) (by omega) (by decide) (by unfold ansAt; omega)) (by omega)"); return
        if x.k == 'ld' and 'Space.shared' in x.s and x.s.split(')) ')[1].startswith('16'):
            c, sl = s.o['ans']
            s.emit(f"Go.answer {P} (s := {sl}) (c := {c}) h rfl rfl rfl {HM} (dA rfl (by omega) (by omega) (by decide) (by unfold respAt; omega)) (by omega)", [(x.dst[0], A(f'(a {c})'))]); return
        raise Exception((pc, x.s))
    def arrive(s, x, pc, yes):
        P = f'(pc := {pc})'; SM = '(by unfold smBytes; omega)'; PL = '(by simp only [fullAt, emptyAt, tfullAt, temptyAt, ansAt, backAt, goAt, askedAt, doneAt] <;> omega)'
        a = s.r[int(re.search(r'disp (\d+)', x.s).group(1))]; cl = '(Win.cluster)' in x.s; m = re.search(r'\(Src\.imm 1\) \(Src\.(\w+) (\d+)\)', x.s); tx = s.r[int(m.group(2))] if m.group(1) == 'reg' else L(int(m.group(2)))
        dA = '(dA rfl (by omega) (by omega) (by decide) rfl)'; rk = s.o.get('rank', {}).get(pc, 'rfl')
        if yes: s.emit(f'Go.arriveYes {P} (r := {a.r}) (o := {a.o}) (tx := {tx}) h rfl rfl rfl {yes} rfl {HM} (by omega) {dA} rfl {SM} {rk} {PL} rfl (by decide) fun v{x.dst[0]} =>', [(x.dst[0], A(f'v{x.dst[0]}'))], intro=' ')
        else: s.emit(f"Go.arrive {P} (r := {a.r}) (o := {a.o}) (tx := {tx}) h rfl rfl rfl {HM} {'(.inr ⟨rfl, by omega⟩)' if cl else '(.inl ⟨rfl, rfl⟩)'} {dA} rfl {SM} {rk} {PL} rfl (by decide) fun v{x.dst[0]} =>", [(x.dst[0], A(f'v{x.dst[0]}'))], intro=' ')

    # ---- the statement ----
    def start(s): s.pc0, s.r0 = s.pc, dict(s.r); s.ents = []; s.args = ''; return s
    def entry(s, act, lead='false'): s.ents.append((s.pc, s.dm, act, lead))
    def theorem(s, name, hyps, V='(v + 1)', J='0', cl=2, bind='', qe='q', pre=(), acts=None, F='F', tail=None, cle=None):
        mm = lambda dm: s.m if dm == 0 else f'({s.m} + {dm})'
        es = [f'⟨{V}, {J}, {l}, {mm(dm)}, {act}, {lead}⟩' for l, dm, act, lead in s.ents]
        F0 = ' :: '.join(es + [F]); one = F0 if not es else f'({F0})'
        cont = f'\n    (cont : {bind}Go k d t a n {s.pc} {mm(s.dm)} {cl if cle is None else cle} {qe} {s.regs()} {F})' if tail is None else ''
        N = f'(n + {s.n})' if tail is None else str(s.n)
        return f'theorem {name} (h : Setup k d) {hyps}{cont} :\n    Go k d t a {N} {s.pc0} {s.m} {cl} q {s.regs(s.r0)} {one} := by\n  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)\n' + ''.join(f'  {p}\n' for p in pre) + '\n'.join(s.out) + (f'\n  exact cont{s.args}\n' if tail is None else '\n')

def regs_at(pc, regs):
    r = {q: regs[q] for q in sorted(regs) if q in LIVE[pc] - NEVER}; assert LIVE[pc] - set(r) <= NEVER, (pc, LIVE[pc] ^ set(r)); return r
def abbrev(name, args, regs, doc): return f'/-- {doc} -/\nabbrev {name} {{k : KLaunch}} (t : Thread k) {args} : Regs :=\n  [' + ', '.join(f'({a}, {v})' for a, v in regs.items()) + ']\n'

HEAD = '''import Kernels.GemmListener.%s

/-! # %s

Written by `scripts/%s`. -/

namespace Lachesis.GemmListener
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

'''
TAIL = '''
end
end Lachesis.GemmListener
'''
