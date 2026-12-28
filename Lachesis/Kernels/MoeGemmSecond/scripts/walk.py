"""Writes the walks through the text: for each stretch of lines, the rules of Rules/Meets/... in order, with every register's number."""
import re, os
D = os.path.dirname(os.path.abspath(__file__))
LINES = []
for l in open(D + '/lines.txt'):
    l = l.rstrip('\n')
    m = re.match(r'^\d+: (.*)$', l)
    LINES.append(m.group(1) if m else l)

def split_top(s):
    out, d, cur = [], 0, ''
    for ch in s:
        if ch in '([': d += 1
        if ch in ')]': d -= 1
        if ch == ',' and d == 0: out.append(cur.strip()); cur = ''
        else: cur += ch
    if cur.strip(): out.append(cur.strip())
    return out

class I: pass
def parse(l):
    assert l[0] == '(' and l[-1] == ')', l
    g, ins = split_top(l[1:-1])[0], None
    ins = l[1:-1][len(g) + 1:].strip()
    x = I(); x.g = None
    m = re.match(r'some \((\d+), true\)', g)
    if m: x.g = int(m.group(1))
    x.s = ins
    x.srcs = [int(r) for r in re.findall(r'reg (\d+)', ins)] + [int(r) for r in re.findall(r'disp (\d+)', ins)]
    x.dst = []
    m = re.match(r'alu \((.*)\) (\d+) \[(.*)\]$', ins)
    if m:
        x.k = 'alu'; x.op = m.group(1); x.dst = [int(m.group(2))]; x.args = split_top(m.group(3))
        if x.op.startswith('fcvt'): x.op = 'toBf'
    else:
        x.k = ins.split()[0]
        if x.k == 'ld': x.dst = [int(re.search(r'\[(\d+)\]', ins).group(1))]
        if x.k in ('shfl', 'elect'):
            r = re.findall(r'(?<![\w.])(\d+)', ins); x.dst = [int(r[0]), int(r[1])]
        if x.k == 'waitLoop': x.dst = [int(re.search(r'\) (\d+) \(disp', ins).group(1))]; x.srcs = [r for r in x.srcs if r != x.dst[0]]
        if x.k == 'arrive': x.dst = [int(re.search(r'\) (\d+) \(disp', ins).group(1))]
        if x.k == 'mapa': x.dst = [int(ins.split()[1])]
        if x.k == 'tcLd': x.dst = [int(r) for r in re.search(r'\[([\d, ]+)\]', ins).group(1).split(',')]
        if x.k == 'bra': x.to = int(ins.split()[1])
    return x
CODE = [parse(l) for l in LINES]

def succ(i):
    x = CODE[i]
    if x.k == 'exit': return []
    if x.k == 'bra': return [x.to] + ([i + 1] if x.g is not None else [])
    return [i + 1]
LIVE = [set() for _ in range(len(CODE) + 1)]
ch = True
while ch:
    ch = False
    for i in reversed(range(len(CODE))):
        x = CODE[i]; o = set()
        for j in succ(i): o |= LIVE[j]
        n = o if (x.g is not None and x.k != 'bra') else o - set(x.dst)
        n = n | set(x.srcs) | ({x.g} if x.g is not None else set())
        if n != LIVE[i]: LIVE[i] = n; ch = True

# read on a path that is never taken without them
for i in range(len(CODE)):
    if not (266 <= i <= 273 or 352 <= i <= 354): LIVE[i] -= {210, 213}
    if not 1318 <= i <= 1341: LIVE[i] -= {1104, 1107}
# the registers that hold the 32 counts, named together once all are loaded
CNT = range(86, 118)
for l in LIVE:
    if set(CNT) <= l: l -= set(CNT); l.add('cnts')
# ---- numbers ----
class Lin:
    def __init__(s, c=0, t=None): s.c = c; s.t = {a: q for a, q in (t or {}).items() if q}
    def lit(s): return s.c if not s.t else None
    def __str__(s):
        if not s.t: return str(s.c)
        ps = [a if q == 1 else f'{q} * {a}' for a, q in s.t.items()]
        if s.c: ps.append(str(s.c))
        return ps[0] if len(ps) == 1 and '*' not in ps[0] else '(' + ' + '.join(ps) + ')'
    def __add__(s, o):
        t = dict(s.t)
        for a, q in o.t.items(): t[a] = t.get(a, 0) + q
        return Lin(s.c + o.c, t)
    def mul(s, n): return Lin(s.c * n, {a: q * n for a, q in s.t.items()})
class Adr:
    def __init__(s, o, lead=False): s.o = o; s.lead = lead
    def __str__(s): return f"(adr {'(ld t.1)' if s.lead else 't.1'} {s.o})"
    def lit(s): return None
class Par:
    def __init__(s, p, f=0): s.p = p; s.f = f
    def __str__(s): return f'(1 - {s.p})' if s.f else s.p
    def lit(s): return None
def A(name): return Lin(0, {name: 1})
def L(n): return Lin(n)

def ev(op, a):
    w = 2 ** (int(op.split()[1]) if len(op.split()) > 1 and op.split()[1].isdigit() else 32)
    o = op.split()[0]
    if o == 'mov': return a[0]
    if o == 'add': return (a[0] + a[1]) % w
    if o == 'sub': return (a[0] - a[1]) % w
    if o == 'mulLo': return a[0] * a[1] % w
    if o == 'madLo': return (a[0] * a[1] + a[2]) % w
    if o == 'mulWide': return a[0] * a[1]
    if o == 'and': return (a[0] & a[1]) % w
    if o == 'or': return (a[0] | a[1]) % w
    if o == 'xor': return (a[0] ^ a[1]) % w
    if o == 'shl': return (a[0] << min(a[1], 32)) % w
    if o == 'shr' and 'false' in op: return (a[0] % w) >> min(a[1], 32)
    if o == 'min': return min(a[0] % w, a[1] % w)
    if o == 'selp': return a[1] if a[2] == 0 else a[0]
    if o == 'not': return w - 1 - a[0] % w
    if o == 'div': return a[0] // a[1]
    if o == 'cvt': return a[0] % 2 ** 32
    if o == 'pack': return a[0] % w + w * (a[1] % w)
    if o == 'setp':
        m = re.match(r'setp \(Cmp\.(\w+)\) (\d+) (\w+)', op); c = m.group(1); w = 2 ** int(m.group(2)); x, y = a[0] % w, a[1] % w
        if m.group(3) == 'true': x, y = [z - w if z >= w // 2 else z for z in (x, y)]
        return int({'eq': x == y, 'ne': x != y, 'lt': x < y, 'gt': x > y, 'ge': x >= y}[c])
    raise Exception(op)

class Walk:
    """One stretch, from line `pc` with the registers `regs`, and the goal that is left at its end as `cont`."""
    def __init__(s, pc, regs, m='m', cl='cl', W='W', over=None, opts=None):
        s.pc = pc; s.r = dict(regs); s.m0 = m; s.dm = 0; s.cl0 = cl; s.dcl = 0; s.W = W; s.out = []; s.n = 0; s.over = over or {}; s.o = opts or {}
        s.pc0 = pc; s.r0 = dict(regs); s.since = 0
    def regs(s, r):
        z = [f'({a}, {v})' for a, v in r.items() if a != 'cnts']
        return '(' + ' :: '.join(z + ['cnts k']) + ')' if 'cnts' in r else '[' + ', '.join(z) + ']'
    def emit(s, rule, dst=(), intro=''):
        s.out.append(f'  refine {rule} {intro}?_'); s.n += 1
        for a, v in dst:
            s.r = {**{a: v}, **{b: c for b, c in s.r.items() if b != a}}
        s.since += 1
    def opd(s, a):
        k = a.split()
        if k[0] == 'reg' and int(k[1]) in CNT and 'cnts' in s.r: return A(f'(MoeGemmSecond.count k {int(k[1]) - CNT[0]})')
        if k[0] == 'reg': return s.r[int(k[1])]
        if k[0] == 'imm': return Lin(int(k[1]))
        if k[0] == 'shared': return 'SHARED'
        raise Exception(a)
    def sel(s, live):
        keep = {a: v for a, v in s.r.items() if a in live}; n = len([a for a in keep if a != 'cnts']); end = 'trivial'
        if 'cnts' in keep: end = 'cnts_kept rfl rfl'
        elif 'cnts' in live: n += len(CNT); keep['cnts'] = None
        s.out.append(f"  refine Go.sel (b' := {s.regs(keep)}) {'⟨' + 'rfl, ' * n + end + '⟩' if n else end} ?_")
        s.r = keep; s.since = 0
    def run(s, stop, mx=5000):
        """Until line `stop` is next."""
        while mx:
            mx -= 1
            s.step()
            if s.pc == stop: s.sel(LIVE[s.pc] | s.o.get('keep', set())); return
            if s.since >= 24: s.sel(LIVE[s.pc] | s.o.get('keep', set()))
        raise Exception('too long')
    def alu(s, x):
        pc = s.pc; op = x.op; a = [s.opd(z) for z in x.args]
        ns = '[' + ', '.join('t.1 % 2 * 2 ^ 24 + 1024' if z == 'SHARED' else str(z) for z in a) + ']'
        o = op.split()[0]; dst = x.dst[0]
        def go(v, pf, un='rfl'): s.emit(f'Go.alu (pc := {pc}) (ns := {ns}) (w := {v}) (h.text t) rfl rfl rfl rfl {un} {pf}', [(dst, v)])
        if op == 'toBf':
            s.emit(f'Go.any (pc := {pc}) (ns := {ns}) (h.text t) rfl rfl rfl rfl (toBf_gives _) fun v{dst} _ =>', [(dst, A(f'v{dst}'))]); return
        if pc in s.over:
            z = s.over[pc]
            if isinstance(z, tuple): go(z[0], z[1], z[2] if len(z) > 2 else 'rfl'); return
            v = z
        else: v = None
        if v is None and all(z != 'SHARED' and z.lit() is not None for z in a): go(Lin(ev(op, [z.c for z in a])), 'rfl'); return
        if o == 'mov' and a[0] == 'SHARED': go(Adr(L(0)), 'sMov'); return
        if o == 'mov': go(v or a[0], 'rfl'); return
        big = lambda z: Lin(z.c - 2 ** 32, z.t) if isinstance(z, Lin) and z.c >= 2 ** 31 else z
        if o == 'add' and isinstance(a[0], Adr): go(v or Adr(a[0].o + a[1]), f'(sAdd (by omega) (by omega))'); return
        if o == 'add' and isinstance(a[1], Adr): raise Exception('adr right')
        if o == 'madLo' and isinstance(a[2], Adr): go(v or Adr(a[2].o + a[0].mul(a[1].c)), f'(sMad (by omega) (by omega))'); return
        if o == 'cvt' and isinstance(a[0], Adr): go(a[0], '(sCvt (by omega))'); return
        if o == 'shr' and isinstance(a[0], Adr): go(L((1024 + a[0].o.lit()) // 16), '(sShr hr (by omega) (by omega))'); return
        if o == 'xor' and isinstance(a[0], Par):
            if a[1].lit() == 1: go(Par(a[0].p, 1 - a[0].f), '((a_flip (by omega) (by decide)).trans (by omega))')
            elif a[1].lit() == 0: go(a[0], '(a_xor_zero (by omega))')
            else: raise Exception
            return
        if op == 'selp':
            c = a[2].lit(); assert c is not None, pc
            go(v or (a[1] if c == 0 else a[0]), 'rfl'); return
        if o == 'add':
            if v is None:
                v = big(a[0]) + big(a[1])
                assert v.c >= 0, (pc, str(v))
            go(v, '((a_add ..).trans (by omega))'); return
        if o == 'madLo': go(v or (a[0].mul(a[1].c) + a[2]), '((a_mad ..).trans (by omega))'); return
        if o == 'shl': go(v or a[0].mul(2 ** a[1].c), f'((a_shl (P := {2 ** a[1].c}) (by decide)).trans (by omega))'); return
        if o == 'shr': go(v, f'((a_shr_div (P := {2 ** a[1].c}) (by decide)).trans (by omega))'); return
        if o == 'mulWide': go(v or a[0].mul(a[1].c), '((a_wide (by omega) (by omega)).trans (by omega))'); return
        if o == 'sub': go(v, '((a_sub_nat (by omega) (by omega)).trans (by omega))'); return
        if o == 'mulLo': go(v or a[0].mul(a[1].c), '((a_mul ..).trans (by omega))'); return
        if o == 'cvt': go(a[0], '((a_cvt ..).trans (by omega))'); return
        if o == 'setp':
            c = re.match(r'setp \(Cmp\.(\w+)\)', op).group(1)
            go(L(v), f"((a_{c if c in ('eq', 'ne') else c + 'u'} ..).trans ({'ind_one' if v else 'ind_zero'} (by omega)))"); return
        raise Exception((pc, op, [str(z) for z in a]))
    def step(s):
        pc = s.pc; x = CODE[pc]; P = f'(pc := {pc})'; HM = '(by first | rfl | omega)'; DA = '(dA rfl (by omega) (by decide) (by omega))'; DR = '(dA rfl (by omega) (by decide) rfl)'
        reg = lambda pat: s.r[int(re.search(pat, x.s).group(1))]
        if x.k == 'alu' and x.g is None: s.alu(x); s.pc += 1; return
        if x.k == 'alu':
            c = s.r[x.g].lit(); assert c is not None
            if c:
                a = [s.opd(z) for z in x.args]; v = a[0]; assert x.op == 'mov'
                s.emit(f'Go.aluYes {P} (ns := [{v}]) (v := {v}) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide)', [(x.dst[0], v)])
            else: s.emit(f'Go.aluNo {P} (h.text t) rfl rfl rfl rfl')
            s.pc += 1; return
        if x.k == 'bra':
            if x.g is None: s.emit(f'Go.jump {P} (h.text t) rfl rfl'); s.pc = x.to; return
            c = s.r[x.g].lit(); assert c is not None, (pc, str(s.r[x.g]))
            if c: s.emit(f'Go.taken {P} (h.text t) rfl rfl rfl (by decide)'); s.pc = x.to
            else: s.emit(f'Go.past {P} (h.text t) rfl rfl rfl rfl'); s.pc += 1
            return
        s.pc += 1
        if x.k == 'ld' and 'param' in x.s:
            i, w = (0, 8) if pc == 0 else (1, 4)
            s.emit(f'Go.param {P} (i := {i}) (w := {w}) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl', [(x.dst[0], A(f'(k.arg {i})'))]); return
        if x.k == 'ld' and 'global' in x.s:
            G = x.dst[0] - CNT[0]; s.emit(f'Go.count {P} (g := {G}) h rfl rfl (dV {4 * G} rfl (by omega) rfl) (by omega) (by omega)', [(x.dst[0], A(f'(MoeGemmSecond.count k {G})'))]); return
        if x.k == 'ld':
            o = reg(r'disp (\d+)').o
            if pc == 1214: s.emit(f'Go.ptr {P} h rfl rfl {HM} {DR} (ptr_dead h) fun v1010 hv =>', [(1010, A('v1010'))]); return
            s.emit(f"Go.lds {P} (o := {o}) h rfl rfl {HM} {DR} (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega) fun v{x.dst[0]} =>", [(x.dst[0], A(f'v{x.dst[0]}'))]); return
        if x.k == 'st':
            o = reg(r'disp (\d+)').o
            s.emit(f"Go.stv {P} (o := {o}) h rfl rfl {HM} {DR} rfl rfl rfl rfl (by unfold smBytes; omega) (by simp only [sfaAt, sfbAt] <;> omega)"); return
        if x.k == 'waitLoop':
            o = reg(r'disp (\d+)').o
            s.emit(f"Go.wait {P} (o := {o}) h rfl rfl {HM} {DR} rfl rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) (odd_not (by omega))", [(x.dst[0], L(1))]); return
        if x.k == 'arrive':
            a = reg(r'disp (\d+)'); cl = 'Win.cluster' in x.s; tx = re.search(r'\(imm 1\) \((\w+) (\d+)\)', x.s); T = s.r[int(tx.group(2))].c if tx.group(1) == 'reg' else int(tx.group(2))
            hw = '(.inr ⟨rfl, ld_ld _⟩)' if cl else '(.inl ⟨rfl, rfl⟩)'
            c = '(ld t.1)' if a.lead else 't.1'
            s.emit(f"Go.arrive {P} (c := {c}) (o := {a.o}) (tx := {T}) h rfl rfl {HM} {hw} {DR} rfl (by unfold smBytes; omega) rfl (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega) rfl fun v{x.dst[0]} =>", [(x.dst[0], A(f'v{x.dst[0]}'))]); return
        if x.k == 'mapa':
            a = s.r[int(re.search(r'\(reg (\d+)\)', x.s).group(1))]
            s.emit(f"Go.mapa {P} (v := {a}) (v' := {Adr(a.o, True)}) h rfl rfl rfl rfl (mapaLead h (by omega))", [(x.dst[0], Adr(a.o, True))]); return
        if x.k == 'fence': s.emit(f'Go.fence {P} h rfl rfl {HM}'); return
        if x.k == 'policy': s.emit(f'Go.policy {P} h rfl rfl rfl (by decide)'); return
        if x.k == 'prefetchMap': s.emit(f'Go.prefetch {P} (mp := {s.o["mats"][pc]}) h rfl rfl rfl rfl'); return
        if x.k == 'mbInit':
            o = reg(r'disp (\d+)').o; c = s.r[int(re.search(r'\(reg (\d+)\)', x.s).group(1))]
            count = f'⟨⟨{c}, by decide⟩, rfl, rfl⟩' if c.lit() is not None else 'hfull'
            s.emit(f'Go.init {P} (o := {o}) (cnt := {c}) h rfl rfl {HM} {DR} rfl (by unfold smBytes; omega) {count} rfl rfl'); return
        if x.k in ('cluArrive', 'cluWait'):
            f = 'Go.clu' if x.k == 'cluArrive' else 'Go.cluW'; s.emit(f'{f} {P} (r := {s.cl0c() // 2}) h rfl rfl {HM} rfl rfl rfl'); s.dm += 1; s.dcl += 1; return
        if x.k == 'barWarp': s.emit(f'Go.wbar {P} h rfl rfl {HM} rfl rfl'); s.dm += 1; return
        if x.k == 'tcWait': s.emit(f'Go.tcwait {P} h rfl rfl {HM} rfl'); s.dm += 1; return
        if x.k == 'bar': s.emit(f'Go.bar {P} h rfl rfl {HM} rfl rfl rfl'); s.dm += 1; return
        if x.k == 'shfl':
            a, z = [s.r[int(q)] for q in re.findall(r'reg (\d+)', x.s)] if len(re.findall(r'reg (\d+)', x.s)) == 2 else (s.r[int(re.search(r'reg (\d+)', x.s).group(1))], L(0))
            if pc == 12: s.emit(f'Go.shfl {P} (v := {a}) (bv := 0) (arg := {a}) h rfl rfl {HM} rfl rfl rfl rfl rfl rfl rfl (by omega) rfl', [(x.dst[0], a), (x.dst[1], L(1))]); s.dm += 1; return
            arg = (576 + 512 * z.c) if x.srcs[0] == 416 else (4672 + 1024 * z.c)
            s.emit(f'Go.shfl {P} (bv := {z}) (arg := {arg}) h rfl rfl {HM} rfl rfl rfl rfl rfl rfl rfl (by split <;> omega) rfl', [(x.dst[0], L(arg)), (x.dst[1], L(1))]); s.dm += 1; return
        if x.k == 'elect':
            e = s.o['e']
            s.emit(f"Go.elect {P} (W := {s.W}) (v := {1 if e else 0}) h rfl he rfl {HM} rfl rfl hW", [(x.dst[0], A(s.W)), (x.dst[1], L(1 if e else 0))]); s.dm += 1; return
        if x.k == 'asyncWait': s.emit(f'Go.waitRead {P} h rfl rfl {HM}'); return
        if x.k == 'groupCommit': s.emit(f'Go.commitG {P} h rfl rfl {HM}'); return
        if x.k == 'commit':
            o = reg(r'disp (\d+)').o
            s.emit(f"Go.commit {P} (o := {o}) h rfl rfl {HM} {DR} rfl (by unfold smBytes; omega) (by simp only [fullAt, sfAt, emptyAt, tfullAt, temptyAt] <;> omega)"); return
        if x.k == 'tcCp':
            r = [s.r[int(q)] for q in re.findall(r'reg (\d+)', x.s)]; st = r[1].c - 70403103916032
            s.emit(f'Go.cp {P} (o := {16 * st - 1024}) (st := {16 * st}) h rfl rfl {HM} rfl rfl (by decide +kernel) rfl (by decide) (by decide) (by simp only [sfaAt, sfbAt]) rfl'); return
        if x.k == 'mma':
            r = [int(q) for q in re.findall(r'reg (\d+)', x.s)]
            aa, bb, ii = s.r[r[1]].c, s.r[r[2]].c, s.r[r[3]].c; u = [278921216, 815792144, 1352663072, 1889534000].index(ii); st = (bb % 2 ** 32 - 576) // 512; i = (bb % 2 ** 32 - 576) % 512 // 2
            s.emit(f"Go.mma {P} (i := {i}) (u := {u}) (a := it % 2) (st := {st}) (e := {s.r[r[6]]}) h rfl rfl {HM} (vEq rfl (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl (by omega) rfl rfl rfl {s.o.get('acc', {}).get(pc, 'rfl')} (by omega)"); return
        if x.k == 'tcLd':
            a = reg(r'\(reg (\d+)\)'); c = s.o['tc'](pc)
            s.emit(f"Go.tcld {P} (row := {c[0]}) (col := {c[1]}) h rfl rfl {HM} rfl rfl (by omega) (by omega) (by omega) (by omega) fun {' '.join('v%d' % z for z in x.dst)} =>", [(z, A(f'v{z}')) for z in x.dst]); s.dm += 1; return
        if x.k == 'stmatrix':
            o = reg(r'disp (\d+)').o; f = s.o['st'](o)
            s.emit(f"Go.stmat {P} (f := {f}) h rfl rfl {HM} rfl {DA} rfl rfl rfl rfl (stmat_ok (by omega) (by omega)) (funext fun q => by omega)"); s.dm += 1; return
        if x.k == 'cpBulk':
            if 'some (disp' in x.s or 'some ((' in x.s or '(some ' in x.s:
                D_, B = [s.r[int(q)] for q in re.findall(r'disp (\d+)', x.s)][:2]; cx, cy = [s.r[int(q)] for q in re.search(r'\[\[reg (\d+), reg (\d+)\]\]', x.s).groups()]
                a, w1, ex = s.o['load'](pc, x)
                s.emit(f"Go.load {P} (a := {a}) (o := {D_.o}) (o' := {B.o}) (c := t.1) h rfl rfl {HM} {DR} rfl {DR} rfl rfl (by decide) (Within.cast {w1} (by omega) (by omega)) rfl {ex} (by decide) rfl (fun _ => rfl) rfl (by constructor <;> (change _ ; first | decide | omega)) (by unfold smBytes; omega)"); return
            cx, cy = [s.r[int(q)] for q in re.search(r'\[\[reg (\d+), reg (\d+)\]\]', x.s).groups()]; o = reg(r'disp (\d+)').o
            s.emit(f"Go.store {P} (o := {o}) h rfl rfl {HM} rfl {DR} rfl rfl {s.o['store'](pc, cx, cy)} (by unfold smBytes; omega) (by decide)"); return
        if x.k == 'alloc': s.emit(f'Go.alloc {P} h rfl rfl {HM} rfl {DR} rfl'); s.dm += 1; return
        if x.k == 'dealloc': s.emit(f'Go.dealloc {P} h rfl rfl {HM} rfl rfl rfl'); s.dm += 1; return
        raise Exception((pc, x.s))
    def cl0c(s): return int(s.cl0) + s.dcl
    def state(s): return f"{s.pc} ({s.m0} + {s.dm}) ({s.cl0} + {s.dcl}) {s.regs(s.r)}"
    def theorem(s, name, binders, F, Fend='F', pre=(), N='n', hyps=''):
        a = lambda z: f'({z})' if ' ' in str(z) and not str(z).startswith('(') else str(z)
        st0 = f"{s.pc0} {a(s.m0)} {a(s.cl0)} {s.regs(s.r0)}"
        return (f"theorem {name} (h : Setup k d) {binders}\n    (cont : Go k d t {N} {s.pc} {a(s.m0) if not s.dm else '(' + str(s.m0) + ' + ' + str(s.dm) + ')'} {a(s.cl0) if not s.dcl else '(' + str(s.cl0) + ' + ' + str(s.dcl) + ')'} {s.regs(s.r)} {Fend}) :\n"
                f"    Go k d t ({N} + {s.n}) {st0} ({F}) := by\n" + ''.join(f'  {p}\n' for p in pre) + '\n'.join(s.out) + '\n  exact cont\n')

def tree(ld):
    """The 41 lines up to `ld` that choose expert G's count among the 32 registers, a bit of G at a time: what each gives."""
    o = {}; val = {}
    for pc in range(ld - 40, ld + 1):
        x = CODE[pc]; o_ = x.op.split()[0]
        if o_ == 'and':
            i = int(x.args[1].split()[1]).bit_length() - 1; val[x.dst[0]] = i
            o[pc] = (A(f'(G / 2 ^ {i} % 2 * 2 ^ {i})'), f'(a_bit (k := {i}) rfl (by decide))')
        elif o_ == 'setp':
            i = val[x.srcs[0]]; val[x.dst[0]] = i
            o[pc] = (A('(G % 2)'), 'bit_ne') if i == 0 else (A(f'(1 - G / 2 ^ {i} % 2)'), 'bit_eq'); assert ('ne' in x.op) == (i == 0)
        else:
            a, b, c = [int(z.split()[1]) for z in x.args]; i = val[c]
            if i == 0: g = b - CNT[0]; assert a == b + 1; pf = f'(pick_low (f := MoeGemmSecond.count k) (b := {g}))'
            else: g = val[a]; assert val[b] == g + 2 ** i; pf = f'(pick_bit (f := MoeGemmSecond.count k) (b := {g}) (i := {i}))'
            val[x.dst[0]] = g
            o[pc] = (A(f'(MoeGemmSecond.count k ({g} + G % {2 ** (i + 1)}))'), pf)
    o[ld] = (A('(MoeGemmSecond.count k G)'), f"({o[ld][1]}.trans (congrArg (MoeGemmSecond.count k) (by omega)))"); return o

def search(name, at, regs, binders, pre, r):
    """The search for tile i's expert: from line `at['head']` (the iteration's) or `at['loop']` (one expert's count)."""
    out = []
    reg = at['reg']
    I_, IT, i = A('I'), A('it'), A('i')
    B = "{i G it I : Nat} (hi : i = t.1.val + 148 * it) (hI : (I + 1) % 4294967296 = it) (hb : i < 2 ^ 30)" + binders
    pre0 = ['have hA := arg_lt h; have hc := t.1.isLt'] + pre
    g1 = lambda z: A(f'(pre k ({z}))')
    if 'mad' in at:
        R = {**regs, reg['it']: IT, reg['G']: A('G'), reg['pre']: A('(pre k G)')}
        R = {q: v for q, v in R.items() if q in LIVE[at['mad']]}
        assert set(R) == LIVE[at['mad']], (LIVE[at['mad']] ^ set(R))
        w = Walk(at['mad'], R, m='m', cl='4', over={at['mad']: (i, '((a_mad ..).trans (by omega))')}); w.run(at['loop'])
        out.append(w.theorem(f'{name}_head', '{m : Nat} {i G it : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30)' + binders, 'F', pre=pre0))
        B = "{i G it : Nat} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30)" + binders
    if 'head' in at:
        hd = at['head']
        for eq in ((0, 1) if 'eq' in at else (0,)):
            R = {**regs, reg['I']: I_, reg['G']: L(32) if eq else A('G'), reg['pre']: A('(pre k 32)' if eq else '(pre k G)')}
            R = {q: v for q, v in R.items() if q in LIVE[hd]}
            assert set(R) == LIVE[hd], (LIVE[hd] ^ set(R))
            o = {hd: IT, hd + 1: (A('((I * 148 + t.1) % 4294967296)'), '((a_mad ..).trans rfl)'), hd + 2: i}
            if 'eq' in at: o[at['eq']] = eq
            w = Walk(hd, R, m='m', cl='4', over=o)
            w.run(at['out'] if eq else at['loop'])
            out.append(w.theorem(f"{name}_{'out' if eq else 'head'}", '{m : Nat} ' + (B.replace('{i G it', '{i it') if eq else B) + ('' if eq else ' (hG : G < 32)'), 'F', pre=pre0))
    lp = at['loop']
    for case in ('found', 'next', 'end'):
        R = {**regs, reg['it']: IT, reg['i']: i, reg['G']: L(31) if case == 'end' else A('G'), reg['pre2']: A('(pre k 31)' if case == 'end' else '(pre k G)')}
        R = {q: v for q, v in R.items() if q in LIVE[lp]}
        assert set(R) == LIVE[lp], (LIVE[lp] ^ set(R))
        c, p = (A('(MoeGemmSecond.count k 31)'), A('(pre k 32)')) if case == 'end' else (A('(MoeGemmSecond.count k G)'), A('(pre k (G + 1))'))
        gs = '31' if case == 'end' else 'G'
        l = at['ld']
        o = {l + 1: c + L(127), l + 2: (A(f'(mbs k {gs})'), '((a_shr_div (P := 128) (by decide)).trans (by unfold mbs; omega))'), l + 3: (p, '((a_add ..).trans (by omega))'), at['cmp']: at['val'][case]}
        for q in at.get('eqs', []): o[q] = 1 if case == 'end' else 0
        if case != 'end': o.update(tree(l))
        w = Walk(lp, R, m='m', cl='4', over=o)
        w.run({'found': at['found'], 'next': lp, 'end': at['out']}[case])
        hyp = {'found': ' (hG : G < 32) (hh : i < 56 * pre k (G + 1))', 'next': ' (hG : G + 1 < 32) (hh : 56 * pre k (G + 1) ≤ i)', 'end': ' (hh : 56 * pre k 32 ≤ i)'}[case]
        ps = pre0 + [f'have hp : pre k ({gs} + 1) = pre k {gs} + mbs k {gs} := rfl; have hs := pre_small h (g := {gs} + 1) (by omega); have hn := count_lt h (g := {gs}) (by omega); have hm := roomM h']
        if case == 'end': ps.append('have h32 : pre k (31 + 1) = pre k 32 := rfl')
        out.append(w.theorem(f'{name}_{case}', '{m : Nat} ' + (B.replace('{i G it', '{i it') if case == 'end' else B) + hyp, 'F', pre=ps))
    return out

def place(at, reg, regs, name, stop, extra, binders, pre):
    """Where tile i lies, for the expert found."""
    pc = at; R = {**regs, reg['it']: A('it'), reg['i']: A('i'), reg['G']: A('G'), reg['pre2']: A('(pre k G)'), reg['m']: A('(mbs k G)')}
    R = {q: v for q, v in R.items() if q in LIVE[pc]}
    assert set(R) == LIVE[pc], (LIVE[pc] ^ set(R))
    q, md, C = '(ρ / (16 * μ))', '(ρ % (16 * μ))', A('(ρ / (16 * μ) * 16 + ρ % (16 * μ) % ω)')
    o = {pc: (A('ρ'), '((a_mad ..).trans (by omega))'), pc + 1: (A('(16 * μ)'), '((a_shl (P := 16) (by decide)).trans (by omega))'), pc + 2: (A(q), '((a_div_nat (by omega) (by omega)).trans rfl)', '(div_ok (by omega))'),
         pc + 4: (A(f'({q} * (16 * μ))'), '((a_mul ..).trans (Nat.mod_eq_of_lt (by omega)))'), pc + 5: (A(md), '((a_sub_nat (by omega) (by omega)).trans (by omega))'), pc + 6: (A(f'(56 - 16 * {q})'), '((a_sub_nat (by omega) (by omega)).trans (by omega))'),
         pc + 7: (A('ω'), '((a_min (by omega) (by omega)).trans hC1.symm)'), pc + 8: (A('(ρ % (16 * μ) / ω)'), '((a_div_nat (by omega) (by omega)).trans rfl)', '(div_ok (by omega))'), pc + 9: (A('(ρ % (16 * μ) / ω * ω)'), '((a_mul ..).trans (Nat.mod_eq_of_lt (by omega)))'),
         pc + 10: (A('(ρ % (16 * μ) % ω)'), '((a_sub_nat (by omega) (by omega)).trans (by omega))'), pc + 11: (C, '((a_add ..).trans (by omega))'), **extra}
    w = Walk(pc, R, m='m', cl='4', over=o)
    w.run(stop)
    B = '{m : Nat} {i G it μ ρ ω X Y : Nat} (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y)' + binders
    ps = ['have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room; have hG7 := hT.em; have hG8 := hT.er; have hG9 := hT.eX',
          'have hB1 := hT.pos; have hB2 := hT.rlt; have hB3 := hT.mle; have hB4 := hT.q; have hB5 := hT.row; have hB6 := hG.lo; have hB7 : k.arg 1 = M k := rfl; have hB9 : G * k.arg 1 = G * M k := rfl; have hB8 : 0 < 16 * μ := by omega',
          'have hC1 := hT.width; have hC2 := hT.wide; have hC3 : ρ % (16 * μ) / ω * ω + ρ % (16 * μ) % ω = ρ % (16 * μ) := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _', 'have hC4 := Nat.mod_lt (ρ % (16 * μ)) (show 0 < ω by omega)',
          'have hD : ρ / (16 * μ) * (16 * μ) + ρ % (16 * μ) = ρ := by rw [Nat.mul_comm]; exact Nat.div_add_mod ρ (16 * μ)', 'have hE := Nat.mod_lt ρ hB8'] + pre
    return w.theorem(name, B, 'F', pre=ps)

HEAD = '''import Kernels.MoeGemmSecond.%s

/-! # %s

Written by `scripts/%s`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n : Nat} {F : List Entry}

'''
TAIL = '''
end
end Lachesis.MoeGemmSecond
'''
