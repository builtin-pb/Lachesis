"""Writes the walks through the text: for each stretch of lines, the rules in order, with every register's number. In the manner of Kernels/MoeGemm/scripts/walk.py."""
import re, os
D = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.dirname(D)
LINES = [l.rstrip('\n').split(': ', 1)[1] for l in open(D + '/lines.txt')]

def split_top(s):
    out, d, cur = [], 0, ''
    for ch in s:
        if ch in '([{': d += 1
        if ch in ')]}': d -= 1
        if ch == ',' and d == 0: out.append(cur.strip()); cur = ''
        else: cur += ch
    if cur.strip(): out.append(cur.strip())
    return out

class I: pass
def parse(l):
    g = split_top(l[1:-1])[0]
    ins = l[1:-1][len(g) + 1:].strip()
    x = I(); x.g = None
    m = re.match(r'some \((\d+), true\)', g)
    if m: x.g = int(m.group(1))
    x.s = ins
    x.srcs = [int(r) for r in re.findall(r'\breg (\d+)', ins)] + [int(r) for r in re.findall(r'disp (\d+)', ins)]
    x.dst = []
    m = re.match(r'alu \((.*)\) (\d+) \[(.*)\]$', ins)
    if m:
        x.k = 'alu'; x.op = m.group(1); x.dst = [int(m.group(2))]; x.args = split_top(m.group(3))
        x.f = x.op.startswith(('fcvt', 'flt')) or x.op == 'pack 16'
    else:
        x.k = ins.split()[0]; x.f = x.k == 'unpack'
        if x.k == 'ld': x.dst = [int(re.search(r'\[(\d+)\]', ins).group(1))]
        if x.k in ('shfl', 'elect'):
            r = re.findall(r'(?<![\w.])(\d+)', ins); x.dst = [int(r[0]), int(r[1])]
        if x.k == 'waitLoop': x.dst = [int(re.search(r'\) (\d+) \(disp', ins).group(1))]; x.srcs = [r for r in x.srcs if r != x.dst[0]]
        if x.k == 'arrive': x.dst = [int(re.search(r'\) (\d+) \(disp', ins).group(1))]
        if x.k in ('tcLd', 'unpack'): x.dst = [int(r) for r in re.search(r'\[([\d, ]+)\]', ins).group(1).split(',')]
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
    def div(s, n):
        assert s.c % n == 0 and all(q % n == 0 for q in s.t.values()), str(s); return Lin(s.c // n, {a: q // n for a, q in s.t.items()})
class Adr:
    def __init__(s, o): s.o = o
    def __str__(s): return f"(adr {s.o})"
    def lit(s): return None
def A(name): return Lin(0, {name: 1})
def L(n): return Lin(n)

def ev(op, a):
    w = 2 ** (int(op.split()[1]) if len(op.split()) > 1 and op.split()[1].isdigit() else 32)
    o = op.split()[0]
    if o == 'mov': return a[0]
    if o == 'add': return (a[0] + a[1]) % w
    if o == 'sub': return (a[0] - a[1]) % w
    if o == 'madLo': return (a[0] * a[1] + a[2]) % w
    if o == 'mulWide': return a[0] * a[1]
    if o == 'and': return (a[0] & a[1]) % w
    if o == 'or': return (a[0] | a[1]) % w
    if o == 'xor': return (a[0] ^ a[1]) % w
    if o == 'shl': return (a[0] << min(a[1], 32)) % w
    if o == 'shr' and 'false' in op: return (a[0] % w) >> min(a[1], 32)
    if o == 'selp': return a[1] if a[2] == 0 else a[0]
    if o == 'cvt': return a[0] % 2 ** 32
    if o == 'not': return w - 1 - a[0] % w
    if o == 'setp':
        m = re.match(r'setp \(Cmp\.(\w+)\) (\d+) (\w+)', op); c = m.group(1); w = 2 ** int(m.group(2)); x, y = a[0] % w, a[1] % w
        if m.group(3) == 'true': x, y = [z - w if z >= w // 2 else z for z in (x, y)]
        return int({'eq': x == y, 'ne': x != y, 'lt': x < y, 'ge': x >= y, 'gt': x > y}[c])
    raise Exception(op)
BARS = '(by simp only [qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] <;> omega)'
STG = '(by simp only [qAt, kvAt, sfqAt, sfkAt, wtAt] <;> omega)'

class Walk:
    """One stretch, from line `pc` with the registers `regs`, and the goal that is left at its end as `cont`."""
    def __init__(s, pc, regs, over=None, e=None, opts=None):
        s.pc = s.pc0 = pc; s.r = {q: v for q, v in regs.items() if q in LIVE[pc]}; s.r0 = dict(s.r); s.dm = 0; s.out = []; s.n = 0; s.over = over or {}; s.e = e; s.o = opts or {}; s.since = 0
        miss = LIVE[pc] - set(s.r) - s.o.get('dead', set())
        assert not miss, (pc, miss)
    def regs(s, r): return '[' + ', '.join(f'({a}, {v})' for a, v in r.items()) + ']'
    def emit(s, rule, dst=(), intro='', n=1):
        s.out.append(f'  refine {rule} {intro}?_'); s.n += n
        for a, v in dst: s.r = {**{a: v}, **{b: c for b, c in s.r.items() if b != a}}
        s.since += 1
    def opd(s, a):
        k = a.split()
        if k[0] == 'reg': return s.r[int(k[1])]
        if k[0] == 'imm': return Lin(int(k[1]))
        if k[0] == 'shared': return 'SHARED'
        raise Exception(a)
    def sel(s, live):
        s.r = {a: v for a, v in s.r.items() if a in live}
        s.out.append(f"  refine Go.sel (b' := {s.regs(s.r)}) {'⟨' + 'rfl, ' * len(s.r) + 'trivial⟩' if s.r else 'trivial'} ?_"); s.since = 0
    def run(s, stop, mx=5000):
        while mx:
            mx -= 1
            s.step()
            if s.pc == stop: s.sel(LIVE[s.pc]); return s
            if s.since >= 16: s.sel(LIVE[s.pc])
        raise Exception('too long')
    def seg(s):
        """A run of float lines at once."""
        pc = s.pc; end = pc
        while CODE[end].k in ('alu', 'unpack') and CODE[end].f: end += 1
        s.sel(LIVE[pc])
        ks = list(s.r); wr = [d for i in range(pc, end) for d in CODE[i].dst]; want = [d for d in wr if d in LIVE[end]]
        assert len(set(wr)) == len(wr) and not set(wr) & set(ks)
        s.out.append(f"  refine Go.seg (pc := {pc}) h {end - pc} {ks} [] {want} rfl (by decide +kernel) fun f{pc} _ => ?_"); s.n += end - pc
        s.r = {**{d: A(f'(f{pc} {d})') for d in want}, **s.r}; s.pc = end; s.sel(LIVE[end])
    def alu(s, x):
        pc = s.pc; op = x.op; a = [s.opd(z) for z in x.args]
        ns = '[' + ', '.join('0 + 1024' if z == 'SHARED' else str(z) for z in a) + ']'
        o = op.split()[0]; dst = x.dst[0]
        def go(v, pf, un='rfl'): s.emit(f'Go.alu (pc := {pc}) (ns := {ns}) (w := {v}) (h.text t) rfl rfl rfl rfl {un} {pf}', [(dst, v)])
        v = None
        if pc in s.over:
            z = s.over[pc]
            if isinstance(z, tuple): go(z[0], z[1]); return
            v = z
        if v is None and all(z != 'SHARED' and z.lit() is not None for z in a): go(Lin(ev(op, [z.c for z in a])), 'rfl'); return
        if o == 'mov' and a[0] == 'SHARED': go(Adr(L(0)), 'sMov'); return
        if o == 'mov': go(a[0], 'rfl'); return
        big = lambda z: Lin(z.c - 2 ** 32, z.t) if isinstance(z, Lin) and z.c >= 2 ** 31 else z
        if o == 'add' and isinstance(a[0], Adr): go(Adr(a[0].o + a[1]), '(sAdd (by omega) (by omega))'); return
        if o == 'madLo' and isinstance(a[2], Adr): go(Adr(a[2].o + a[0].mul(a[1].c)), '(sMad (by omega) (by omega))'); return
        if o == 'cvt' and isinstance(a[0], Adr): go(a[0], '(sCvt (by omega))'); return
        if o == 'shr' and isinstance(a[0], Adr): go((a[0].o + L(1024)).div(16), '(sShr (by omega) (by omega))'); return
        if o == 'and' and a[1].lit() == 16352: go(a[0], f'(aLow5 (z := {a[0].div(32)}) (by omega) (by omega))'); return
        if o == 'and' and a[1].lit() == 16383: go(a[0], '(aLow14 (by omega))'); return
        if o == 'or' and op == 'or 64' and a[1].lit() == 70403103916032: go(A(f'({a[0]} + cpHi)'), '(orHi (by omega))'); return
        if o == 'pack': go(A(f'({a[0]} + 2 ^ 32 * hiDesc)'), '(packHi (by omega))'); return
        if o == 'selp' and a[2].lit() is not None: go(a[1] if a[2].lit() == 0 else a[0], 'rfl'); return
        if o == 'add':
            if v is None:
                v = big(a[0]) + big(a[1]); assert v.c >= 0, (pc, str(v))
            go(v, '((a_add ..).trans (by omega))'); return
        if o == 'madLo': go(v or (a[0].mul(a[1].c) + a[2]), '((a_mad ..).trans (by omega))'); return
        if o == 'shl': go(v or a[0].mul(2 ** a[1].c), f'((a_shl (P := {2 ** a[1].c}) (by decide)).trans (by omega))'); return
        if o == 'shr': go(v, f'((a_shr_div (P := {2 ** a[1].c}) (by decide)).trans (by omega))'); return
        if o == 'mulWide': go(v or a[0].mul(a[1].c), '((a_wide (by omega) (by omega)).trans (by omega))'); return
        if o == 'sub': go(v, '((a_sub_nat (by omega) (by omega)).trans (by omega))'); return
        if o == 'cvt': go(a[0], '(cvt_small (by omega))'); return
        if o == 'setp':
            assert v is not None, (pc, op, [str(z) for z in a])
            c = re.match(r'setp \(Cmp\.(\w+)\)', op).group(1)
            go(L(v), f"((a_{c if c in ('eq', 'ne') else c + 'u'} ..).trans ({'ind_one' if v else 'ind_zero'} (by omega)))"); return
        raise Exception((pc, op, [str(z) for z in a]))
    def step(s):
        pc = s.pc; x = CODE[pc]; P = f'(pc := {pc})'; HM = '(by first | rfl | omega)'; DA = '(dA rfl (by omega) (by decide) (by omega))'; B8 = '(by unfold smBytes; omega)'
        reg = lambda pat: s.r[int(re.search(pat, x.s).group(1))]
        if x.f: s.seg(); return
        if x.k == 'alu' and x.g is None: s.alu(x); s.pc += 1; return
        if x.k == 'alu':
            c = s.r[x.g].lit(); assert c is not None
            if c:
                v = s.opd(x.args[0]); assert x.op == 'mov'
                s.emit(f'Go.aluYes {P} (ns := [{v}]) (v := {v}) (h.text t) rfl rfl rfl rfl rfl rfl rfl (by decide)', [(x.dst[0], v)])
            else: s.emit(f'Go.aluNo {P} (h.text t) rfl rfl rfl rfl')
            s.pc += 1; return
        if x.k == 'bra':
            if x.g is None: s.emit(f'Go.jump {P} (h.text t) rfl rfl'); s.pc = x.to; return
            if pc in s.over:
                yes, pf = s.over[pc]
                if yes: s.emit(f'Go.taken {P} (h.text t) rfl rfl rfl {pf}'); s.pc = x.to
                else: s.emit(f'Go.past {P} (h.text t) rfl rfl rfl {pf}'); s.pc += 1
                return
            c = s.r[x.g].lit(); assert c is not None, (pc, str(s.r[x.g]))
            if c: s.emit(f'Go.taken {P} (h.text t) rfl rfl rfl (by decide)'); s.pc = x.to
            else: s.emit(f'Go.past {P} (h.text t) rfl rfl rfl rfl'); s.pc += 1
            return
        s.pc += 1
        if x.k == 'ld' and 'param' in x.s:
            w, i = int(re.search(r'\)\) (\d+) \[', x.s).group(1)), int(re.search(r'imm (\d+)', x.s).group(1)) // 2 ** 18 - 1
            nm = {0: '(rows k)', 1: '(keys k)', 2: '(SparseScores.line k)', 6: '(Arr.out.addr k)'}.get(i, f'(k.arg {i})')
            s.emit(f'Go.param {P} (i := {i}) (w := {w}) h _ rfl rfl rfl rfl rfl rfl (by decide) rfl (by decide)', [(x.dst[0], A(nm))]); return
        if x.k == 'ld' and 'global' in x.s:
            f, B, z = s.o['gl'][pc]; nm = {'first': 'first k', 'last': 'last k'}[f]
            s.emit(f'Go.{f}_ {P} (B := {B}) (z := {z}) h rfl rfl (dV rfl (by omega) rfl) (by omega)', [(x.dst[0], A(f'({nm} (rowOf k {B} {z}))'))]); return
        if x.k == 'ld':
            o = reg(r'disp (\d+)').o; r = x.dst[0]
            if pc in (148, 617):
                s.emit(f"Go.ptr {P} h rfl rfl {HM} {DA} (fun v hv => ptr_dead h v hv rfl rfl rfl rfl) fun v{r} hv{r} =>", [(r, A(f'v{r}'))]); return
            s.emit(f"Go.ld {P} (o := {o}) h rfl rfl {HM} {DA} {B8} {STG} fun v{r} =>", [(r, A(f'v{r}'))]); return
        if x.k == 'st' and 'global' in x.s:
            v = reg(r'disp (\d+)')
            s.emit(f"Go.put {P} (v := {v}) h rfl rfl {HM} (dV rfl (by omega) rfl) rfl rfl hc"); return
        if x.k == 'st':
            o = reg(r'disp (\d+)').o
            s.emit(f"Go.stv {P} (o := {o}) h rfl rfl {HM} rfl {DA} rfl {B8} {STG}"); return
        if x.k == 'waitLoop':
            o = reg(r'disp (\d+)').o
            s.emit(f"Go.wait {P} (o := {o}) h rfl rfl {HM} {DA} rfl rfl {B8} {BARS} (odd_not (by omega))", [(x.dst[0], L(1))]); return
        if x.k == 'arrive':
            o = reg(r'disp (\d+)').o; m = re.search(r'\((imm|reg) (\d+)\) \((imm|reg) (\d+)\)$', x.s).groups()
            c, T = [s.r[int(b)].c if a == 'reg' else int(b) for a, b in (m[:2], m[2:])]
            s.emit(f"Go.arrive {P} (o := {o}) (c0 := {c}) (tx := {T}) h rfl rfl {HM} (.inl rfl) {DA} rfl rfl {B8} (by decide) {BARS} rfl rfl (by decide) fun v{x.dst[0]} =>", [(x.dst[0], A(f'v{x.dst[0]}'))]); return
        if x.k == 'fence': s.emit(f'Go.fence {P} h rfl rfl {HM}'); return
        if x.k == 'policy': s.emit(f'Go.policy {P} h rfl rfl rfl (by decide)'); return
        if x.k == 'prefetchMap': s.emit(f'Go.prefetch {P} (v := {reg(chr(92) + "bdisp (" + chr(92) + "d+)")}) h rfl rfl (dV rfl (by decide) rfl) rfl'); return
        if x.k == 'mbInit':
            o = reg(r'disp (\d+)').o; c = s.r[int(re.search(r'\(reg (\d+)\)', x.s).group(1))].c
            s.emit(f'Go.init {P} (o := {o}) (cnt := {c}) h rfl rfl {HM} {DA} rfl {B8} (by decide) rfl rfl'); return
        if x.k == 'barWarp': s.emit(f'Go.wbar {P} h rfl rfl {HM}'); s.dm += 1; return
        if x.k == 'tcWait': s.emit(f'Go.tcwait {P} h rfl rfl {HM} rfl'); s.dm += 1; return
        if x.k == 'setmaxnreg': s.emit(f'Go.regs {P} h rfl rfl {HM}'); s.dm += 1; return
        if x.k == 'bar':
            i, c = (0, 0) if pc == 115 else (8, 384)
            s.emit(f'Go.bar {P} (i := {i}) (cnt := {c}) h rfl rfl {HM} rfl rfl (by decide)'); s.dm += 1; return
        if x.k == 'shfl':
            v = s.r[int(re.search(r'reg (\d+)', x.s).group(1))]
            s.emit(f'Go.shfl {P} (v := {v}) (f := fun _ => {v}) h rfl rfl {HM} (by decide) rfl (by omega)', [(x.dst[0], v), (x.dst[1], L(1))]); s.dm += 1; return
        if x.k == 'elect':
            s.emit(f"Go.elect {P} (r := {x.dst[0]}) (p := {x.dst[1]}) (x := W) (v := {1 if s.e else 0}) h rfl rfl {HM} rfl hW he", [(x.dst[0], A('W')), (x.dst[1], L(1 if s.e else 0))]); s.dm += 1; return
        if x.k == 'commit':
            o = reg(r'disp (\d+)').o
            s.emit(f"Go.commit {P} (o := {o}) h rfl rfl {HM} {DA} {B8} {BARS}"); return
        if x.k == 'tcCp':
            pf, V, o, col = s.o['cp'][pc]
            s.emit(f'Go.cp {P} (o := {o}) (st := 16 * ({V})) (V := {V} + cpHi) (col := {col}) h rfl rfl {HM} (vEq rfl (by omega)) (vEq rfl (by omega)) {pf} (by omega) (by omega) (by omega) {STG} (by omega)'); return
        if x.k == 'mma':
            r = [int(q) for q in re.findall(r'reg (\d+)', x.s)]
            g, i = s.o['mma'][pc]; S1, S2 = s.o['sq'], s.o['sk']
            s.emit(f"Go.mma {P} (sq := {S1}) (sk := {S2}) (g := {g}) (i := {i}) (e := {s.r[r[6]]}) h rfl rfl {HM} rfl (by omega) rfl rfl rfl rfl (vEq rfl (by omega)) (vEq rfl (by omega)) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl"); return
        if x.k == 'tcLd':
            a = s.o['tc'](pc)
            s.emit(f"Go.tcld {P} (a := {a}) h rfl rfl {HM} rfl (by decide) rfl (by simp only [Act.tcAdr] <;> omega) (by omega) rfl rfl fun f{pc} =>", [(z, A(f'(f{pc} {z})')) for z in reversed(x.dst)])
            s.dm += 1; s.sel(LIVE[s.pc]); return
        if x.k == 'cpBulk':
            T = {461: 'QS', 468: 'Q', 472: 'W', 513: 'KS', 517: 'KS', 521: 'KS', 596: 'K', 600: 'K', 604: 'K'}[pc]
            D_, Bb = [s.r[int(q)] for q in re.findall(r'disp (\d+)', x.s)][:2]
            s.emit(f"Go.load{T} {P} (o := {D_.o}) (o' := {Bb.o}) h rfl rfl {HM} {DA} rfl rfl {DA} rfl rfl (by omega) (by omega) (by omega) {STG} {BARS}"); return
        if x.k == 'alloc': s.emit(f'Go.alloc {P} h rfl rfl {HM} {DA} rfl'); s.dm += 1; return
        if x.k == 'dealloc': s.emit(f'Go.dealloc {P} h rfl rfl {HM} rfl rfl'); s.dm += 1; return
        raise Exception((pc, x.s))
    def goal(s): return f"{s.pc} (m + {s.dm}) {s.regs(s.r)}" if s.dm else f"{s.pc} m {s.regs(s.r)}"
    def theorem(s, name, binders, F, Fend='F', pre=(), heart=1000000):
        el = '' if s.e is None else ('{e : Prop} [Decidable e] (hE : e) ' if s.e else '{e : Prop} [Decidable e] (hE : ¬e) ') + f'{{W : Nat}} (hW : W = Elected k t.1 (wp t)) (he : (if W = ln t then 1 else 0) = {1 if s.e else 0}) '
        return (f"set_option maxHeartbeats {heart} in\ntheorem {name} (h : Setup k d) {el}{binders}\n    (cont : Gone k d t {s.goal()} {Fend}) :\n"
                f"    Gone k d t {s.pc0} m {s.regs(s.r0)} ({F}) := by\n  obtain ⟨n, cont⟩ := cont\n" + ''.join(f'  {p}\n' for p in pre) + f'  refine ⟨n + {s.n}, ?_⟩\n' + '\n'.join(s.out) + '\n  exact cont\n')

    def theoremV(s, name, binders, F, Fend='F', pre=(), heart=1000000, start=False):
        el = f'{{W : Nat}} (hW : W = Elected k t.1 (wp t)) (he : (if W = ln t then 1 else 0) = 1) ' if start else ''
        end = f"{s.pc} {f'(m + {s.dm})' if s.dm else 'm'}"
        rg = lambda r: '(fun v102 => ' + s.regs(r) + ')'
        return (f"set_option maxHeartbeats {heart} in\ntheorem {name} (h : Setup k d) {el}{binders}\n    (cont : Gonv k d t {end} {rg(s.r)} {Fend}) :\n"
                f"    {'Gone' if start else 'Gonv'} k d t {s.pc0} m {s.regs(s.r0) if start else rg(s.r0)} ({F}) := by\n  obtain ⟨n, cont⟩ := cont\n" + ''.join(f'  {p}\n' for p in pre) + f'  refine ⟨n + {s.n}, ' + ('?_⟩' if start else 'fun v102 hv => ?_⟩') + '\n' + '\n'.join(s.out) + f"\n  exact cont v102 {'hv102' if start else 'hv'}\n")
    def theoremF(s, name, binders, F, Fend='F', pre=(), heart=1000000, g='g', x='x'):
        end = f"{s.pc} {f'(m + {s.dm})' if s.dm else 'm'}"
        rg = lambda r: '(fun g x => ' + s.regs(r) + ')'
        fin = {a: (A(f'(g {a})') if a in WTS else A(f'(x {a})') if a in SC else v) for a, v in s.r.items()}
        xv = [f'({a}, {v})' for a, v in s.r.items() if a in SC]; xa = '(fun r => (([' + ', '.join(xv) + '] : Regs).lookup r).getD 0)' if xv and any(str(v) != f'(x {a})' for a, v in s.r.items() if a in SC) else x
        return (f"set_option maxHeartbeats {heart} in\ntheorem {name} (h : Setup k d) {binders}\n    (cont : Gonf k d t {end} {rg(fin)} {Fend}) :\n"
                f"    Gonf k d t {s.pc0} m {rg(s.r0)} ({F}) := by\n  obtain ⟨n, cont⟩ := cont\n" + ''.join(f'  {p}\n' for p in pre) + f'  refine ⟨n + {s.n}, fun g x => ?_⟩\n' + '\n'.join(s.out) + f"\n  exact cont {g} {xa}\n")
WTS = [CODE[p].dst[0] for p in range(861, 1051, 3)]
assert len(WTS) == 64 and all(CODE[p].k == 'ld' for p in range(861, 1051, 3))
SC = {d for x in CODE if x.f for d in x.dst}

def spans(p, r_, B, dst=None):
    """The reckoning of a pair's keys from line `p` (the first `min`) on: the numbers that are not read off the lines, and which row each load is of."""
    f0, f1, l0, l1 = f'(first k (rowOf k {B} 0))', f'(first k (rowOf k {B} 1))', f'(last k (rowOf k {B} 0))', f'(last k (rowOf k {B} 1))'
    mn = lambda v: (v, '((a_min (by omega) (by omega)).trans (by omega))')
    row = lambda z: (A(f'(rowOf k {B} {z})'), '((a_min (by omega) (by omega)).trans (by unfold rowOf; omega))')
    ov = {p: row(0), p + 4: mn(A(f0)), p + 7: mn(A(l0)), p + 8: (A('B').mul(2) + L(1), '(a_or1 (by omega))'), p + 9: row(1)}
    gl = {p + 3: ('first', B, 0), p + 6: ('last', B, 0), p + 12: ('first', B, 1), p + (17 if not r_ else 15): ('last', B, 1)}
    LO, HI = A(f'(lo k {B})'), A(f'(hi k {B})')
    if not r_:
        ov.update({p + 13: (A(f'(ind ({f1} % 2 ^ 32 < keys k % 2 ^ 32))'), '(a_ltu ..)'), p + 14: mn(A(f'(min {f0} {f1})')), p + 15: (A(f'(min {f0} {f1})'), '((a_sel_ind ..).trans (by split <;> omega))'),
            p + 18: (A(f'(ind ({l1} % 2 ^ 32 < keys k % 2 ^ 32))'), '(a_ltu ..)'), p + 19: (A(f'(max {l0} {l1})'), '(a_max (by omega) (by omega))'), p + 20: (HI, '((a_sel_ind ..).trans (by split <;> omega))'),
            p + 21: (LO, '((a_four (by omega)).trans (by omega))'), p + 22: (A(f'(hi k {B} - lo k {B})'), '(a_sub_nat (by omega) (by omega))')})
    else:
        ov.update({p + 13: mn(A(f1)), p + 16: mn(A(l1)), p + 17: mn(A(f'(min {f0} {f1})')), p + 18: (HI, '((a_max (by omega) (by omega)).trans (by omega))'), p + 19: (LO, '((a_four (by omega)).trans (by omega))'), p + 20: (A(f'(hi k {B} - lo k {B})'), '(a_sub_nat (by omega) (by omega))')})
    return ov, gl
SPANS = ['have hsm := small h; have hr0 := rowOf_lt h B 0; have hr1 := rowOf_lt h B 1; have hs0 := span_ok h B 0; have hs1 := span_ok h B 1; have hlo := lo_eq (k := k) B; have hhi := hi_eq (k := k) B; have hpp := pairs_eq (k := k); have hS := sp_small h t.1 i',
         'have hf : k.arg 3 + 4 * rows k ≤ 2 ^ 64 := addr_lt h .first; have hl : k.arg 4 + 4 * rows k ≤ 2 ^ 64 := addr_lt h .last']
HSP = ['have hsp := sp_eq (k := k) t.1 i; rw [← hB] at hsp']
def ring(p, x, one, sel, xor, sub, new, i):
    """A ring's step: the lines that add 1, compare, select the parity's change, change it, subtract 2, select the stage."""
    return {one: A(f'({x} % 3)') + L(1), p: (A(f'(ind ({x} % 3 = 2))'), 'st_gt'), sel: (A(f'(ind ({x} % 3 = 2))'), 'pa_sel'), xor: (A(f'({new} / 3 % 2)'), 'pa_xor'), sub: (A(f'(({x} % 3 + 4294967294) % 4294967296)'), '(a_add ..)'), i: (A(f'({new} % 3)'), 'st_sel')}

HEAD = '''import Kernels.SparseScores.%s

/-! # %s

Written by `scripts/%s`. -/

namespace Lachesis.SparseScores.Pf.Trip
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m : Nat} {F : List Entry}

'''
TAIL = '''
end
end Lachesis.SparseScores.Pf.Trip
'''
def write(name, imp, title, script, thms):
    open(f'{OUT}/{name}.lean', 'w').write(HEAD % (imp, title, script) + '\n'.join(thms) + TAIL)

def splits(p):
    """The number of splits, reckoned at lines `p` and `p + 1`."""
    return {p: (A('((hi k B - lo k B + 383) * 2863311531 / 4294967296)'), '(a_hi (by omega))'), p + 1: (A('(sp k t.1 i)'), '((a_384s (by omega)).trans hsp.symm)')}
