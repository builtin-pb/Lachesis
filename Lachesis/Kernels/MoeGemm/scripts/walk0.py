"""The warp that has the copies made."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
OUT = os.path.dirname(D)
PL = {131: 'tokenScales', 135: 'weightScales', 139: 'tokens', 143: 'weights'}
G, P, X, Y, a, it = A('G'), Par('P'), A('X'), A('Y'), A('a'), A('it')
R = A('(ρ % (16 * μ) / 16)')
PLACE = {131: 2097152 + 4398046511104, 135: 2359296 + 4398046511104, 139: 1572864 + 4398046511104, 143: 1835008 + 4398046511104}
ARITH = ['have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room']

def base(r):
    return {0: L(r), 5: A('(k.arg 1)'), 'cnts': None, 14: L(0), 127: A('t.1'), **{q: L(v) for q, v in PLACE.items()}}

def loop(s0, r):
    j = Lin(s0, {'a': 8})
    g = lambda s: f'56 * it + 8 * a + {s}'
    regs = {**base(r), 147: L(s0), 148: P, 145: A('(pre k G)'), 149: it, 154: G, 293: R.mul(128), 294: Y, 296: X, 297: G.mul(4096) + X, 298: G.mul(14) + A('a').mul(2) + L(s0 // 4), 299: j.mul(128) + L(384)}
    regs = {q: v for q, v in regs.items() if q in LIVE[360]}
    assert set(regs) == LIVE[360], (LIVE[360] ^ set(regs))
    over = {370: j.mul(128), 411: (j + L(1)).mul(128), 442: (j + L(2)).mul(128), 494: j.mul(128) + L(896)}
    def load(pc, x):
        q = int(re.search(r'\(reg (\d+)\) \(Span', x.s).group(1)); m = PL[q]
        i = {380: 0, 383: 0, 389: 0, 394: 0, 421: 1, 426: 1, 451: 2, 456: 2, 480: 3, 485: 3}[pc]
        js = f'(j := {j + L(i)})'; jj = f"(j := {A('a').mul(2) + L(s0 // 4)})"
        if m == 'tokens': return '.tokens', f'(within_tokens h hG hT {js} (c := {r}) (by omega) (by decide))', '(src_tokens hG hT hi (by omega) (by omega) (by omega))'
        if m == 'weights': return '.weights', f'(within_weights hG hT {js} (by omega))', '(src_weights hG hT hi (by omega) (by omega) (by omega))'
        if m == 'tokenScales': return '.tokenScales', f'(within_sfa h hG hT {jj} (by omega))', '(src_sfa hG hT hi (by omega) (by omega) (by omega))'
        return '.weightScales', f'(within_sfb hG hT {jj} (by omega))', '(src_sfb hG hT hi (by omega) (by omega) (by omega))'
    w = Walk(360, regs, m='6', cl='4', over=over, opts={'load': load})
    w.run(495)
    facts = []
    for i in range(4):
        s = s0 + i
        facts += [f'({g(s)}) % 8 = {s} := by omega', f'({g(s)}) / 8 = 7 * it + a := by omega', f"((({g(s)}) % 4 = 0) = {'True' if s % 4 == 0 else 'False'}) := {'eq_true' if s % 4 == 0 else 'eq_false'} (by omega)"]
    pre = ARITH + [f'have e{i} : {f}' for i, f in enumerate(facts)] + ['simp only [step0, ' + ', '.join(f'e{i}' for i in range(len(facts))) + ', List.cons_append, List.nil_append, List.append_assoc, ↓reduceIte]']
    F = ' ++ ('.join(f'step0 k t.1 ({g(s0 + i)})' for i in range(4)) + ' ++ F)))'
    b = f"{{i G μ ρ X Y it a P : Nat}} (hr : t.1.val % 2 = {r}) (ha : a < 7) (hP : P = (7 * it + a) % 2) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hi : i = t.1.val + 148 * it)"
    return 'set_option maxHeartbeats 1000000 in\n' + w.theorem(f'w0_loop{s0}_{r}', b, F, pre=pre)


def symbase():
    b = base(0); b[0] = A('rk'); return b
def some(regs, pc):
    r = {q: v for q, v in regs.items() if q in LIVE[pc]}; assert set(r) == LIVE[pc], (LIVE[pc] ^ set(r)); return r
AT = dict(head=197, eq=200, loop=205, ld=245, cmp=250, eqs=[253], found=257, out=275, val=dict(found=1, next=0, end=0), reg=dict(I=144, G=146, pre=145, it=149, i=151, pre2=155, m=198))
R0 = {**symbase(), 147: L(0), 148: P, 153: L(1), 154: L(32)}
rest = search('w0', AT, R0, ' {P rk : Nat}', [], None)
rest.append(place(257, AT['reg'], {**R0, 154: G}, 'w0_place', 360, {354: (Y, '((a_mad ..).trans (by omega))'), 356: (X, '((a_shl (P := 128) (by decide)).trans (by omega))')}, ' {P rk : Nat}', []))
def turn():
    out = []
    for last in (0, 1):
        r = some({**symbase(), 147: A('s'), 148: P, 145: A('(pre k G)'), 149: it, 154: G, 293: A('a144'), 294: Y, 296: X, 297: A('a148'), 298: A('a149'), 299: A('v')}, 495)
        w = Walk(495, r, m='m', cl='4', over={495: last}); w.run(197 if last else 360)
        out.append(w.theorem(f"w0_{'leave' if last else 'again'}", '{m : Nat} {G it X Y s P rk a144 a148 a149 v : Nat} ' + ('(hv : v = 7552)' if last else '(hv : v ≠ 7552 ∧ v < 8192)'), 'F'))
    return out
rest += turn()
def drain():
    w = Walk(275, {14: L(0), 147: L(0), 148: P}, m='6', cl='4'); w.run(1733)
    return w.theorem('w0_drain', '{I P : Nat} (hP : P = 7 * I % 2)', 'tail0 I ++ F', pre=['simp only [tail0, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil, List.cons_append, List.nil_append]'])
rest.append(drain())
T = lambda t: HEAD % ('Walk', t, 'walk0.py')
open(OUT + '/Walk0a.lean', 'w').write(T('The copies of one half round of stages') + '\n'.join(loop(s, r) for s in (0, 4) for r in (0, 1)) + TAIL)
open(OUT + '/Walk0b.lean', 'w').write(T('The block that has the copies made: its tiles') + '\n'.join(rest) + TAIL)
