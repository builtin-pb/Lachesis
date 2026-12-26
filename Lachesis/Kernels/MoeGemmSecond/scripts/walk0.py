"""The warp that has the copies made."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
OUT = os.path.dirname(D)
PL = {98: 'tokenScales', 102: 'weightScales', 106: 'tokens', 110: 'weights'}
G, P, X, Y, a, it = A('G'), Par('P'), A('X'), A('Y'), A('a'), A('it')
R = A('(ρ % (16 * μ) / ω)')
PLACE = {98: 2097152 + 4398046511104, 102: 2359296 + 4398046511104, 106: 1572864 + 4398046511104, 110: 1835008 + 4398046511104}
ARITH = ['have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room']

def base(r):
    return {0: L(r), 5: A('(k.arg 1)'), 11: A('(k.arg 0)'), 12: L(r), 15: L(0), 94: A('t.1'), **{q: L(v) for q, v in PLACE.items()}}

def loop(s0, r):
    j = Lin(s0, {'a': 8})
    g = lambda s: f'16 * it + 8 * a + {s}'
    regs = {**base(r), 113: L(s0), 114: P, 115: A('(pre k G)'), 116: it, 121: G, 143: R.mul(128), 144: Y, 145: X, 146: G.mul(7168) + X, 147: G.mul(4) + A('a').mul(2) + L(s0 // 4), 148: j.mul(128) + L(384)}
    regs = {q: v for q, v in regs.items() if q in LIVE[208]}
    assert set(regs) == LIVE[208], (LIVE[208] ^ set(regs))
    over = {157: 0}
    over = {216: j.mul(128), 264: (j + L(1)).mul(128), 304: (j + L(2)).mul(128), 375: j.mul(128) + L(896)}
    def load(pc, x):
        q = int(re.search(r'\(reg (\d+)\) \(Span', x.s).group(1)); m = PL[q]
        i = {226: 0, 229: 0, 237: 0, 242: 0, 277: 1, 282: 1, 317: 2, 322: 2, 356: 3, 361: 3}[pc]
        js = f'(j := {j + L(i)})'; jj = f"(j := {A('a').mul(2) + L(s0 // 4)})"
        if m == 'tokens': return '.tokens', f'(within_tokens h hG hT {js} (c := {r}) (by omega) (by decide))', f'(written_tokens hG hT {js} (c := {r}) (by omega) (by decide) h)', '(src_tokens hG hT hi (by omega) (by omega) (by omega))'
        if m == 'weights': return '.weights', f'(within_weights hG hT {js} (by omega))', f'(written_all h (by decide) (within_weights hG hT {js} (by omega)))', '(src_weights hG hT hi (by omega) (by omega) (by omega))'
        if m == 'tokenScales': return '.tokenScales', f'(within_sfa h hG hT {jj} (by omega))', f'(written_sfa h hG hT {jj} (by omega))', '(src_sfa hG hT hi (by omega) (by omega) (by omega))'
        return '.weightScales', f'(within_sfb hG hT {jj} (by omega))', f'(written_all h (by decide) (within_sfb hG hT {jj} (by omega)))', '(src_sfb hG hT hi (by omega) (by omega) (by omega))'
    w = Walk(208, regs, m='6', cl='4', over=over, opts={'load': load})
    ow = w.step
    def step():
        w.o['ec'] = '(ld_even hr)' if w.pc in (245, 289, 329, 368) else 'rfl'
        ow()
    w.step = step
    w.run(377)
    facts = []
    for i in range(4):
        s = s0 + i
        facts += [f'({g(s)}) % 8 = {s} := by omega', f'({g(s)}) / 8 = 2 * it + a := by omega', f"((({g(s)}) % 4 = 0) = {'True' if s % 4 == 0 else 'False'}) := {'eq_true' if s % 4 == 0 else 'eq_false'} (by omega)"]
    pre = ARITH + [f'have e{i} : {f}' for i, f in enumerate(facts)] + ['simp only [step0, ' + ', '.join(f'e{i}' for i in range(len(facts))) + ', hr, List.cons_append, List.nil_append, List.append_assoc, ↓reduceIte' + (', Nat.one_ne_zero' if r else '') + ']']
    F = ' ++ ('.join(f'step0 k t.1 ({g(s0 + i)})' for i in range(4)) + ' ++ F)))'
    b = f"{{i G μ ρ ω X Y it a P : Nat}} (hr : t.1.val % 2 = {r}) (ha : a < 2) (hP : P = (2 * it + a) % 2) (hG : Here k i G) (hT : TileAt k i G μ ρ ω X Y) (hi : i = t.1.val + 148 * it)"
    return 'set_option maxHeartbeats 1000000 in\n' + w.theorem(f'w0_loop{s0}_{r}', b, F, pre=pre)


def symbase():
    b = base(0); b[0] = A('rk'); b[12] = A('rk'); return b
def some(regs, pc):
    r = {q: v for q, v in regs.items() if q in LIVE[pc]}; assert set(r) == LIVE[pc], (LIVE[pc] ^ set(r)); return r
AT = dict(head=164, eq=167, loop=172, ld=174, cmp=179, eqs=[182], found=186, out=383, val=dict(found=1, next=0, end=0), reg=dict(I=111, G=112, pre=115, it=116, i=118, pre2=122, m=127))
R0 = {**symbase(), 113: L(0), 114: P, 120: L(1), 121: L(32)}
rest = search('w0', AT, R0, ' {P rk : Nat}', [], None)
rest.append(place(186, AT['reg'], {**R0, 121: G}, 'w0_place', 208, {203: (Y, '((a_mad ..).trans (by omega))'), 204: (X, '((a_shl (P := 128) (by decide)).trans (by omega))')}, ' {P rk : Nat}', []))
def turn():
    out = []
    for last in (0, 1):
        r = some({**symbase(), 113: A('s'), 114: P, 115: A('(pre k G)'), 116: it, 121: G, 143: A('a144'), 144: Y, 145: X, 146: A('a148'), 147: A('a149'), 148: A('v')}, 377)
        w = Walk(377, r, m='m', cl='4', over={377: last}); w.run(164 if last else 208)
        out.append(w.theorem(f"w0_{'leave' if last else 'again'}", '{m : Nat} {G it X Y s P rk a144 a148 a149 v : Nat} ' + ('(hv : v = 2432)' if last else '(hv : v ≠ 2432 ∧ v < 8192)'), 'F'))
    return out
rest += turn()
def drain(r):
    w = Walk(383, some({**base(r), 113: L(0), 114: P}, 383), m='m', cl='4'); w.run(1527)
    F = '(List.range 8).map (fun i => (⟨1, 64 * (N + i), m, .wait (emptyAt i) (odd (2 * I)) .cta⟩ : Entry)) ++ F' if r else 'F'
    return w.theorem(f'w0_drain{r}', '{m : Nat} {N I P : Nat} (hP : P = 2 * I % 2)', F, pre=['simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil, List.cons_append, List.nil_append]'] if r else [])
rest += [drain(0), drain(1)]
T = lambda t: HEAD % ('Walk', t, 'walk0.py')
open(OUT + '/Walk0a.lean', 'w').write(T('The copies of one half round of stages') + '\n'.join(loop(s, r) for s in (0, 4) for r in (0, 1)) + TAIL)
open(OUT + '/Walk0b.lean', 'w').write(T('The block that has the copies made: its tiles') + '\n'.join(rest) + TAIL)
