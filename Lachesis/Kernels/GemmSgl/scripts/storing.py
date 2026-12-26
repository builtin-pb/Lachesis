"""The warps that store: the way in, a square's answer, its scales, and its four quarters."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
l = A('l'); a4 = A('(l / 2 % 4)'); b1, b2 = A('(l / 2 % 2)'), A('(l / 4 % 2)'); w4 = A('(l / 32)')
O = {880: l.mul(64) + a4.mul(16), 900: A('(64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))'), 902: A('(64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))'), 904: A('(64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))')}
TOK, WGT = A('(Arr.tokenScale.addr k)'), A('(Arr.weightScale.addr k)')
def base(q, v=True): return A(f"((p + l / 32 * 2097152{' + 128 * (v % 4)' if v else ''}{f' + {32 * q}' if q else ''}) % 4294967296)")
TURN = 'turned k'
OWN = '(ownRow k t.1 a v)'; FC = '(firstCol k t.1 a v)'; SL = '(slice k t.1 a v)'
# what the registers hold: always; at the head of square `v`; and in it, once set
FIX = {10: L(262144), 11: A('(M k)'), 12: A('(N k)'), 26: TOK, 27: A('(field k 1288 4)'), 28: WGT, 29: A('(field k 1304 4)'), 192: A('(cx k t.1 % 2)'), 193: A('(cy k t.1 % 2)'), 211: L(1), 265: Ind(f'¬{TURN}'),
       880: Adr(RK, O[880]), 881: w4.mul(32), 883: l, 884: l, 885: base(0, False), 890: Adr(RK, l.mul(4)), 895: L(4398046511104 + 262144 + 1664), 896: WGT, 897: TOK, 900: Adr(RK, O[900]), 902: Adr(RK, O[902]), 904: Adr(RK, O[904])}
def head(v): return {**FIX, 898: A(f'({v} % 4)'), 905: A(f'({v} / 4 % 2)'), 906: A(f'({v} % 2)'), 907: A(f'({v} / 2 % 2)'), 208: A(f'(across2 k t.1 a {v})'), 209: A(f'(slice k t.1 a {v})'), 212: A(f'(down2 k t.1 a {v})')}
KEEP = {919: A('dn'), 920: A('dc'), 921: A('sl')}      # the answer's three numbers, live only if it says yes
SQ = {**head('v'), **KEEP, 918: Ind('more (a v) = true'), 992: A('(v % 2)') + L(1), 993: A(OWN), 994: A(FC), 995: A(f'((N k + (2 ^ 32 - {FC})) % 2 ^ 32)'), 1003: A('u'), 1004: A('r'), 1016: Ind('31 < l'), 1020: base(0), 1055: Adr(RK, A('(v % 4)').mul(8)),
      1538: A('(v % 4)') + L(1), 1627: Ind('v % 4 = 3'), 1628: Ind('v % 2 = 1'), 1629: Ind('more (a v) = true'), **{x: L(1) for x in (1017, 1318, 1468, 1622)}, **{x: L(128) for x in (1018, 1319, 1469, 1623)}}
# each quarter: the first of the lines behind which its scales, its sums, its stores and its copy begin, the last line's next; the load of its sums, the copy; the first of the 16 registers of results
Q = [dict(c=1205, a=1216, ld=1222, p=1303, b=1397, st=1402, e=1409, w=1155), dict(c=1307, a=1315, ld=1316, p=1409, b=1503, st=1509, e=1516, w=1300), dict(c=1413, a=1421, ld=1422, p=1516, b=1616, st=1622, e=1629, w=1449), dict(c=1520, a=1528, ld=1529, p=1629, b=1633, st=1639, e=1649, w=1603)]
for z in Q: SQ.update({z['w'] + i: A(f'(V {i})') for i in range(16)})
ACT = {1034: '.barSync 6 160', 1035: '.ptr', 1085: '.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta', 1088: '.answer (v % 2) v', 1097: '.fence (.proxy (.sp .shared))', 1098: '.fence (.restricted (.sharedCta true))', 1102: '.arrive 0 (backAt (v % 2)) 0 .relaxed .cluster',
       1190: f'.row ({OWN} + l)', 1199: f'.colOne ({FC} + l)', 1204: '.barSync 1 128', 1220: '.wait (tfullAt (v % 4)) (odd (v / 4 + 1)) .acquire .cta', 1221: '.fence .tcAfter', 1530: '.tcwait', 1531: '.fence .tcBefore', 1534: '.arrive (lead (rk k t.1)) (temptyAt (v % 4)) 0 .relaxed .cluster'}
PUT = {}; COLS = {}
for q, z in enumerate(Q):
    lds = [i for i in range(z['c'], z['a']) if CODE[i].k == 'ld']
    for i, pc in enumerate(lds): ACT[pc] = f'.cols {8 * q + i}'
    COLS[q] = [x for i in lds for x in CODE[i].dst]
    ACT[z['ld']] = f'.tcld (l / 32 * 2097152 + 128 * (v % 4) + {32 * q})'
    for j in range(4): PUT[z['p'] + j] = (q, j); ACT[z['p'] + j] = f'.put (bufAt {q} + (64 * l + 16 * (l / 2 % 4 ^^^ {j}))) {q} {j} (isRow k t.1 a v l)'
    ACT[z['b']] = '.fence (.proxy (.sp .shared))'; ACT[z['b'] + 1] = ACT[z['e'] - 1] = '.barSync 1 128'
    ACT[z['st']] = f'.store {q} (({FC} + {32 * q}) % 2 ^ 32) {OWN} {SL}'; ACT[z['st'] + 1] = '.commitG'; ACT[z['st'] + 2] = '.waitRead'; ACT[z['st'] + 3] = ACT[z['b']]
def dec(v): return ('dec', v)
class W(Walk):
    """`from_`: which operation and operands gave a register."""
    from_ = {}
    def alu(s, x):
        z = s.over.get(s.pc)
        if isinstance(z, tuple) and z[0] == 'dec':
            v = z[1]; ns = '[' + ', '.join(str(s.opd(b)) for b in x.args) + ']'; op = '.' + x.op.replace('Cmp.', '.') if ' ' not in x.op else f"(.{x.op.replace('Cmp.', '.')})"
            s.emit(f'Go.alu (pc := {s.pc}) (ns := {ns}) (w := {v}) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply {op} {ns} = {v}) (by decide +kernel) hl)', [(x.dst[0], v)]); return
        if x.op.startswith('flt') or x.op.startswith('fcvt'):
            s.o['any'] = lambda op, a: '(mul_total _)' if op.startswith('flt') else '(cvt_total _)'; s.over = {**s.over, s.pc: 'any'}; s.from_[x.dst[0]] = [int(b.split()[1]) for b in x.args]
        super().alu(x)
    def two(s, d):
        q1, q0 = s.from_[d]; p0, p1 = s.from_[q0][1], s.from_[q1][1]
        return f'(two e{p0} e{q0} e{p1} e{q1} e{d})'
    def step(s):
        pc = s.pc; x = CODE[pc]; P = f'(pc := {pc})'; hm = f'h rfl rfl rfl {HM}'
        if pc == 1201: s.entry(f".stage l {s.o['own']}")
        elif pc in ACT: s.entry(ACT[pc])
        if (pc not in ACT and pc != 1201) or x.k in ('waitLoop', 'fence', 'arrive') or pc in (1088, 1035): return super().step()
        s.pc += 1
        if x.k == 'ld' and 'Space.global' in x.s:
            r, lt, at = s.o['scale']; s.emit(f"Go.{r} {P} {hm} (dV rfl {lt} rfl) {at} fun e{pc} =>", [(x.dst[0], A(f'e{pc}'))], intro=' ')
        elif x.k == 'ld':
            c = int(ACT[pc].split()[1]); es = [f'c{pc}{j}' for j in range(4)]
            s.emit(f"Go.cols4 {P} (c := {c}) (i' := {c % 8}) {hm} (scaleOpd rfl) (by decide) rfl fun {' '.join(es)} =>", list(zip(x.dst, map(A, es))), intro=' ')
        elif x.k == 'bar':
            i, c = [s.r[b].c for b in x.src]; s.emit(f'Go.barSync {P} (id := {i}) (c := {c}) {hm} rfl rfl rfl (by decide)'); s.n += 1; s.dm += 1
        elif pc == 1201: s.emit(f"Go.stage {P} (c := l) (e := {s.r[1011]}) {hm} (dAt (c := 16896) rfl (by omega) (by omega) (by unfold scaleAt; omega)) rfl {'(fun _ => rfl)' if s.o['own'] == 'true' else 'nofun'} hl")
        elif x.k == 'st':
            q, j = PUT[pc]; c = re.search(r'disp [0-9]+ 32 ([0-9]+)', x.s).group(1)
            s.emit(f"Go.put {P} (o := bufAt {q} + (64 * l + 16 * (l / 2 % 4 ^^^ {j}))) (c := {j}) (r := r) {hm} (dAt (c := {c}) rfl (by omega) (by omega) (by unfold bufAt; omega)) (by unfold bufAt smBytes; omega) rfl rfl rfl rfl rfl hr {' '.join(f'(hV {4 * j + i} (by decide))' for i in range(4))} rfl")
        elif x.k == 'tcLd':
            q = [i for i, z in enumerate(Q) if z['ld'] == pc][0]
            s.emit(f"Go.tcld {P} {hm} (Nat.succ_pos _) ⟨rfl, by decide⟩ rfl (by rw [hp1]; omega) (by omega) ⟨128 * (v % 4) + {32 * q}, by omega, by omega⟩ (fresh rfl) fun q2 hq =>", [], intro=' '); s.dm += 1
            s.r = {**{d: A(f'(q2.sums {j})') for j, d in enumerate(x.dst)}, **s.r}; s.sel(LIVE[s.pc] | set(KEEP))
        elif x.k == 'tcWait': s.emit(f'Go.tcwait {P} {hm} (Nat.succ_pos _)'); s.dm += 1
        elif x.k == 'groupCommit': s.emit(f'Go.commitG {P} {hm}')
        elif x.k == 'asyncWait': s.emit(f'Go.waitRead {P} {hm}')
        elif x.k == 'cpBulk':
            q = [i for i, z in enumerate(Q) if z['st'] == pc][0]
            s.emit(f"Go.store {P} (c := {q}) (x := {A(FC) + L(32 * q)}) (y := {OWN}) (z := {SL}) {hm} (Nat.succ_pos _) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl rfl (by omega) (by omega) hsl (fun hr => by have := hR hr; omega) (by decide) (by omega) rfl rfl")
        else: raise Exception((pc, x.s))
def live(pc): return (LIVE[pc] - NEVER) | (set() if pc in (346, 1080) else set(KEEP))
def at(pc, **o):
    r = {q: SQ[q] for q in sorted(live(pc))}; return {**r, **{q: v for q, v in o.get('up', {}).items() if q in r}}
def text(r): return '[' + ', '.join(f'({a_}, {v_})' for a_, v_ in r.items()) + ']'
def walk(pc, to, regs, split=None, **o):
    w = W(pc, regs, keep=set(KEEP), **o).start()
    while True:
        w.step()
        if w.pc == to: break
        if w.pc == split:
            w.sel(live(split)); told = {**w.r, **{r_: A(f'(C {j})') for j, r_ in enumerate(o['cols'])}}
            w.out.append(f'  refine Go.forget (r := q.row) (fun C => {text(told)}) rfl hp rfl fun q1 hp1 hr1 => ?_'); w.r = {**w.r, **{r_: A(f'(q1.col {j})') for j, r_ in enumerate(o['cols'])}}
        if w.since >= 24: w.sel(LIVE[w.pc] | set(KEEP))
    if to < 1781: w.sel(live(to))
    return w
class Case:
    """One way through a stretch, the proof that its list is the stretch's, and what it hands on."""
    def __init__(s, w, lst, args): s.w, s.lst, s.args = w, lst, args
def thm(name, hyps, start, cont, lst, cases, regs, bind='', qe='q', pre=(), split=None):
    """One theorem for a stretch: from `start` with `regs` the list `lst`, `cont` what follows: (line, meetings, registers)."""
    mm = lambda dm: f'(m + {dm})' if dm else 'm'; N = max(c.w.n for c in cases); to, dm, end = cont
    o = [f'theorem {name} (h : Setup k d) {hyps}\n    (cont : {bind}Go k d t a n {to} {mm(dm)} 2 {qe} {text(end)} F) :\n    Go k d t a (n + {N}) {start} m 2 q {text(regs)} ({lst} ++ F) := by', "  have hrk := h.rk_lt t.1; have hln : ln t < 32 := Nat.mod_lt _ (by decide)"] + ['  ' + p for p in pre] + ([f'  {split}'] if split else [])
    for c in cases:
        assert (c.w.pc, c.w.dm) == (to, dm), (name, c.w.pc, c.w.dm)
        es = [f"⟨(v + 1), 0, {i}, {mm(d_)}, {act}, {ld}⟩" for i, d_, act, ld in c.w.ents]
        b = [f"  rw [show {lst} = [{', '.join(es)}] from {c.lst}]"] + ([f'  refine Go.mono (n := n + {c.w.n}) ?_ (by omega)'] if c.w.n < N else []) + c.w.out + [f'  exact cont{c.args}']
        o += [('  · ' if i == 0 else '    ') + x[2:] for i, x in enumerate(b)] if split else b
    return '\n'.join(o) + '\n'
def write(f, title, ts): open(OUT + f'/{f}.lean', 'w').write(HEAD % ('StoringBase', title, 'storing.py') + '\n'.join(ts) + TAIL)
L7 = '(hl : l < 128)'; SMALL = f'(hR : Real k a v → {FC} < 2 ^ 31 ∧ {OWN} < 2 ^ 31)'; ROW = 'isRow k t.1 a v l = true'
HO, HF = f'have hfr : {OWN} % 128 = 0 ∧ {OWN} < 4294967296 := own_row', f'have hfc : {FC} % 128 = 0 ∧ {FC} < 4294967296 := first_col'
E1, E2 = 'have e1 : 32 * (4 + l / 32 - 4) + l % 32 = l := by omega', 'have e2 : 4 + l / 32 - 4 = l / 32 := by omega'
WL = '(4 + l / 32) (l % 32)'

# ---- the way in, up to the first square ----
IN = {**FIX, 14: L(128) + l, 16: L(4) + w4, 8: A('x8'), 9: A('x9'), 23: A('(rk k t.1)'), 127: A('(l % 32)'), 208: A('(across2 k t.1 (fun _ => 0) 0)'), 209: L(0), 212: A('(down2 k t.1 (fun _ => 0) 0)'), 283: L(1)}
ov = {666: dec(L(1)), 667: Ind('¬rk k t.1 = 0'), 765: dec(L(1)), 1030: dec(L(0)), 1039: dec(l), 1040: dec((L(128) + l).mul(65536)), 1041: dec(w4.mul(2097152)), 1042: dec((L(128) + l).mul(32)), 1043: dec(a4.mul(64)), 1044: dec(b1.mul(2)), 1045: dec(b2.mul(4)), 1046: dec((L(128) + l).mul(4)), 1047: dec(a4.mul(8)), 1048: dec(a4.mul(72)),
      1049: dec(A('(l % 2)').mul(32) + A('(l / 8)').mul(256)), 1050: dec(l.mul(32) + a4.mul(8)), 1051: dec(O[880]), 1053: dec(w4.mul(32)), 1054: dec(l), 1057: (A('((e1035 + l / 32 * 2097152) % 4294967296)'), '((a_add ..).trans (by omega))'),
      1058: dec(A('((4294967296 - 2 * (l / 2 % 2)) % 4294967296)')), 1059: dec(A('((4294967298 - 4 * (l / 4 % 2)) % 4294967296)')), 1060: dec(A('((4294967296 - 4 * (l / 4 % 2)) % 4294967296)')), 1061: dec(l.mul(4)),
      1071: dec(A('((4294967296 - 32 * (l / 2 % 2)) % 4294967296)')), 1073: dec(A('((4294967296 - 64 * (l / 4 % 2)) % 4294967296)')), 1075: dec(A('((4294967328 - 64 * (l / 4 % 2)) % 4294967296)')),
      1072: (Adr(RK, O[900]), '(sBack (y := 32 * (l / 2 % 2)) (by omega) (by omega) rfl (by omega))'), 1074: (Adr(RK, O[902]), '(sBack (y := 64 * (l / 4 % 2)) (by omega) (by omega) rfl (by omega))'), 1076: (Adr(RK, O[904]), '(sWrap (by omega) (by omega) (by omega))')}
w = W(346, {q: IN[q] for q in sorted(live(346)) if q in IN}, over=ov).start(); w.run(1080); w.args = ' e1035'
write('StoringLines', 'The storing warps, line by line: the way in', [abbrev('sHead', '(a : Nat → Nat) (v l p : Nat)', at(1080), 'The registers before square `v`.'), w.theorem('sto_in', '{l x8 x9 : Nat} ' + L7, pre=['have hb : l / 2 % 4 = l / 2 % 2 + 2 * (l / 4 % 2) := by omega'], V='0', bind='∀ e1035, ', qe='{ q with ptr := e1035 }')])

# ---- the answer read, the square turned ----
ts = []; cs = []; X, Y = '(bits (a v) 0 32)', '(bits (a v) 32 16)'
half = lambda x: (A(f'({x} / 2)'), '(half (by omega))'); shr = lambda x: (A(f'({x} / 2)'), '((a_shr_div (P := 1) (by decide)).trans (by omega))')
for tn in (1, 0):
    for yes in (1, 0):
        ov = {1157: half(X), 1158: shr(X), 1161: half(Y), 1162: shr(Y), 1164: (A(f'(ofInt 32 (({Y} / 2 : Nat) - ({X} / 2 : Nat) : Int))'), '(a_sub ..)'), 1166: (A(f'(ofInt 32 (({X} / 2 : Nat) - ({Y} / 2 : Nat) : Int))'), '(a_sub ..)'),
              1165: (A(f'(2 * ({Y} / 2) + {X} % 2)'), '(turnd rfl (by omega))'), 1167: (A(f'(2 * ({X} / 2) + {Y} % 2)'), '(turnd rfl (by omega))')} if yes else {}
        w = walk(1080, 1168, at(1080, up={265: Ind(f'¬{TURN}', (not tn, '(not_not_intro ht)' if tn else 'ht'))}), over=ov, ans=('v', '(v % 2)'), more=(bool(yes), 'hy'), yes='hy', ind=True)
        f_ = lambda n_: f'by simp only [{n_}, corner, ht, ite_{"true" if tn else "false"}]'
        cs.append(Case(w, 'rfl', f" _ _ _ (fun _ => ⟨{f_('down2')}, {f_('across2')}, rfl⟩)" if yes else ' _ _ _ (fun e => absurd e hy)'))
NEXT = 'more (a v) = true → (dn + cx k t.1 % 2) % 2 ^ 32 = down2 k t.1 a (v + 1) ∧ (dc + cy k t.1 % 2) % 2 ^ 32 = across2 k t.1 a (v + 1) ∧ sl = slice k t.1 a (v + 1)'
ts.append('/-- The answer, and what it makes of the next square. -/\n' + thm('sto_read', '{v l p : Nat} ' + L7, 1080, (1168, 0, at(1168)), 'reading v 0 m ![1085, 1088, 1097, 1098, 1102]', cs, at(1080), bind=f'∀ dn dc sl : Nat, ({NEXT}) → ', pre=['have hh := h.half', f'have hx1 : {X} < 4294967296 := bits_lt; have hx2 : {Y} < 65536 := bits_lt'], split='by_cases ht : turned k <;> by_cases hy : more (a v) = true'))

# ---- the row's scale ----
UPS = f'Up ({OWN} + l) (M k) ∧ Up {FC} (N k)'; cs = []; HT = 'have hz := h.sizes; have ht := h.scaleTop'
RW = f'((M k + (2 ^ 32 - ({OWN} + l))) % 2 ^ 32)'; WRAP = '((a_sub ..).trans (subWrap (by omega) (by omega)))'; MIN = f'(AluOp.apply (.min 32 true) [{RW}, {SQ[995]}])'
none = lambda: (L(0), '((a_eq ..).trans (ind_zero (by omega)))')
for yes in (1, 0):
    ov = {1168: none(), 1170: (A(OWN), '((a_shl (P := 128) (by decide)).trans rfl)'), 1171: (A(FC), '((a_shl (P := 128) (by decide)).trans rfl)'), 1172: (SQ[995], WRAP), **{i: 'any' for i in range(1173, 1181)}, 1184: (A(f'({OWN} + l)'), '((a_add ..).trans (by omega))'), 1185: (A(RW), WRAP), 1186: (A(MIN), 'rfl'),
          1187: (Ind(f'¬({UPS})', (not yes, '(not_not_intro hU)' if yes else 'hU')), '((minUp (by omega) (by omega)).trans (ind_congr (by unfold Up; omega)))')}
    w = walk(1168, 1191, at(1168), over=ov, any=lambda op, a: '⟨_, (gives_apply rfl).2 rfl⟩', scale=('row', '(add64_lt e999)', '(eachRow h (fun hr => (hR hr).2) (scaleAddr e996 e997 e998 e999 (by omega) hl) hl hU.1)'))
    U = ' ⟨scaleAddr e1000 e1001 e1002 e1003 (by omega) hl, add64_lt e1003⟩'
    cs.append(Case(w, 'by rw [scaleRow, e1]; exact ' + ('ite_eq_left (decide_eq_true hU)' if yes else 'ite_eq_right (by simp [isRow, hU])'), (' { q with row := e1190 } e1190 _ rfl (fun _ => rfl)' if yes else ' q 0 _ rfl (fun e => absurd (of_decide_eq_true e) hU)') + U))
UB = f'({FC} < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ({FC} + l)) % 2 ^ 64) ∧ u < 2 ^ 64'
ts.append("/-- The row's scale, if it has one; else 0. -/\n" + thm('sto_row', '{v l p dn dc sl : Nat} ' + L7 + ' ' + SMALL, 1168, (1191, 0, at(1191)), f'scaleRow k t.1 {WL} a v m', cs, at(1168), bind=f'∀ (q1 : St) (r u : Nat), q1.ptr = q.ptr → ({ROW} → r = q1.row) → ({UB}) → ', qe='q1', pre=[HO, HF, HT, E1], split=f'by_cases hU : {UPS}'))
# ---- the column's scale, staged ----
INC = f'Low {OWN} (M k) ∧ Low2 l {SQ[995]}'; cs = []
for yes in (1, 0):
    ov = {1191: none(), 1195: (Ind(f'¬Low {OWN} (M k)'), '(leLow (by omega) (by omega))'), 1196: (Ind(f'¬Low2 l {SQ[995]}'), '(geLow2 hl (by omega))'), 1197: (Ind(f'¬({INC})', (not yes, '(not_not_intro hU)' if yes else 'hU')), 'orNot'), 1200: Ind('31 < l')}
    w = walk(1191, 1205, at(1191), over=ov, own='true' if yes else 'false', scale=('colOne', 'hu.2', '(eachCol h (fun hr => (hR hr).1) hu.1 hU.2)'))
    cs.append(Case(w, f"by rw [scaleCol, e1, ite_eq_{'left' if yes else 'right'} hU]; rfl", ' _ rfl rfl'))
ts.append("/-- The column's scale, staged. -/\n" + thm('sto_col', f'{{v l p dn dc sl r u : Nat}} {L7} {SMALL} (hu : {UB})', 1191, (1205, 1, at(1205)), f'scaleCol k t.1 {WL} a v m', cs, at(1191), bind='∀ q1 : St, q1.ptr = q.ptr → q1.row = q.row → ', qe='q1', pre=[HO, HF, HT, E1], split=f'by_cases hU : {INC}'))
write('StoringScales', 'The storing warps: the answer read, the scales loaded', ts)

# ---- a quarter: its sums loaded and scaled; kept in its buffer; the buffer copied out ----
VS = '{v l p dn dc sl r : Nat} '
for q, z in enumerate(Q):
    ts = []; over = {i: (base(j), '((a_add ..).trans (by omega))') for j, i in enumerate((1206, 1315, 1421, 1528))}
    end = [1303, 1397, 1503, 1616][q]; res = range(z['w'], z['w'] + 16)
    w = walk(z['c'], end, at(z['c']), split=z['a'], cols=COLS[q], over=over)
    V = f"(fun i => [{', '.join(str(w.r[r_]) for r_ in res)}].getD i 0)"
    ts.append("/-- Its scales and its sums, scaled. -/\n" + thm(f'sto_take{q}', VS + L7 + ' (hw : wp t = 4 + l / 32) (hp : q.ptr = p)', z['c'], (end, 2 if q == 3 else 1, at(end)), f'taken k t.1 (4 + l / 32) v {q} m', [Case(w, 'by rw [taken, e2]; rfl', f" q2 {V} ((congrArg St.ptr hq).trans hp1) ((congrArg St.row hq).trans hr1) (by\n    have hC : q2.col = q1.col := (congrArg St.col hq).trans rfl\n    unfold Ready; rw [hC]; exact upto16 {' '.join(w.two(r_) for r_ in res)})")], at(z['c']),
        bind='∀ (q1 : St) (V : Nat → Nat), q1.ptr = p → q1.row = q.row → Ready q1 r V → ', qe='q1', pre=[E2, 'have hld : lead (rk k t.1) < 4 := by unfold lead; omega']))
    w = walk(z['p'], z['p'] + 4, at(z['p']))
    ts.append("/-- Kept in its buffer. -/\n" + thm(f'sto_keep{q}', VS + '{V : Nat → Nat} ' + f'{L7} (hr : {ROW} → r = q.row) (hV : Ready q r V)', z['p'], (z['p'] + 4, 0, at(z['p'] + 4)), f'kept k t.1 {WL} a v {q} m', [Case(w, 'by simp only [kept, e1]; rfl', '')], at(z['p']), pre=[E1, 'obtain ⟨hx0, hx1, hx2, hx3⟩ := xors l', 'have hb : l / 2 % 4 = l / 2 % 2 + 2 * (l / 4 % 2) := by omega']))
    cs = []
    for yes in (0, 1):
        w = walk(z['b'], z['e'], at(z['b'], up={1016: Ind('31 < l', (not yes, 'h4'))}), over={1643: Ind('v % 4 = 3'), 1644: Ind('v % 2 = 1'), 1645: (SQ[918], 'indEq1')})
        cs.append(Case(w, f"by simp only [copied, show {'' if yes else '¬'}4 + l / 32 = 4 by omega, ite_{'true' if yes else 'false'}]; rfl", ''))
    ts.append("/-- Copied out. -/\n" + thm(f'sto_copy{q}', f'{{v l p dn dc sl{" r" if q < 2 else ""} : Nat}} {"{V : Nat → Nat} " if q < 3 else ""}{L7} {SMALL} (hsl : slice k t.1 a v < 2 ^ 31)', z['b'], (z['e'], 2, at(z['e'])), f'copied k t.1 (4 + l / 32) a v {q} m', cs, at(z['b']), pre=[HO, HF], split='by_cases h4 : 31 < l'))
    if q == 3:
        for yes in (1, 0):
            ov = {1650: A('((v + 1) / 2 % 2)'), 1651: A('((v + 1) % 2)'), 1655: A('((v + 1) / 4 % 2)'), 1656: A('((v + 1) % 4)')}
            if yes: ov.update({1652: (A('(across2 k t.1 a (v + 1))'), '((a_add ..).trans hn.2.1)'), 1653: (A('(down2 k t.1 a (v + 1))'), '((a_add ..).trans hn.1)'), 1657: (A('(slice k t.1 a (v + 1))'), '((a_mov ..).trans hn.2.2)')})
            else: ov.update({1652: (A('((dc + cy k t.1 % 2) % 2 ^ 32)'), '(a_add ..)'), 1653: (A('((dn + cx k t.1 % 2) % 2 ^ 32)'), '(a_add ..)')})
            w = W(1649, at(1649, up={1629: Ind('more (a v) = true', (bool(yes), 'hy'))}), over=ov, keep=set()).start()
            while w.pc != (1080 if yes else 1782): w.step()
            if yes: w.sel(live(1080))
            ts.append(w.theorem(f'sto_{"next" if yes else "end"}', '{v l p dn dc sl : Nat} ' + f"(hy : {'' if yes else '¬'}more (a v) = true)" + (f" (hn : {NEXT.split('→ ')[1]})" if yes else ''), **({} if yes else dict(tail=1, F='[]'))))
    write(f'Storing{q}', f'The storing warps, line by line: quarter {q} of a square', ts)
