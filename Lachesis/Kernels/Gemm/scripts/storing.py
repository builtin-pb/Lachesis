"""The warps that store: a square's answer, its scales, and its four quarters."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
l = A('l'); a4 = A('(l / 2 % 4)'); a1 = A('(l / 2 % 2)'); w4 = A('(l / 32)'); P32 = 2 ** 32
CXL, CYL = A('(cx k t.1 % 2)'), A('(cy k t.1 % 2)')
PG = 4398046511104 + 262144
RD = A('(rk k t.1)')
O = {934: l.mul(64) + a4.mul(16), 952: A('(64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))'), 954: A('(64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))'), 956: A('(64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))')}
TOK, WGT = A('(Arr.tokenScale.addr k)'), A('(Arr.weightScale.addr k)'); f28, f31 = A('(field k 1288 1)'), A('(field k 1304 1)')
B9 = lambda q, v=True: A(f"((p + l / 32 * 2097152{' + 128 * (v % 4)' if v else ''}{f' + {32 * q}' if q else ''}) % 4294967296)")
FIX = {10: L(262144), 11: A('(M k)'), 12: A('(N k)'), 27: TOK, 28: f28, 30: WGT, 31: f31, 212: CXL, 213: CYL, 242: L(0), 300: A('(field k 1968 4)'), 934: Adr(RK, O[934]), 937: l, 938: l, 939: B9(0, False), 944: Adr(RK, l.mul(4)),
       949: L(PG + 1664), 952: Adr(RK, O[952]), 954: Adr(RK, O[954]), 956: Adr(RK, O[956])}
OWN = '(ownRow k t.1 a v)'; FC = '(firstCol k t.1 a v)'; SL = A('(slice k t.1 a v)')
def loop(v): return {950: A(f'({v} % 4)'), 957: A(f'({v} / 4 % 2)'), 958: A(f'({v} % 2)'), 959: A(f'({v} / 2 % 2)'), 193: A(f'(down2 k t.1 a {v})'), 240: A(f'(across2 k t.1 a {v})'), 241: A(f'(slice k t.1 a {v})')}
HEADR = {**FIX, **loop('v')}
MORE = Ind('more (a v) = true')
VIS = {**HEADR, 970: MORE, 971: A('dn'), 972: A('dc'), 973: A('sl'), 1052: A('(v % 2)') + L(1), 1053: A(OWN), 1054: A(FC), 1149: l, 1117: B9(0), 1153: Adr(RK, A('(v % 4)').mul(8)), 1150: Ind('31 < l'), 1276: Ind('31 < l'), 1398: Ind('31 < l'), 1520: Ind('31 < l'), 1557: A('(v % 4)') + L(1), 1064: A('r'),
       1273: Ind('field k 1304 1 = 0'), 1395: Ind('field k 1304 1 = 0'), 1517: Ind('field k 1304 1 = 0')}
def cols(f): return {**{1148 - j: A(f'({f} {j})') for j in range(31)}, 1106: A(f'({f} 31)')}
# lines and stages of each quarter
Q = [dict(c0=1406, cl=1407, a0=1415, ld=1424, put=1505, b0=1513, st=1516, b1=1523), dict(c0=1523, cl=1524, a0=1532, ld=1534, put=1615, b0=1623, st=1627, b1=1634), dict(c0=1634, cl=1635, a0=1643, ld=1645, put=1726, b0=1734, st=1738, b1=1745), dict(c0=1745, cl=1746, a0=1754, ld=1756, put=1843, b0=1851, st=1855, b1=1864)]
AT = "(by unfold bufAt; omega)"
def bufo(q, j): return f'bufAt {q} + (64 * l + 16 * (l / 2 % 4 ^^^ {j}))'
TWO = {}
ACT = {1144: '.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta', 1147: '.answer (v % 2) v', 1156: '.fence (.proxy (.sp .shared))', 1157: '.fence (.restricted (.sharedCta true))', 1161: '.arrive 0 (backAt (v % 2)) 0 .relaxed .cluster',
       1095: '.barSync 6 160', 1096: '.ptr', 1248: '.row 0', 1354: f'.row ({OWN} + l)', 1357: '.colOne 0', 1366: f'.colOne ({FC} + l)', 1370: '.barSync 1 128', 1422: '.wait (tfullAt (v % 4)) (odd (v / 4 + 1)) .acquire .cta', 1423: '.fence .tcAfter',
       1757: '.tcwait', 1758: '.fence .tcBefore', 1761: '.arrive (lead (rk k t.1)) (temptyAt (v % 4)) 0 .relaxed .cluster'}
PUTREG = {}
for q, z in enumerate(Q):
    for i in range(8): ACT[z['cl'] + i] = f'.cols {8 * q + i}'
    ACT[z['ld']] = f'.tcld (l / 32 * 2097152 + 128 * (v % 4) + {32 * q})'
    for j in range(4): ACT[z['put'] + j] = f'.put ({bufo(q, j)}) {q} {j} o'; PUTREG[z['put'] + j] = (q, j)
    ACT[z['put'] + 4] = '.fence (.proxy (.sp .shared))'; ACT[z['b0'] - 1] = '.barSync 1 128'; ACT[z['b1'] - 1] = '.barSync 1 128'
    ACT[z['st']] = f'.store {q} (({FC} + {32 * q}) % 2 ^ 32) {OWN} {SL}'; ACT[z['st'] + 1] = '.commitG'; ACT[z['st'] + 2] = '.waitRead'
PRODUCER = {}
class W(Walk):
    def alu(s, x):
        z = s.over.get(s.pc)
        if isinstance(z, tuple) and z[0] == 'dec':
            v = z[1]; ns = '[' + ', '.join(str(s.opd(b)) for b in x.args) + ']'; op = x.op if ' ' not in x.op else f'({x.op})'; op = '.' + op if op[0] != '(' else '(.' + op[1:]
            op = op.replace('Cmp.', '.')
            s.emit(f'Go.alu (pc := {s.pc}) (ns := {ns}) (w := {v}) h rfl rfl rfl rfl rfl (lanes (P := fun l => AluOp.apply {op} {ns} = {v}) (by decide +kernel) hl)', [(x.dst[0], v)]); return
        if x.op.startswith('flt') or x.op.startswith('fcvt'):
            s.o['any'] = lambda op, a: '(mul_total _)' if op.startswith('flt') else '(cvt_total _)'; s.over = {**s.over, s.pc: 'any'}
            PRODUCER[x.dst[0]] = [int(b.split()[1]) for b in x.args]
        super().alu(x)
    def two(s, d):
        q1, q0 = PRODUCER[d]; p0, p1 = PRODUCER[q0][1], PRODUCER[q1][1]
        return f'(two e{p0} e{q0} e{p1} e{q1} e{d})'
    def step(s):
        pc = s.pc; x = CODE[pc]; hm = f'h rfl rfl rfl {HM}'; P = f'(pc := {pc})'
        if x.k == 'ld' and 'Space.global' in x.s and pc not in ACT:
            s.pc += 1; s.emit(f"Go.scale {P} h rfl rfl (dV rfl {s.o['lt'][x.src[0]]} rfl) ({s.o['at'][x.src[0]]}.imp_left fun h => .inl ⟨_, h⟩) fun e{pc} =>", [(x.dst[0], A(f'e{pc}'))], intro=' '); return
        if pc not in ACT and not (x.k == 'st' and pc == 1367): return super().step()
        if pc == 1367: s.entry(s.o['stage'])
        else: s.entry(ACT[pc])
        if x.k in ('waitLoop', 'fence', 'arrive') or pc in (1147, 1096): return super().step()
        s.pc += 1
        if x.k == 'ld' and 'Space.global' in x.s:
            s.emit(f"Go.{'row' if x.dst[0] == 1064 else 'colOne'} {P} {hm} (dV rfl {s.o['lt'][x.src[0]]} rfl) {s.o['at'][x.src[0]]} fun e{pc} =>", [(x.dst[0], A(f'e{pc}'))], intro=' ')
        elif x.k == 'ld':
            c = int(ACT[pc].split()[1]); ds = x.dst; o = int(re.search(r'Src.shared (\d+)', x.s).group(1)); es = [f'c{pc}{j}' for j in range(4)]
            s.emit(f"Go.cols4 {P} (c := {c}) (i' := {c % 8}) {hm} (scaleOpd rfl) (by decide) rfl fun {' '.join(es)} =>", list(zip(ds, map(A, es))), intro=' ')
        elif x.k == 'bar':
            i, c = [s.r[b].c for b in x.src]; s.emit(f'Go.barSync {P} (id := {i}) (c := {c}) {hm} rfl rfl rfl (by decide)'); s.n += 1; s.dm += 1
        elif pc == 1367: s.emit(f"Go.stage {P} (c := l) (e := {s.r[1112]}) {hm} (dAt (c := 33280) rfl (by omega) (by omega) (by unfold scaleAt; omega)) rfl {s.o['staged']} hl")
        elif x.k == 'st':
            q, j = PUTREG[pc]; base = s.r[x.src[0]]
            s.emit(f"Go.put {P} (o := {bufo(q, j)}) (c := {j}) (C := C) (r := r) (own := o) {hm} (dAt (c := {re.search(r'disp [0-9]+ 32 ([0-9]+)', x.s).group(1)}) rfl (by omega) (by omega) {AT}) (by unfold bufAt smBytes; omega) rfl rfl rfl rfl hC1 hr1 {' '.join(s.two(d) for d in x.src[1:])} rfl")
        elif x.k == 'tcLd':
            q = [i for i, z in enumerate(Q) if z['ld'] == pc][0]
            s.emit(f"Go.tcld {P} {hm} (Nat.succ_pos _) ⟨rfl, by decide⟩ rfl (by rw [hp]; omega) (by omega) ⟨128 * (v % 4) + {32 * q}, by omega, by omega⟩ (fresh rfl) fun q1 hq =>", [], intro=' '); s.dm += 1
            s.out += ['  have hp1 : q1.ptr = p := (congrArg St.ptr hq).trans hp', '  have hr1 : o = true → r = q1.row := fun h => (hr h).trans (congrArg St.row hq).symm', '  have hC1 : q1.col = C := (congrArg St.col hq).trans hC']
            s.r = {**{d: A(f'(q1.sums {j})') for j, d in enumerate(x.dst)}, **s.r}; s.args = ' q1 hp1 hr1 hC1'; s.sel(LIVE[s.pc])
        elif x.k == 'tcWait': s.emit(f'Go.tcwait {P} {hm} (Nat.succ_pos _)'); s.dm += 1
        elif x.k == 'groupCommit': s.emit(f'Go.commitG {P} {hm}')
        elif x.k == 'asyncWait': s.emit(f'Go.waitRead {P} {hm}')
        elif x.k == 'cpBulk':
            q = [i for i, z in enumerate(Q) if z['st'] == pc][0]; xx = A(FC) + L(32 * q)
            s.emit(f"Go.store {P} (c := {q}) (x := {xx}) (y := {OWN}) (z := {SL}) {hm} (Nat.succ_pos _) (dA rfl (by omega) (by omega) (by decide) rfl) rfl rfl rfl rfl (by omega) (by omega) hsl (fun hr => by have := hR hr; omega) (by decide) (by omega) rfl rfl")
        else: raise Exception((pc, x.s))
L7 = '(hl : l < 128) '
def mk(pc, regs, **o): return W(pc, regs_at(pc, {**regs, **o.pop('more_regs', {})}), **o).start()
files = {}
def put(f, w, *a, **k): files.setdefault(f, []).append(w.theorem(*a, **k)); return w
HF = f'have hfr : {OWN} % 128 = 0 ∧ {OWN} < 4294967296 := own_row', f'have hfc : {FC} % 128 = 0 ∧ {FC} < 4294967296 := first_col'
XOR = 'obtain ⟨hx0, hx1, hx2, hx3⟩ := xors l'

# ---- the way in ----
OP = {10: L(262144), 11: A('(M k)'), 12: A('(N k)'), 14: L(128) + l, 16: L(4) + w4, 27: TOK, 28: f28, 30: WGT, 31: f31, 132: A('(l % 32)'), 193: A('(down2 k t.1 (fun _ => 0) 0)'), 240: A('(across2 k t.1 (fun _ => 0) 0)'), 212: CXL, 213: CYL, 241: L(0), 242: L(0), 300: A('(field k 1968 4)'), 318: L(1), 8: A('x8'), 9: A('x9')}
dec = lambda v: ('dec', v)
b1, b2 = A('(l / 2 % 2)'), A('(l / 4 % 2)')
ov = {915: 0, 918: 0, 1091: dec(L(0)), 1100: dec(l), 1101: dec((L(128) + l).mul(65536)), 1102: dec(w4.mul(2097152)), 1103: dec((L(128) + l).mul(32)), 1104: dec(a4.mul(64)), 1105: dec(b1.mul(2)), 1106: dec(b2.mul(4)), 1107: dec((L(128) + l).mul(4)), 1108: dec(a4.mul(8)), 1109: dec(a4.mul(72)),
      1110: dec(A('(l % 2)').mul(32) + A('(l / 8)').mul(256)), 1111: dec(l.mul(32) + a4.mul(8)), 1112: dec(O[934]), 1114: dec(w4.mul(32)), 1115: dec(l), 1118: (B9(0, False).__class__(0, {'((e1096 + l / 32 * 2097152) % 4294967296)': 1}), '((a_add ..).trans (by omega))'),
      1119: dec(A(f'((4294967296 - 2 * (l / 2 % 2)) % 4294967296)')), 1120: dec(A('((4294967298 - 4 * (l / 4 % 2)) % 4294967296)')), 1121: dec(A('((4294967296 - 4 * (l / 4 % 2)) % 4294967296)')), 1122: dec(l.mul(4)),
      1130: dec(A('((4294967296 - 32 * (l / 2 % 2)) % 4294967296)')), 1132: dec(A('((4294967296 - 64 * (l / 4 % 2)) % 4294967296)')), 1134: dec(A('((4294967328 - 64 * (l / 4 % 2)) % 4294967296)')),
      1131: (Adr(RK, O[952]), '(sBack (y := 32 * (l / 2 % 2)) (by omega) (by omega) rfl (by omega))'), 1133: (Adr(RK, O[954]), '(sBack (y := 64 * (l / 4 % 2)) (by omega) (by omega) rfl (by omega))'), 1135: (Adr(RK, O[956]), '(sWrap (by omega) (by omega) (by omega))')}
for k_ in (915, 918): ov.pop(k_)
ov.update({726: L(0), 825: L(0)} if 0 else {})
OP = {**OP, 23: A('(rk k t.1)')}; ov[727] = Ind('¬rk k t.1 = 0')
w = W(381, {q: OP[q] for q in sorted(OP) if q in LIVE[381]}, over=ov).start()
ov[726] = ov[825] = dec(L(1))
w.run(1139)
w.args = ' e1096'
put('StoringLines', w, 'sto_in', '{l x8 x9 : Nat} ' + L7, pre=['have hb : l / 2 % 4 = l / 2 % 2 + 2 * (l / 4 % 2) := by omega'], V='0', bind='∀ e1096, ', qe='{ q with ptr := e1096 }')
open(OUT + '/StoringLines.lean', 'w').write(HEAD % ('StoringBase', 'The storing warps, line by line: the way in', 'storing.py') + '\n'.join(files['StoringLines']) + TAIL)

# ---- the answer read, the square turned ----
ho = lambda tn: f"have ho : field k 1968 4 = {tn} := by rw [h.host.order]; simp [ht]"
for tn in (1, 0):
    for yes in (1, 0):
        X, Y = '(bits (a v) 0 32)', '(bits (a v) 32 16)'
        ov = {1216: (L(1 - tn), '(by rw [ho]; rfl)')}
        if yes: ov.update({1222: (A(f'({X} / 2)'), '(half (by omega))'), 1226: (A(f'({Y} / 2)'), '(half (by omega))'), 1223: (A(f'({X} / 2)'), '((a_shr_div (P := 1) (by decide)).trans (by omega))'), 1227: (A(f'({Y} / 2)'), '((a_shr_div (P := 1) (by decide)).trans (by omega))'),
            1229: (A(f'(ofInt 32 (({Y} / 2 : Nat) - ({X} / 2 : Nat) : Int))'), '(a_sub ..)'), 1231: (A(f'(ofInt 32 (({X} / 2 : Nat) - ({Y} / 2 : Nat) : Int))'), '(a_sub ..)'), 1230: (A(f'(2 * ({Y} / 2) + {X} % 2)'), '(turnd rfl (by omega))'), 1232: (A(f'(2 * ({X} / 2) + {Y} % 2)'), '(turnd rfl (by omega))')})
        w = mk(1139, HEADR, over=ov, ans=('v', '(v % 2)'), more=(bool(yes), 'hy'), yes='hy', ind=True, keep={971, 972, 973}).run(1233)
        put('StoringScales', w, f'sto_read{tn}{yes}', f"{{v l p : Nat}} {L7}(ht : {'' if tn else '¬'}turned k) (hy : {'' if yes else '¬'}more (a v) = true)", J='0',
            pre=[ho(tn), 'have hh := h.half', f'have hx1 : {X} < 4294967296 := bits_lt; have hx2 : {Y} < 65536 := bits_lt'])
# ---- the row's scale ----
def after(pc, regs, skip): return {q: v for q, v in regs_at(pc, {**regs, **{x: A('X') for x in skip}}).items() if q not in skip}
R0 = {q: v for q, v in sorted(VIS.items()) if q in (LIVE[1233] | {971, 972, 973}) - NEVER | {971, 972, 973} and q in {**HEADR, 970: 0, 971: 0, 972: 0, 973: 0}}
E1 = '(by omega)'
SG = {1236: (A(OWN), '((a_shl (P := 128) (by decide)).trans rfl)'), 1237: (A(FC), '((a_shl (P := 128) (by decide)).trans rfl)'), **{i: 'any' for i in (1238, 1239, 1240, 1241, 1243, 1244, 1245, 1246)}, 1242: (A(f'({OWN} + l)'), '(below (j := 7) (by omega) hl rfl (by omega))')}
anyv = lambda op, a: '⟨_, (gives_apply rfl).2 rfl⟩'
A58 = f'(eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1055 e1056 e1057 e1058 (by omega) hl) hL)'
TL = {27: 'h.scaleTop.1', 1058: '(add64_lt e1058)', 30: 'h.scaleTop.2', 1063: 'hu.2'}
for case in ('one', 'low', 'high'):
    each = case != 'one'; h1 = f"(h1 : field k 1288 1 = {int(each)}) "; lo = Ind(f'Low ({OWN} + l) (M k)', (case == 'low', 'hL')); nlo = Ind(f'¬Low ({OWN} + l) (M k)', (case != 'low', '(not_not_intro hL)' if case == 'low' else 'hL'))
    ov = {**SG, 1233: (L(int(each)), '(by rw [h1]; rfl)'), **{i: (nlo, '(geLow (by omega) (by omega))') if '.ge' in CODE[i].op else (lo, '(ltLow (by omega) (by omega))') for i in range(1250, 1355) if CODE[i].k == 'alu' and CODE[i].src == [1059, 11]}}
    w = W(1233, R0, over=ov, any=anyv, lt=TL, at={27: '(.inl (oneRow h1))', 1058: A58}, keep={971, 972, 973}, ind=False).start()
    while w.pc != 1355:
        w.step()
        if w.pc == 1252 and case == 'high': pass
        if w.since >= 24: w.sel(LIVE[w.pc] | w.o['keep'])
    w.sel((LIVE[1355] - NEVER) | w.o['keep'])
    e = {'one': 'e1248', 'low': 'e1354', 'high': None}[case]
    regs = dict(w.r); regs[1063] = A('u'); regs[1064] = A('r')
    S1 = 'q' if e is None else f'{{ q with row := {e} }}'
    w.cr = regs
    BD = f'∀ (q1 : St) (r u : Nat), q1.ptr = q.ptr → (isRow k t.1 a v l = true → r = q1.row) → (({FC} < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ({FC} + l)) % 2 ^ 64) ∧ u < 2 ^ 64) → '
    keepr, w.r = w.r, regs
    rr = str(keepr[1064])
    w.args = f" {S1} {rr} _ rfl {'(fun _ => rfl)' if e else '(fun h2 => absurd (of_decide_eq_true h2 h1) hL)'} ⟨scaleAddr e1060 e1061 e1062 e1063 (by omega) hl, add64_lt e1063⟩"
    w.r = regs
    put('StoringScales', w, f'sto_row_{case}', '{v l p dn dc sl : Nat} ' + L7 + h1 + ('' if case == 'one' else f"(hL : {'' if case == 'low' else '¬'}Low ({OWN} + l) (M k)) ") + f'(hR : Real k a v → {FC} < 2 ^ 31 ∧ {OWN} < 2 ^ 31)', bind=BD, qe='q1', pre=[HF[0], HF[1], 'have hz := h.sizes'])
    ROWR = regs = dict(sorted(regs.items()))
# ---- the columns' scales ----
for case in ('one', 'in', 'out'):
    each = case != 'one'; h1 = f"(h1 : field k 1304 1 = {int(each)}) "
    ALL = f'Low {OWN} (M k) ∧ Low2 l ((N k + (2 ^ 32 - {FC})) % 2 ^ 32)'
    ov = {1355: (L(int(each)), '(by rw [h1]; rfl)'), 1372: (L(int(not each)), '(by rw [h1]; rfl)'), 1360: (Ind(f'¬Low {OWN} (M k)'), '(leLow (by omega) (by omega))'), 1361: (A(f'((N k + (2 ^ 32 - {FC})) % 2 ^ 32)'), '((a_sub ..).trans (subWrap (by omega) (by omega)))'),
          1362: (Ind(f'¬Low2 l ((N k + (2 ^ 32 - {FC})) % 2 ^ 32)'), '(geLow2 hl (by omega))'), 1363: (Ind(f'¬({ALL})', (case == 'out', '(not_not_intro hL)' if case == 'in' else 'hL')), 'orNot'), 1374: (B9(0), '((a_add ..).trans (by omega))')}
    w = W(1355, ROWR, over=ov, lt=TL, at={30: '(.inl (oneCol h1))', 1063: '(eachCol h h1 (fun hr => (hR hr).1) hu.1 hL.2)'}, stage='.stage l ' + ('true' if case == 'in' else 'false'), staged='(fun _ => rfl)' if case == 'in' else 'nofun', keep={971, 972, 973}).start()
    while w.pc != 1415:
        w.step()
        if w.since >= 24: w.sel(LIVE[w.pc] | w.o['keep'])
    w.sel((LIVE[1415] - NEVER) | w.o['keep'])
    real = {j: str(w.r[q]) for q, j in [(1148 - j, j) for j in range(31)] + [(1106, 31)]}
    w.r = {**w.r, **cols('q1.col')}
    if case == 'one': S1 = '{ q with scale := e1357, col := fun _ => e1357 }'
    else:
        S1 = '{ q with scale := e1366, col := fun _ => e1366 }' if case == 'in' else 'q'
        for i in range(8): S1 = f"{{ {S1} with col := four ({S1}).col {i} {' '.join(f'c{1407 + i}{j}' for j in range(4))} }}" if 0 else S1
    w.args = ' _ ?_ ?_'; 
    t = w.theorem(f'sto_col_{case}', '{v l p dn dc sl r u : Nat} ' + L7 + h1 + ('' if case == 'one' else f"(hL : {'' if case == 'in' else '¬'}({ALL})) ") + f'(hR : Real k a v → {FC} < 2 ^ 31 ∧ {OWN} < 2 ^ 31) (hu : ({FC} < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ({FC} + l)) % 2 ^ 64) ∧ u < 2 ^ 64)', bind='∀ q1 : St, q1.ptr = q.ptr → q1.row = q.row → ', qe='q1', pre=[HF[0], HF[1], 'have hz := h.sizes'])
    files['StoringScales'].append(t.replace('  exact cont _ ?_ ?_\n', '  refine cont _ ?_ ?_ <;> rfl\n'))
    COLR = {q: v for q, v in w.r.items()}
open(OUT + '/StoringScales.lean', 'w').write(HEAD % ('StoringBase', 'The storing warps: the answer read, the scales loaded', 'storing.py') + '\n'.join(files['StoringScales']) + TAIL)

# ---- a quarter: the columns' scales, the sums loaded, scaled and stored, the copy ----
FR_ = f'(hR : Real k a v → {FC} < 2 ^ 31 ∧ {OWN} < 2 ^ 31) (hsl : slice k t.1 a v < 2 ^ 31)'
HPC = '(hw : wp t = 4 + l / 32) (hp : q.ptr = p) (hC : q.col = C)'
XB = ['have hld : lead (rk k t.1) < 4 := by unfold lead; omega', 'obtain ⟨hx0, hx1, hx2, hx3⟩ := xors l', 'have hb : l / 2 % 4 = l / 2 % 2 + 2 * (l / 4 % 2) := by omega']
K9 = {971, 972, 973}
gt = (Ind('31 < l'), '((a_gtu ..).trans (ind_congr (by omega)))')
def f31is(yes): return (Ind('field k 1304 1 = 0'), '((a_eq ..).trans (ind_congr (by have := h.host.each.2; omega)))')
ST = {**VIS, **cols('C')}
for qn, z in enumerate(Q):
    out = files.setdefault(f'Storing{qn}', [])
    over = {1858: Ind('v % 4 = 3'), 1859: Ind('v % 2 = 1'), 1860: (MORE, 'indEq1'), 1415: l, 1416: gt, 1532: gt, 1643: gt, 1754: gt, **{z2['b1'] - i: f31is(1) for z2 in Q for i in range(1, 6) if CODE[z2['b1'] - i].k == 'alu' and CODE[z2['b1'] - i].src == [31]}}
    for q2, z2 in enumerate(Q):
        if q2: over[z2['ld'] - 1] = (B9(q2), '((a_add ..).trans (by omega))')
    def go(pc, to, regs, keep=K9, **o):
        w = W(pc, {r_: regs[r_] for r_ in sorted((LIVE[pc] - NEVER) | keep)}, over=over, keep=keep, **o).start()
        while w.pc != to:
            w.step()
            if w.since >= 24: w.sel(LIVE[w.pc] | keep)
        w.sel((LIVE[to] - NEVER) | keep); return w
    BQ = '∀ q1 : St, q1.ptr = p → (o = true → r = q1.row) → q1.col = C → '
    VS = '{v l p dn dc sl r : Nat} {C : Nat → Nat} '
    if qn:
        for each in (0, 1):
            tr = (not each, 'hz')
            pred = CODE[z['c0']].g
            w = go(z['c0'], z['a0'], {**ST, pred: Ind('field k 1304 1 = 0', (not each, 'h1' if not each else 'h1'))})
            w.r = {**w.r, **cols('q1.col')}; w.args = ' _ ?_ ?_'
            t = w.theorem(f'sto_c{qn}{each}', VS + L7 + f"(h1 : {'¬' if each else ''}field k 1304 1 = 0) (hC : q.col = C)", bind='∀ q1 : St, q1.ptr = q.ptr → q1.row = q.row → ', qe='q1')
            out.append(t.replace('  exact cont _ ?_ ?_\n', '  subst hC\n  refine cont _ ?_ ?_ <;> rfl\n'))
    w = go(z['a0'], z['b0'], ST)
    out.append(w.theorem(f'sto_a{qn}', VS + '{o : Bool} ' + L7 + HPC + ' (hr : o = true → r = q.row)', bind=BQ, qe='q1', pre=XB))
    for yes in (1, 0):
        pred = CODE[z['b0']].g
        w = go(z['b0'], z['b1'], {**ST, pred: Ind('31 < l', (not yes, 'hl4'))})
        out.append(w.theorem(f'sto_b{qn}{yes}', VS + L7 + f"(hl4 : {'¬' if yes else ''}31 < l) " + FR_, pre=[HF[0], HF[1]]))
    if qn == 3:
        for yes in (1, 0):
            ov = {1865: A('((v + 1) / 2 % 2)'), 1866: A('((v + 1) % 2)'), 1870: A('((v + 1) / 4 % 2)'), 1871: A('((v + 1) % 4)')}; ST = {**ST, 1643: Ind('v % 4 = 3'), 1644: Ind('v % 2 = 1'), 1645: Ind('more (a v) = true', (bool(yes), 'hy'))}
            if yes: ov.update({1867: (A('(across2 k t.1 a (v + 1))'), '((a_add ..).trans hn.2.1)'), 1868: (A('(down2 k t.1 a (v + 1))'), '((a_add ..).trans hn.1)'), 1872: (A('(slice k t.1 a (v + 1))'), '((a_mov ..).trans hn.2.2)')})
            else: ov.update({1867: (A('((dc + cy k t.1 % 2) % 2 ^ 32)'), '(a_add ..)'), 1868: (A('((dn + cx k t.1 % 2) % 2 ^ 32)'), '(a_add ..)')})
            over = {**{i: z_ for i, z_ in over.items() if i != 1872}, **ov}
            to = 1139 if yes else 1874
            if yes: w = go(1864, to, ST, keep=set() if 0 else K9)
            else:
                w = W(1864, {r_: ST[r_] for r_ in sorted((LIVE[1864] - NEVER) | K9)}, over=over).start()
                while w.pc != 1875: w.step()
            w.r = {r_: x for r_, x in w.r.items() if r_ not in K9} if yes else w.r
            if yes: w.out.append(f"  refine Go.sel (b' := {w.regs()}) {'⟨' + 'rfl, ' * len(w.r) + 'trivial⟩'} ?_")
            kw = {} if yes else dict(tail=1, F='[]')
            out.append(w.theorem(f'sto_e{yes}', VS + f"(hy : {'' if yes else '¬'}more (a v) = true)" + (' (hn : (dn + cx k t.1 % 2) % 2 ^ 32 = down2 k t.1 a (v + 1) ∧ (dc + cy k t.1 % 2) % 2 ^ 32 = across2 k t.1 a (v + 1) ∧ sl = slice k t.1 a (v + 1))' if yes else ''), **kw))
    open(OUT + f'/Storing{qn}.lean', 'w').write(HEAD % ('StoringBase', f'The storing warps, line by line: quarter {qn} of a square', 'storing.py') + '\n'.join(out) + TAIL)

# ---- joined ----
def nice(d): return '[' + ', '.join(f'({a_}, {v_})' for a_, v_ in d.items()) + ']'
def at(pc, regs, keep=K9): return nice({r_: regs[r_] for r_ in sorted((LIVE[pc] - NEVER) | keep)})
SV = {**VIS, **cols('C'), 1643: Ind('v % 4 = 3'), 1644: Ind('v % 2 = 1'), 1645: MORE}
AB = [('sHead', 1139, HEADR, set()), ('sRead', 1233, None, None), ('sRow', 1355, None, None), ('sA0', 1415, None, None)]
J = []
def ab(nm, body): J.append(f'abbrev {nm} {{k : KLaunch}} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=\n  {body}\n')
ab('sHead', at(1139, HEADR, set())); ab('sRead', nice(R0)); ab('sRow', nice(ROWR)); ab('sA0', at(1415, SV))
for qn, z in enumerate(Q):
    if qn: ab(f'sC{qn}', at(z['c0'], SV)); ab(f'sA{qn}', at(z['a0'], SV))
    ab(f'sB{qn}', at(z['b0'], SV))
ab('sEnd', at(1864, SV))
ARG = 't a v l p dn dc sl r u'
CTX = f'{{v l p dn dc sl r u : Nat}} (hl : l < 128) (hw : wp t = 4 + l / 32) (hR : Real k a v → {FC} < 2 ^ 31 ∧ {OWN} < 2 ^ 31) (hsl : slice k t.1 a v < 2 ^ 31)'
OQ = 'isRow k t.1 a v l = true'
WL = '(4 + l / 32) (l % 32)'
for qn, z in enumerate(Q):
    nxt = f"{Q[qn + 1]['c0']}" if qn < 3 else '1864'; nr = f'sC{qn + 1}' if qn < 3 else 'sEnd'; k_ = 3 if qn == 3 else 2
    hdr = f"""theorem quarter{qn} (h : Setup k d) {CTX}
    (cont : ∀ q1 : St, q1.ptr = p → ({OQ} → r = q1.row) → Go k d t a n {nxt} (m + {k_ + 1}) 2 q1 ({nr} {ARG} q1.col) F) : ∀ q1 : St, q1.ptr = p → ({OQ} → r = q1.row) →
"""
    sc = f"scaled k t.1 {WL} a v {qn} m {z['ld']} {z['put']} {z['b0'] - 1} ++ (copied k t.1 (4 + l / 32) a v {qn} (m + {k_}) {z['st']} {z['b1'] - 1} ++ F)"
    tail = f"""  have e1 : 32 * (l / 32) + l % 32 = l := by omega
  have e2 : 4 + l / 32 - 4 = l / 32 := by omega
  have tail : ∀ q1 : St, q1.ptr = p → ({OQ} → r = q1.row) → Go k d t a (n + 14) {z['b0']} (m + {k_}) 2 q1 (sB{qn} {ARG} q1.col) (copied k t.1 (4 + l / 32) a v {qn} (m + {k_}) {z['st']} {z['b1'] - 1} ++ F) := fun q1 hp hr => by
    by_cases hl4 : 31 < l
    · simp only [copied, show ¬4 + l / 32 = 4 by omega, ite_false]
      exact (sto_b{qn}0 (C := q1.col) (r := r) h hl hl4 hR hsl (cont q1 hp hr)).mono (by omega)
    · simp only [copied, show 4 + l / 32 = 4 by omega, ite_true]
      exact (sto_b{qn}1 (C := q1.col) (r := r) h hl hl4 hR hsl (cont q1 hp hr)).mono (by omega)
"""
    mid = f"""fun q1 hp hr => by
    simp only [scaled, e1, e2, eq_self, {', '.join(f'show ¬({qn} : Nat) = {i} by decide' for i in (0, 3) if i != qn)}, ite_true, ite_false]
    refine Go.mono (n := n + 14 + {[99, 92, 92, 98][qn]}) ?_ (by omega)
    exact sto_a{qn} h hl hw hp rfl hr fun q2 hp2 hr2 hC2 => by {'rw [← hC2]; ' if qn < 3 else ''}exact tail q2 hp2 hr2
"""
    if qn == 0:
        J.append(hdr + f"      Go k d t a (n + 113) 1415 m 2 q1 (sA0 {ARG} q1.col) ({sc}) := by\n{tail}  exact {mid}")
    else:
        J.append(hdr + f"      Go k d t a (n + 121) {z['c0']} m 2 q1 (sC{qn} {ARG} q1.col) (scales k v {qn} m {z['cl']} ++ ({sc})) := by\n{tail}  have mid : ∀ q1 : St, q1.ptr = p → ({OQ} → r = q1.row) → Go k d t a (n + 112) {z['a0']} m 2 q1 (sA{qn} {ARG} q1.col) ({sc}) := {mid}"
          + f"""  intro q1 hp hr
  unfold scales
  by_cases h1 : field k 1304 1 = 0
  · rw [ite_eq_right (show ¬field k 1304 1 = 1 by omega)]
    exact (sto_c{qn}0 (n := n + 112) h hl h1 rfl fun q2 hp2 hr2 => mid q2 (hp2.trans hp) fun h => (hr h).trans hr2.symm).mono (by omega)
  · rw [ite_eq_left (show field k 1304 1 = 1 by have := h.host.each.2; omega)]
    exact (sto_c{qn}1 (n := n + 112) h hl h1 rfl fun q2 hp2 hr2 => mid q2 (hp2.trans hp) fun h => (hr h).trans hr2.symm).mono (by omega)
""")
J.append(f"""/-- The scales. -/
theorem rowJoin (h : Setup k d) {CTX}
    (cont : ∀ (q1 : St) (r u : Nat), q1.ptr = q.ptr → ({OQ} → r = q1.row) → (({FC} < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ({FC} + l)) % 2 ^ 64) ∧ u < 2 ^ 64) → Go k d t a n 1355 m 2 q1 (sRow {ARG} C) F) :
    Go k d t a (n + 120) 1233 m 2 q (sRead {ARG} C) (scaleRow k t.1 {WL} a v m ++ F) := by
  have e1 : 32 * (4 + l / 32 - 4) + l % 32 = l := by omega
  simp only [scaleRow, e1]
  by_cases h1 : field k 1288 1 = 0
  · rw [ite_eq_right (show ¬field k 1288 1 = 1 by omega)]
    exact (sto_row_one h hl h1 hR cont).mono (by omega)
  · have h1 : field k 1288 1 = 1 := by have := h.host.each.1; omega
    rw [ite_eq_left h1]
    by_cases hL : Low (ownRow k t.1 a v + l) (M k)
    · rw [ite_eq_left hL]; exact (sto_row_low h hl h1 hL hR cont).mono (by omega)
    · rw [ite_eq_right hL]; exact (sto_row_high h hl h1 hL hR cont).mono (by omega)
theorem colJoin (h : Setup k d) {CTX} (hu : ({FC} < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ({FC} + l)) % 2 ^ 64) ∧ u < 2 ^ 64)
    (cont : ∀ q1 : St, q1.ptr = q.ptr → q1.row = q.row → Go k d t a n 1415 (if field k 1304 1 = 1 then m + 1 else m) 2 q1 (sA0 {ARG} q1.col) F) :
    Go k d t a (n + 59) 1355 m 2 q (sRow {ARG} C) (scaleCol k t.1 {WL} a v m ++ (scales k v 0 (if field k 1304 1 = 1 then m + 1 else m) 1407 ++ F)) := by
  have e1 : 32 * (4 + l / 32 - 4) + l % 32 = l := by omega
  simp only [scaleCol, scales, e1]
  by_cases h1 : field k 1304 1 = 0
  · have h2 : ¬field k 1304 1 = 1 := by omega
    simp only [h2, ite_false] at cont ⊢
    exact (sto_col_one h hl h1 hR hu cont).mono (by omega)
  · have h1 : field k 1304 1 = 1 := by have := h.host.each.2; omega
    rw [ite_eq_left h1] at cont
    simp only [h1, ite_true]
    by_cases hL : Low {OWN} (M k) ∧ Low2 l ((N k + (2 ^ 32 - {FC})) % 2 ^ 32)
    · rw [ite_eq_left hL]; exact (sto_col_in h hl h1 hL hR hu cont).mono (by omega)
    · rw [ite_eq_right hL]; exact (sto_col_out h hl h1 hL hR hu cont).mono (by omega)
/-- The answer, and what it makes of the next square. -/
theorem readJoin (h : Setup k d) {CTX}
    (cont : ∀ dn dc sl : Nat, (more (a v) = true → (dn + cx k t.1 % 2) % 2 ^ 32 = down2 k t.1 a (v + 1) ∧ (dc + cy k t.1 % 2) % 2 ^ 32 = across2 k t.1 a (v + 1) ∧ sl = slice k t.1 a (v + 1)) → Go k d t a n 1233 m 2 q (sRead {ARG} C) F) :
    Go k d t a (n + 42) 1139 m 2 q (sHead {ARG} C) (reading v 0 m ![1144, 1147, 1156, 1157, 1161] ++ F) := by
  by_cases ht : turned k <;> by_cases hy : more (a v) = true
  · refine Go.mono (n := n + 42) (sto_read11 h hl ht hy (cont _ _ _ ?_)) (by omega)
    exact fun _ => ⟨by simp only [down2, corner, ht, ite_true], by simp only [across2, corner, ht, ite_true], rfl⟩
  · exact (sto_read10 h hl ht hy (cont _ _ _ fun e => absurd e hy)).mono (by omega)
  · refine Go.mono (n := n + 27) (sto_read01 h hl ht hy (cont _ _ _ ?_)) (by omega)
    exact fun _ => ⟨by simp only [down2, corner, ht, ite_false], by simp only [across2, corner, ht, ite_false], rfl⟩
  · exact (sto_read00 h hl ht hy (cont _ _ _ fun e => absurd e hy)).mono (by omega)
""")
open(OUT + '/StoringJoin.lean', 'w').write(HEAD % ('StoringScales\nimport Kernels.Gemm.StoringLines\nimport Kernels.Gemm.Storing0\nimport Kernels.Gemm.Storing1\nimport Kernels.Gemm.Storing2\nimport Kernels.Gemm.Storing3', 'The storing warps: the parts of a square joined', 'storing.py') + 'variable {C : Nat → Nat}\n\n' + '\n'.join(J) + TAIL)
