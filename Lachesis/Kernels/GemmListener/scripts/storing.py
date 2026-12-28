"""The warps that store: a square's answer, its scales, and its four quarters."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
l = A('l'); a4 = A('(l / 2 % 4)'); a1 = A('(l / 2 % 2)'); w4 = A('(l / 32)'); P32 = 2 ** 32
CXL, CYL = A('(cx k t.1 % 2)'), A('(cy k t.1 % 2)')
PG = 4398046511104 + 262144
RD = A('(rk k t.1)')
O = {936: l.mul(64) + a4.mul(16), 954: A('(64 * l + 16 * (l / 2 % 4) - 32 * (l / 2 % 2))'), 956: A('(64 * l + 16 * (l / 2 % 4) - 64 * (l / 4 % 2))'), 958: A('(64 * l + 16 * (l / 2 % 4) + 32 - 32 * (l / 2 % 2) - 64 * (l / 4 % 2))')}
TOK, WGT = A('(Arr.tokenScale.addr k)'), A('(Arr.weightScale.addr k)'); f28, f31 = A('(field k 1288 1)'), A('(field k 1304 1)')
B9 = lambda q, v=True: A(f"((p + l / 32 * 2097152{' + 128 * (v % 4)' if v else ''}{f' + {32 * q}' if q else ''}) % 4294967296)")
FIX = {10: L(262144), 11: A('(M k)'), 12: A('(N k)'), 27: TOK, 28: f28, 30: WGT, 31: f31, 197: CXL, 198: CYL, 222: L(0), 281: A('(field k 1968 4)'), 936: Adr(RK, O[936]), 939: l, 940: l, 941: B9(0, False), 946: Adr(RK, l.mul(4)),
       951: L(PG + 1664), 954: Adr(RK, O[954]), 956: Adr(RK, O[956]), 958: Adr(RK, O[958])}
OWN = '(ownRow k t.1 a v)'; FC = '(firstCol k t.1 a v)'; SL = A('(slice k t.1 a v)')
def loop(v): return {952: A(f'({v} % 4)'), 959: A(f'({v} / 4 % 2)'), 960: A(f'({v} % 2)'), 961: A(f'({v} / 2 % 2)'), 224: A(f'(down2 k t.1 a {v})'), 220: A(f'(across2 k t.1 a {v})'), 221: A(f'(slice k t.1 a {v})')}
HEADR = {**FIX, **loop('v')}
MORE = Ind('more (a v) = true')
VIS = {**HEADR, 972: MORE, 973: A('dn'), 974: A('dc'), 975: A('sl'), 1054: A('(v % 2)') + L(1), 1055: A(OWN), 1056: A(FC), 1157: l, 1125: B9(0), 1120: Adr(RK, A('(v % 4)').mul(8)), 1121: Adr(RK, A('(v % 4)').mul(8) + L(240)), 1158: Ind('31 < l'), 1280: Ind('31 < l'), 1402: Ind('31 < l'), 1524: Ind('31 < l'), 1561: A('(v % 4)') + L(1), 1066: A('r'),
       1277: Ind('field k 1304 1 = 0'), 1399: Ind('field k 1304 1 = 0'), 1521: Ind('field k 1304 1 = 0')}
def cols(f): return {**{1156 - j: A(f'({f} {j})') for j in range(31)}, 1108: A(f'({f} 31)')}
# lines and stages of each quarter
Q = [dict(c0=1411, cl=1412, a0=1420, ld=1425, put=1506, b0=1514, st=1517, b1=1524), dict(c0=1524, cl=1525, a0=1533, ld=1535, put=1616, b0=1624, st=1628, b1=1635), dict(c0=1635, cl=1636, a0=1644, ld=1646, put=1727, b0=1735, st=1739, b1=1746), dict(c0=1746, cl=1747, a0=1755, ld=1757, put=1844, b0=1852, st=1856, b1=1865)]
AT = "(by unfold bufAt; omega)"
def bufo(q, j): return f'bufAt {q} + (64 * l + 16 * (l / 2 % 4 ^^^ {j}))'
TWO = {}
ACT = {1143: '.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta', 1146: '.answer (v % 2) v', 1155: '.fence (.proxy (.sp .shared))', 1156: '.fence (.restricted (.sharedCta true))', 1160: '.arrive 0 (backAt (v % 2)) 0 .relaxed .cluster',
       1094: '.barSync 6 160', 1095: '.ptr', 1247: '.row 0', 1353: f'.row ({OWN} + l)', 1356: '.colOne 0', 1365: f'.colOne ({FC} + l)', 1369: '.barSync 1 128', 1376: '.query (tfullAt (v % 4)) (odd (v / 4 + 1)) .cta', 1423: '.wait (tfullAt (v % 4)) (odd (v / 4 + 1)) .acquire .cta', 1424: '.fence .tcAfter',
       1758: '.tcwait', 1759: '.fence .tcBefore', 1762: '.arrive (lead (rk k t.1)) (temptyAt (v % 4)) 0 .relaxed .cluster'}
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
        if pc not in ACT and not (x.k == 'st' and pc == 1366): return super().step()
        if pc == 1366: s.entry(s.o['stage'])
        else: s.entry(ACT[pc])
        if x.k in ('waitLoop', 'test', 'fence', 'arrive') or pc in (1146, 1095): return super().step()
        s.pc += 1
        if x.k == 'ld' and 'Space.global' in x.s:
            s.emit(f"Go.{'row' if x.dst[0] == 1066 else 'colOne'} {P} {hm} (dV rfl {s.o['lt'][x.src[0]]} rfl) {s.o['at'][x.src[0]]} fun e{pc} =>", [(x.dst[0], A(f'e{pc}'))], intro=' ')
        elif x.k == 'ld':
            c = int(ACT[pc].split()[1]); ds = x.dst; o = int(re.search(r'Src.shared (\d+)', x.s).group(1)); es = [f'c{pc}{j}' for j in range(4)]
            s.emit(f"Go.cols4 {P} (c := {c}) (i' := {c % 8}) {hm} (scaleOpd rfl) (by decide) rfl fun {' '.join(es)} =>", list(zip(ds, map(A, es))), intro=' ')
        elif x.k == 'bar':
            i, c = [s.r[b].c for b in x.src]; s.emit(f'Go.barSync {P} (id := {i}) (c := {c}) {hm} rfl rfl rfl (by decide)'); s.n += 1; s.dm += 1
        elif pc == 1366: s.emit(f"Go.stage {P} (c := l) (e := {s.r[1114]}) {hm} (dAt (c := 33280) rfl (by omega) (by omega) (by unfold scaleAt; omega)) rfl {s.o['staged']} hl")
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
OP = {10: L(262144), 11: A('(M k)'), 12: A('(N k)'), 14: L(128) + l, 16: L(4) + w4, 27: TOK, 28: f28, 30: WGT, 31: f31, 133: A('(l % 32)'), 224: A('(down2 k t.1 (fun _ => 0) 0)'), 220: A('(across2 k t.1 (fun _ => 0) 0)'), 197: CXL, 198: CYL, 221: L(0), 222: L(0), 281: A('(field k 1968 4)'), 299: L(1), 8: A('x8'), 9: A('x9')}
dec = lambda v: ('dec', v)
b1, b2 = A('(l / 2 % 2)'), A('(l / 4 % 2)')
ov = {910: 0, 919: 0, 1090: dec(L(0)), 1099: dec(l), 1100: dec((L(128) + l).mul(65536)), 1101: dec(w4.mul(2097152)), 1102: dec((L(128) + l).mul(32)), 1103: dec(a4.mul(64)), 1104: dec(b1.mul(2)), 1105: dec(b2.mul(4)), 1106: dec((L(128) + l).mul(4)), 1107: dec(a4.mul(8)), 1108: dec(a4.mul(72)),
      1109: dec(A('(l % 2)').mul(32) + A('(l / 8)').mul(256)), 1110: dec(l.mul(32) + a4.mul(8)), 1111: dec(O[936]), 1113: dec(w4.mul(32)), 1114: dec(l), 1117: (B9(0, False).__class__(0, {'((e1095 + l / 32 * 2097152) % 4294967296)': 1}), '((a_add ..).trans (by omega))'),
      1118: dec(A(f'((4294967296 - 2 * (l / 2 % 2)) % 4294967296)')), 1119: dec(A('((4294967298 - 4 * (l / 4 % 2)) % 4294967296)')), 1120: dec(A('((4294967296 - 4 * (l / 4 % 2)) % 4294967296)')), 1121: dec(l.mul(4)),
      1129: dec(A('((4294967296 - 32 * (l / 2 % 2)) % 4294967296)')), 1131: dec(A('((4294967296 - 64 * (l / 4 % 2)) % 4294967296)')), 1133: dec(A('((4294967328 - 64 * (l / 4 % 2)) % 4294967296)')),
      1130: (Adr(RK, O[954]), '(sBack (y := 32 * (l / 2 % 2)) (by omega) (by omega) rfl (by omega))'), 1132: (Adr(RK, O[956]), '(sBack (y := 64 * (l / 4 % 2)) (by omega) (by omega) rfl (by omega))'), 1134: (Adr(RK, O[958]), '(sWrap (by omega) (by omega) (by omega))')}
for k_ in (910, 919): ov.pop(k_)
ov.update({714: L(0), 813: L(0)} if 0 else {})
OP = {**OP, 23: A('(rk k t.1)')}; ov[715] = Ind('¬rk k t.1 = 0')
w = W(363, {q: OP[q] for q in sorted(OP) if q in LIVE[363]}, over=ov).start()
ov[714] = ov[813] = dec(L(1))
w.run(1138)
w.args = ' e1095'
put('StoringLines', w, 'sto_in', '{l x8 x9 : Nat} ' + L7, pre=['have hb : l / 2 % 4 = l / 2 % 2 + 2 * (l / 4 % 2) := by omega'], V='0', bind='∀ e1095, ', qe='{ q with ptr := e1095 }')
open(OUT + '/StoringLines.lean', 'w').write(HEAD % ('StoringBase', 'The storing warps, line by line: the way in', 'storing.py') + '\n'.join(files['StoringLines']) + TAIL)

# ---- the answer read, the square turned ----
ho = lambda tn: f"have ho : field k 1968 4 = {tn} := by rw [h.host.order]; simp [ht]"
for tn in (1, 0):
    for yes in (1, 0):
        X, Y = '(bits (a v) 0 32)', '(bits (a v) 32 16)'
        ov = {1215: (L(1 - tn), '(by rw [ho]; rfl)')}
        if yes: ov.update({1221: (A(f'({X} / 2)'), '(half (by omega))'), 1225: (A(f'({Y} / 2)'), '(half (by omega))'), 1222: (A(f'({X} / 2)'), '((a_shr_div (P := 1) (by decide)).trans (by omega))'), 1226: (A(f'({Y} / 2)'), '((a_shr_div (P := 1) (by decide)).trans (by omega))'),
            1228: (A(f'(ofInt 32 (({Y} / 2 : Nat) - ({X} / 2 : Nat) : Int))'), '(a_sub ..)'), 1230: (A(f'(ofInt 32 (({X} / 2 : Nat) - ({Y} / 2 : Nat) : Int))'), '(a_sub ..)'), 1229: (A(f'(2 * ({Y} / 2) + {X} % 2)'), '(turnd rfl (by omega))'), 1231: (A(f'(2 * ({X} / 2) + {Y} % 2)'), '(turnd rfl (by omega))')})
        w = mk(1138, HEADR, over=ov, ans=('v', '(v % 2)'), more=(bool(yes), 'hy'), yes='hy', ind=True, keep={973, 974, 975}).run(1232)
        put('StoringScales', w, f'sto_read{tn}{yes}', f"{{v l p : Nat}} {L7}(ht : {'' if tn else '¬'}turned k) (hy : {'' if yes else '¬'}more (a v) = true)", J='0',
            pre=[ho(tn), 'have hh := h.half', f'have hx1 : {X} < 4294967296 := bits_lt; have hx2 : {Y} < 65536 := bits_lt'])
# ---- the row's scale ----
def after(pc, regs, skip): return {q: v for q, v in regs_at(pc, {**regs, **{x: A('X') for x in skip}}).items() if q not in skip}
R0 = {q: v for q, v in sorted(VIS.items()) if q in (LIVE[1232] | {973, 974, 975}) - NEVER | {973, 974, 975} and q in {**HEADR, 972: 0, 973: 0, 974: 0, 975: 0}}
E1 = '(by omega)'
SG = {1235: (A(OWN), '((a_shl (P := 128) (by decide)).trans rfl)'), 1236: (A(FC), '((a_shl (P := 128) (by decide)).trans rfl)'), **{i: 'any' for i in (1237, 1238, 1239, 1240, 1242, 1243, 1244, 1245)}, 1241: (A(f'({OWN} + l)'), '(below (j := 7) (by omega) hl rfl (by omega))')}
anyv = lambda op, a: '⟨_, (gives_apply rfl).2 rfl⟩'
A58 = f'(eachRow h h1 (fun hr => (hR hr).2) hl (scaleAddr e1057 e1058 e1059 e1060 (by omega) hl) hL)'
TL = {27: 'h.scaleTop.1', 1060: '(add64_lt e1060)', 30: 'h.scaleTop.2', 1065: 'hu.2'}
for case in ('one', 'low', 'high'):
    each = case != 'one'; h1 = f"(h1 : field k 1288 1 = {int(each)}) "; lo = Ind(f'Low ({OWN} + l) (M k)', (case == 'low', 'hL')); nlo = Ind(f'¬Low ({OWN} + l) (M k)', (case != 'low', '(not_not_intro hL)' if case == 'low' else 'hL'))
    ov = {**SG, 1232: (L(int(each)), '(by rw [h1]; rfl)'), **{i: (nlo, '(geLow (by omega) (by omega))') if '.ge' in CODE[i].op else (lo, '(ltLow (by omega) (by omega))') for i in range(1249, 1354) if CODE[i].k == 'alu' and CODE[i].src == [1061, 11]}}
    w = W(1232, R0, over=ov, any=anyv, lt=TL, at={27: '(.inl (oneRow h1))', 1060: A58}, keep={973, 974, 975}, ind=False).start()
    while w.pc != 1354:
        w.step()
        if w.pc == 1251 and case == 'high': pass
        if w.since >= 24: w.sel(LIVE[w.pc] | w.o['keep'])
    w.sel((LIVE[1354] - NEVER) | w.o['keep'])
    e = {'one': 'e1247', 'low': 'e1353', 'high': None}[case]
    regs = dict(w.r); regs[1065] = A('u'); regs[1066] = A('r')
    S1 = 'q' if e is None else f'{{ q with row := {e} }}'
    w.cr = regs
    BD = f'∀ (q1 : St) (r u : Nat), q1.ptr = q.ptr → (isRow k t.1 a v l = true → r = q1.row) → (({FC} < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ({FC} + l)) % 2 ^ 64) ∧ u < 2 ^ 64) → '
    keepr, w.r = w.r, regs
    rr = str(keepr[1066])
    w.args = f" {S1} {rr} _ rfl {'(fun _ => rfl)' if e else '(fun h2 => absurd (of_decide_eq_true h2 h1) hL)'} ⟨scaleAddr e1062 e1063 e1064 e1065 (by omega) hl, add64_lt e1065⟩"
    w.r = regs
    put('StoringScales', w, f'sto_row_{case}', '{v l p dn dc sl : Nat} ' + L7 + h1 + ('' if case == 'one' else f"(hL : {'' if case == 'low' else '¬'}Low ({OWN} + l) (M k)) ") + f'(hR : Real k a v → {FC} < 2 ^ 31 ∧ {OWN} < 2 ^ 31)', bind=BD, qe='q1', pre=[HF[0], HF[1], 'have hz := h.sizes'])
    ROWR = regs = dict(sorted(regs.items()))
# ---- the columns' scales ----
for case in ('one', 'in', 'out'):
    each = case != 'one'; h1 = f"(h1 : field k 1304 1 = {int(each)}) "
    ALL = f'Low {OWN} (M k) ∧ Low2 l ((N k + (2 ^ 32 - {FC})) % 2 ^ 32)'
    ov = {1354: (L(int(each)), '(by rw [h1]; rfl)'), 1371: (L(int(not each)), '(by rw [h1]; rfl)'), 1359: (Ind(f'¬Low {OWN} (M k)'), '(leLow (by omega) (by omega))'), 1360: (A(f'((N k + (2 ^ 32 - {FC})) % 2 ^ 32)'), '((a_sub ..).trans (subWrap (by omega) (by omega)))'),
          1361: (Ind(f'¬Low2 l ((N k + (2 ^ 32 - {FC})) % 2 ^ 32)'), '(geLow2 hl (by omega))'), 1362: (Ind(f'¬({ALL})', (case == 'out', '(not_not_intro hL)' if case == 'in' else 'hL')), 'orNot'), 1379: (B9(0), '((a_add ..).trans (by omega))')}
    w = W(1354, ROWR, over=ov, lt=TL, at={30: '(.inl (oneCol h1))', 1065: '(eachCol h h1 (fun hr => (hR hr).1) hu.1 hL.2)'}, stage='.stage l ' + ('true' if case == 'in' else 'false'), staged='(fun _ => rfl)' if case == 'in' else 'nofun', keep={973, 974, 975}).start()
    while w.pc != 1420:
        w.step()
        if w.since >= 24: w.sel(LIVE[w.pc] | w.o['keep'])
    w.sel((LIVE[1420] - NEVER) | w.o['keep'])
    real = {j: str(w.r[q]) for q, j in [(1156 - j, j) for j in range(31)] + [(1108, 31)]}
    w.r = {**w.r, **cols('q1.col')}
    if case == 'one': S1 = '{ q with scale := e1353, col := fun _ => e1353 }'
    else:
        S1 = '{ q with scale := e1362, col := fun _ => e1362 }' if case == 'in' else 'q'
        for i in range(8): S1 = f"{{ {S1} with col := four ({S1}).col {i} {' '.join(f'c{1412 + i}{j}' for j in range(4))} }}" if 0 else S1
    w.args = ' _ ?_ ?_'; 
    t = w.theorem(f'sto_col_{case}', '{v l p dn dc sl r u : Nat} ' + L7 + h1 + ('' if case == 'one' else f"(hL : {'' if case == 'in' else '¬'}({ALL})) ") + f'(hR : Real k a v → {FC} < 2 ^ 31 ∧ {OWN} < 2 ^ 31) (hu : ({FC} < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ({FC} + l)) % 2 ^ 64) ∧ u < 2 ^ 64)', bind='∀ q1 : St, q1.ptr = q.ptr → q1.row = q.row → ', qe='q1', pre=[HF[0], HF[1], 'have hz := h.sizes'])
    files['StoringScales'].append(t.replace('  exact cont _ ?_ ?_\n', '  refine cont _ ?_ ?_ <;> rfl\n'))
    COLR = {q: v for q, v in w.r.items()}
open(OUT + '/StoringScales.lean', 'w').write(HEAD % ('StoringBase', 'The storing warps: the answer read, the scales loaded', 'storing.py') + '\n'.join(files['StoringScales']) + TAIL)

# ---- a quarter: the columns' scales, the sums loaded, scaled and stored, the copy ----
FR_ = f'(hR : Real k a v → {FC} < 2 ^ 31 ∧ {OWN} < 2 ^ 31) (hsl : slice k t.1 a v < 2 ^ 31)'
HPC = '(hw : wp t = 4 + l / 32) (hp : q.ptr = p) (hC : q.col = C)'
XB = ['have hld : lead (rk k t.1) < 4 := by unfold lead; omega', 'obtain ⟨hx0, hx1, hx2, hx3⟩ := xors l', 'have hb : l / 2 % 4 = l / 2 % 2 + 2 * (l / 4 % 2) := by omega']
K9 = {973, 974, 975}
gt = (Ind('31 < l'), '((a_gtu ..).trans (ind_congr (by omega)))')
def f31is(yes): return (Ind('field k 1304 1 = 0'), '((a_eq ..).trans (ind_congr (by have := h.host.each.2; omega)))')
ST = {**VIS, **cols('C')}
for qn, z in enumerate(Q):
    out = files.setdefault(f'Storing{qn}', [])
    over = {1859: Ind('v % 4 = 3'), 1860: Ind('v % 2 = 1'), 1861: (MORE, 'indEq1'), 1420: l, 1421: gt, 1533: gt, 1644: gt, 1755: gt, **{z2['b1'] - i: f31is(1) for z2 in Q for i in range(1, 6) if CODE[z2['b1'] - i].k == 'alu' and CODE[z2['b1'] - i].src == [31]}}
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
            ov = {1866: A('((v + 1) / 2 % 2)'), 1867: A('((v + 1) % 2)'), 1871: A('((v + 1) / 4 % 2)'), 1872: A('((v + 1) % 4)')}; ST = {**ST, 1647: Ind('v % 4 = 3'), 1648: Ind('v % 2 = 1'), 1649: Ind('more (a v) = true', (bool(yes), 'hy'))}
            if yes: ov.update({1868: (A('(across2 k t.1 a (v + 1))'), '((a_add ..).trans hn.2.1)'), 1869: (A('(down2 k t.1 a (v + 1))'), '((a_add ..).trans hn.1)'), 1873: (A('(slice k t.1 a (v + 1))'), '((a_mov ..).trans hn.2.2)')})
            else: ov.update({1868: (A('((dc + cy k t.1 % 2) % 2 ^ 32)'), '(a_add ..)'), 1869: (A('((dn + cx k t.1 % 2) % 2 ^ 32)'), '(a_add ..)')})
            over = {**{i: z_ for i, z_ in over.items() if i != 1873}, **ov}
            to = 1138 if yes else 1956
            if yes: w = go(1865, to, ST, keep=set() if 0 else K9)
            else:
                w = W(1865, {r_: ST[r_] for r_ in sorted((LIVE[1865] - NEVER) | K9)}, over=over).start()
                while w.pc != 1957: w.step()
            w.r = {r_: x for r_, x in w.r.items() if r_ not in K9} if yes else w.r
            if yes: w.out.append(f"  refine Go.sel (b' := {w.regs()}) {'⟨' + 'rfl, ' * len(w.r) + 'trivial⟩'} ?_")
            kw = {} if yes else dict(tail=1, F='[]')
            out.append(w.theorem(f'sto_e{yes}', VS + f"(hy : {'' if yes else '¬'}more (a v) = true)" + (' (hn : (dn + cx k t.1 % 2) % 2 ^ 32 = down2 k t.1 a (v + 1) ∧ (dc + cy k t.1 % 2) % 2 ^ 32 = across2 k t.1 a (v + 1) ∧ sl = slice k t.1 a (v + 1))' if yes else ''), **kw))
    open(OUT + f'/Storing{qn}.lean', 'w').write(HEAD % ('StoringBase', f'The storing warps, line by line: quarter {qn} of a square', 'storing.py') + '\n'.join(out) + TAIL)

# ---- joined ----
def nice(d): return '[' + ', '.join(f'({a_}, {v_})' for a_, v_ in d.items()) + ']'
def at(pc, regs, keep=K9): return nice({r_: regs[r_] for r_ in sorted((LIVE[pc] - NEVER) | keep)})
SV = {**VIS, **cols('C'), 1647: Ind('v % 4 = 3'), 1648: Ind('v % 2 = 1'), 1649: MORE}
AB = [('sHead', 1138, HEADR, set()), ('sRead', 1232, None, None), ('sRow', 1354, None, None), ('sA0', 1420, None, None)]
J = []
def ab(nm, body): J.append(f'abbrev {nm} {{k : KLaunch}} (t : Thread k) (a : Nat → Nat) (v l p dn dc sl r u : Nat) (C : Nat → Nat) : Regs :=\n  {body}\n')
ab('sHead', at(1138, HEADR, set())); ab('sRead', nice(R0)); ab('sRow', nice(ROWR)); ab('sA0', at(1420, SV))
for qn, z in enumerate(Q):
    if qn: ab(f'sC{qn}', at(z['c0'], SV)); ab(f'sA{qn}', at(z['a0'], SV))
    ab(f'sB{qn}', at(z['b0'], SV))
ab('sEnd', at(1865, SV))
ARG = 't a v l p dn dc sl r u'
CTX = f'{{v l p dn dc sl r u : Nat}} (hl : l < 128) (hw : wp t = 4 + l / 32) (hR : Real k a v → {FC} < 2 ^ 31 ∧ {OWN} < 2 ^ 31) (hsl : slice k t.1 a v < 2 ^ 31)'
OQ = 'isRow k t.1 a v l = true'
WL = '(4 + l / 32) (l % 32)'
for qn, z in enumerate(Q):
    nxt = f"{Q[qn + 1]['c0']}" if qn < 3 else '1865'; nr = f'sC{qn + 1}' if qn < 3 else 'sEnd'; k_ = 3 if qn == 3 else 2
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
    refine Go.mono (n := n + 14 + {[95, 92, 92, 98][qn]}) ?_ (by omega)
    exact sto_a{qn} h hl hw hp rfl hr fun q2 hp2 hr2 hC2 => by {'rw [← hC2]; ' if qn < 3 else ''}exact tail q2 hp2 hr2
"""
    if qn == 0:
        J.append(hdr + f"      Go k d t a (n + 113) 1420 m 2 q1 (sA0 {ARG} q1.col) ({sc}) := by\n{tail}  exact {mid}")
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
    (cont : ∀ (q1 : St) (r u : Nat), q1.ptr = q.ptr → ({OQ} → r = q1.row) → (({FC} < 2 ^ 31 → u = (Arr.weightScale.addr k + 4 * ({FC} + l)) % 2 ^ 64) ∧ u < 2 ^ 64) → Go k d t a n 1354 m 2 q1 (sRow {ARG} C) F) :
    Go k d t a (n + 120) 1232 m 2 q (sRead {ARG} C) (scaleRow k t.1 {WL} a v m ++ F) := by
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
    (cont : ∀ q1 : St, q1.ptr = q.ptr → q1.row = q.row → Go k d t a n 1420 (if field k 1304 1 = 1 then m + 1 else m) 2 q1 (sA0 {ARG} q1.col) F) :
    Go k d t a (n + 66) 1354 m 2 q (sRow {ARG} C) (scaleCol k t.1 {WL} a v m ++ (⟨v + 1, 0, 1376, if field k 1304 1 = 1 then m + 1 else m, .query (tfullAt (v % 4)) (odd (v / 4 + 1)) .cta, false⟩ :: scales k v 0 (if field k 1304 1 = 1 then m + 1 else m) 1412 ++ F)) := by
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
    (cont : ∀ dn dc sl : Nat, (more (a v) = true → (dn + cx k t.1 % 2) % 2 ^ 32 = down2 k t.1 a (v + 1) ∧ (dc + cy k t.1 % 2) % 2 ^ 32 = across2 k t.1 a (v + 1) ∧ sl = slice k t.1 a (v + 1)) → Go k d t a n 1232 m 2 q (sRead {ARG} C) F) :
    Go k d t a (n + 42) 1138 m 2 q (sHead {ARG} C) (reading v 0 m ![1143, 1146, 1155, 1156, 1160] ++ F) := by
  by_cases ht : turned k <;> by_cases hy : more (a v) = true
  · refine Go.mono (n := n + 42) (sto_read11 h hl ht hy (cont _ _ _ ?_)) (by omega)
    exact fun _ => ⟨by simp only [down2, corner, ht, ite_true], by simp only [across2, corner, ht, ite_true], rfl⟩
  · exact (sto_read10 h hl ht hy (cont _ _ _ fun e => absurd e hy)).mono (by omega)
  · refine Go.mono (n := n + 27) (sto_read01 h hl ht hy (cont _ _ _ ?_)) (by omega)
    exact fun _ => ⟨by simp only [down2, corner, ht, ite_false], by simp only [across2, corner, ht, ite_false], rfl⟩
  · exact (sto_read00 h hl ht hy (cont _ _ _ fun e => absurd e hy)).mono (by omega)
""")
open(OUT + '/StoringJoin.lean', 'w').write(HEAD % ('StoringScales\nimport Kernels.GemmListener.StoringLines\nimport Kernels.GemmListener.Storing0\nimport Kernels.GemmListener.Storing1\nimport Kernels.GemmListener.Storing2\nimport Kernels.GemmListener.Storing3', 'The storing warps: the parts of a square joined', 'storing.py') + 'variable {C : Nat → Nat}\n\n' + '\n'.join(J) + TAIL)
