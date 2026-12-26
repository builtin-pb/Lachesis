"""Writes KeepData.lean's table of registers by line, and KeepLine.lean: the lines that give a register its number."""
import os
D = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.dirname(D)
early = lambda r, lo, hi: [(r, lo, 125), (r, 140, 144), (r, 795, hi)]
live = [(0,0,11),(1,0,12),(2,0,15),(15,13,13),(16,14,14)]
for r, lo, hi in [(3,1,808),(4,2,1837),(5,3,1837),(6,4,802),(7,5,803),(8,6,1837),(14,12,1837),(17,15,806),(19,16,809)]: live += early(r, lo, hi)
live += [(622,799,799),(623,800,1837),(624,801,801),(625,803,1837),(626,804,1837),(629,807,809),(631,809,1837),(632,810,1837),(650,828,829),(651,830,1054),(652,831,831),(653,832,835),(654,833,833),(655,834,834),
 (656,835,1696),(657,836,836),(658,837,837),(659,838,1697),(660,839,1059),(661,840,840),(662,841,844),(663,842,842),(664,843,843),(665,844,1819),(666,845,845),(667,846,846),(668,847,1820),(669,848,849),(671,850,1063),
 (874,1054,1055),(875,1055,1055),(876,1056,1056),(877,1057,1057),(878,1058,1702),(879,1059,1060),(880,1060,1060),(881,1061,1061),(882,1062,1062),(883,1063,1825),(884,1064,1578),(886,1066,1578),(888,1069,1573),(889,1070,1573),(894,1076,1573),(895,1077,1564),
 (1068,1193,1195),(1069,1194,1196),(1070,1195,1195),(1071,1196,1196),(1072,1197,1197),(1073,1199,1199),(1074,1200,1200),
 (1244,1314,1316),(1245,1315,1317),(1246,1316,1316),(1247,1317,1317),(1248,1318,1318),(1249,1320,1320),(1250,1321,1321),
 (1421,1436,1436),(1422,1437,1439),(1423,1438,1440),(1424,1439,1439),(1425,1440,1440),(1426,1441,1441),(1427,1443,1443),(1428,1444,1444),
 (1598,1558,1558),(1599,1559,1561),(1600,1560,1562),(1601,1561,1561),(1602,1562,1562),(1603,1563,1563),(1604,1565,1565),(1605,1566,1566),
 (1610,1579,1824),(1783,1695,1695),(1784,1696,1698),(1785,1697,1699),(1786,1698,1698),(1787,1699,1699),(1788,1700,1700),(1789,1702,1702),(1790,1703,1703),
 (1960,1818,1818),(1961,1819,1821),(1962,1820,1822),(1963,1821,1821),(1964,1822,1822),(1965,1823,1823),(1966,1825,1825),(1967,1826,1826),(1972,1833,1837)]
M = '4294967296'; L = 'SparseScores.line k'; O = 'Arr.out.addr k'; W = '18446744073709551616'
Z0 = f'((2 * g 1 * {L} + ({W} - g 2)) % {W})'; Z1 = f'(((2 * g 1 + 1) * {L} + ({W} - g 4)) % {W})'
A0 = f'(({O} + 2 * {Z0}) % {W})'; A1 = f'(({O} + 2 * {Z1}) % {W})'
A0 = f'(({O} + 2 * {Z0} % {W}) % {W})'; A1 = f'(({O} + 2 * {Z1} % {W}) % {W})'
U = f'((g 7 + 384) % {M})'
held = {0:'g 0', 3:'rows k', 5:L, 8:O, 14:'g 0', 622:'rows k + 1', 623:'pairs k', 624:'ind (pairs k ≤ g 0)', 1972:'ind (g 0 < pairs k)', 650:'g 1', 651:'2 * g 1', 660:'2 * g 1 + 1', 656:'g 2', 659:'g 3', 665:'g 4', 668:'g 5',
 874:'g 2', 875:f'2 * g 1 * {L}', 876:Z0, 877:f'2 * {Z0} % {W}', 878:A0, 879:'g 4', 880:f'(2 * g 1 + 1) * {L}', 881:Z1, 882:f'2 * {Z1} % {W}', 883:A1, 884:'g 6', 894:'g 7', 888:'g 8', 889:'g 9', 895:U, 1610:'g 10'}
special = {}   # line -> (field, new value, excluded props, {src: valued}, proof)
import re
def half(p, r0, D_, X, Y, u, A, end):
    """the six lines of a guard, and the two of an address"""
    a = [f'{L} ≤ {D_}', f'{u} < {X}', f'{Y} ≤ {u}']
    held[r0] = f'ind ({a[0]})'; held[r0+1] = f'ind ({a[1]})'; held[r0+2] = f'ind ({a[2]})'; held[r0+3] = f'ind ({a[0]} ∨ {a[2]})'; held[r0+4] = f'ind (({a[0]} ∨ {a[2]}) ∨ {a[1]})'
    held[r0+5] = f'2 * {u}'; held[r0+6] = f'({A} + 2 * {u}) % {W}'
lines = {}
def sp(p, f=99, u='0', ex=(), pf='rfl', bd='(by decide)'): special[p] = (f, u, ex, pf, bd)
half(1192, 1068, 'g 9', 'g 2', 'g 3', 'g 7', A0, 0); half(1313, 1244, 'g 8', 'g 4', 'g 5', 'g 7', A1, 0)
held[1421] = f'(g 9 + 384) % {M}'; held[1598] = f'(g 8 + 384) % {M}'; held[1783] = f'(g 10 + ({M} - g 2)) % {M}'; held[1960] = f'(g 10 + ({M} - g 4)) % {M}'
half(1436, 1422, f'(g 9 + 384) % {M}', 'g 2', 'g 3', U, A0, 0); half(1558, 1599, f'(g 8 + 384) % {M}', 'g 4', 'g 5', U, A1, 0)
half(1695, 1784, held[1783], 'g 2', 'g 3', 'g 10', A0, 0); half(1818, 1961, held[1960], 'g 4', 'g 5', 'g 10', A1, 0)
OM = '(by omega)'
add = '(a_add ..).trans (by omega)'
for p in (11,): sp(p)
sp(798, pf=add); sp(799, pf='(a_shr_div (P := 2) (by decide)).trans (by unfold pairs; omega)'); sp(800, pf='(a_geu ..).trans (ind_congr (by omega))')
sp(827, 1, 'g 0', (1,), bd='(hb 0)'); sp(828, 0, f'(g 1 + 148) % {M}', bd='(Nat.mod_lt _ (by decide))', pf='rfl'); sp(829, pf='(a_shl (P := 2) (by decide)).trans (by omega)')
for p, f in ((834, 2), (837, 3), (843, 4), (846, 5)): sp(p, f, None, bd='(min_lt _ _)')
sp(838, pf='or_one (by omega)'); sp(1053, pf='(a_cvt ..).trans (by omega)'); sp(1058, pf='(a_cvt ..).trans (by omega)')
sp(1054, pf='a_wide (by omega) (by omega)'); sp(1059, pf='a_wide (by omega) (by omega)')
for p in (1055, 1060): sp(p, pf='a_subm (by omega)')
for p in (1056, 1061): sp(p, pf='(a_shl (P := 2) (by decide)).trans (by omega)')
for p in (1057, 1062): sp(p, pf='a_add ..')
sp(1063, 6, None, bd='(add_lt _ _)')
sp(1068, 8, f'(g 6 + ({M} - g 4)) % {M}', (2,), 'a_subm (by omega)', '(Nat.mod_lt _ (by decide))'); sp(1069, 9, f'(g 6 + ({M} - g 2)) % {M}', (3,), 'a_subm (by omega)', '(Nat.mod_lt _ (by decide))')
sp(1075, 7, 'g 6', (4, 5), bd='(hb 6)'); sp(1076, pf='a_add ..')
def guard(p, ge2='a_gtu', st=None):
    for q in (p, p + 2): sp(q, pf='(a_geu ..).trans (ind_congr (by omega))')
    sp(p + 1, pf=f'({ge2} ..).trans (ind_congr (by omega))'); sp(p + 3, pf='ind_or'); sp(p + 4, pf='ind_or')
    sp(p + 6, pf='(a_wide (by omega) (by decide)).trans (by omega)'); sp(p + 7, pf='a_add ..')
for p in (1192, 1313, 1436, 1558): guard(p)
for p in (1695, 1818): guard(p, 'a_ltu')
for p in (1435, 1557): sp(p, pf='a_add ..')
sp(1568, 7, f'(g 7 + 768) % {M}', (6, 7), 'a_add ..', '(Nat.mod_lt _ (by decide))'); sp(1569, 8, f'(g 8 + 768) % {M}', (4,), 'a_add ..', '(Nat.mod_lt _ (by decide))'); sp(1570, 9, f'(g 9 + 768) % {M}', (5,), 'a_add ..', '(Nat.mod_lt _ (by decide))')
sp(1578, 10, None, bd='(mad_lt _ _ _)')
for p in (1694, 1817): sp(p, pf='a_subm (by omega)')
sp(1832, pf='(a_ltu ..).trans (ind_congr (by omega))')
ivs = [[(802,827)], [(828,1837)], [(1069,1075)], [(1070,1075)], [(1076,1568),(1570,1573)], [(1076,1568),(1571,1573)], [(1569,1569)], [(1569,1570)], [(1198,1200)], [(1319,1321)], [(1442,1444)], [(1564,1566)], [(1701,1703)], [(1824,1826)]]
props = ['g 0 < pairs k', 'g 1 < pairs k', f'(g 8 + g 4) % {M} = g 6', f'(g 9 + g 2) % {M} = g 6', f'(g 8 + g 4) % {M} = g 7', f'(g 9 + g 2) % {M} = g 7', f'(g 8 + g 4 + 768) % {M} = g 7', f'(g 9 + g 2 + 768) % {M} = g 7',
 f'g 9 < {L} ∧ g 2 ≤ g 7', f'g 8 < {L} ∧ g 4 ≤ g 7', f'(g 9 + 384) % {M} < {L} ∧ g 2 ≤ {U}', f'(g 8 + 384) % {M} < {L} ∧ g 4 ≤ {U}', f'{held[1783]} < {L} ∧ g 2 ≤ g 10', f'{held[1960]} < {L} ∧ g 4 ≤ g 10']
deps = lambda e: sorted({int(x) for x in re.findall(r'\bg (\d+)', e)})
T = []
for l in open(D + '/lines.txt'):
    T.append(l.rstrip('\n').split(': ', 1)[1])
def wrap(xs, n=12): return ',\n  '.join(', '.join(xs[i:i+n]) for i in range(0, len(xs), n))
data = f'''import Kernels.SparseScores.Foot
import Proofs.Kit.AluTotal
import Proofs.Kit.Flow.Arith

/-! # What the registers behind the stores' addresses hold, line by line: the table

Written by `scripts/keep.py`. `g` are numbers that stand for what a thread was told: the pair it is at (0: the next, 1: this one), the spans it loaded (2 to 5), the running keys and their distances from the rows' first keys (6 to 10). -/

namespace Lachesis.SparseScores.Pf
open Front Flow

/-- A register that holds a number from a line up to a line. -/
def live : List (Nat × Nat × Nat) := [
  {wrap([f'({a}, {b}, {c})' for a, b, c in live])}]
def need (p : Nat) : List Nat := (live.filter fun x => Nat.ble x.2.1 p && Nat.ble p x.2.2).map (·.1)

section
variable (k : KLaunch) (g : Nat → Nat)
/-- The number that a register holds, where it matters which. -/
def held : Nat → Option Nat
''' + '\n'.join(f'  | {r} => some ({e})' for r, e in sorted(held.items())) + '''
  | _ => none
/-- What holds of the numbers, and where. -/
def prop : Nat → Prop
''' + '\n'.join(f'  | {i} => {e}' for i, e in enumerate(props)) + f'''
  | _ => True
end
/-- The numbers that each speaks of. -/
def deps : Nat → List Nat
''' + '\n'.join(f'  | {r} => {deps(e)}' for r, e in sorted(held.items()) if deps(e)) + '''
  | _ => []
def pdeps : Nat → List Nat
''' + '\n'.join(f'  | {i} => {deps(e)}' for i, e in enumerate(props)) + '''
  | _ => []
def ivs : Nat → List (Nat × Nat)
''' + '\n'.join(f'  | {i} => {e}' for i, e in enumerate(ivs)) + '''
  | _ => []
def valued (r : Nat) : Bool := ''' + f'[{wrap([str(r) for r in sorted(held)], 40)}]' + '''.contains r
/-- The lines that give a register its number, or decide by one, one by one in `KeepLine`. -/
def special : List Nat := ''' + f'[{wrap([str(p) for p in sorted(list(special) + [0, 2, 5, 801, 1197, 1318, 1441, 1563, 1700, 1823, 1837])], 40)}]' + '''

theorem held_valued {k : KLaunch} {g : Nat → Nat} {r w : Nat} (h : held k g r = some w) : valued r = true := by
  unfold held at h; split at h <;> first | rfl | cases h

def upd (g : Nat → Nat) (f u : Nat) : Nat → Nat := fun i => if i = f then u else g i
set_option maxRecDepth 20000 in
theorem held_upd {k : KLaunch} {g : Nat → Nat} {f u r : Nat} (h : (deps r).contains f = false) : held k (upd g f u) r = held k g r := by
  have ne {i : Nat} {l : List Nat} (h : l.contains f = false) (hi : i ∈ l) : upd g f u i = g i := by
    unfold upd; rw [ite_eq_right]; rintro rfl; rw [List.contains_iff_mem.2 hi] at h; cases h
  unfold held
  split <;> first
    | rfl
    | (unfold deps at h; simp only at h; simp only [ne h (.head _), ne h (.tail _ (.head _)), ne h (.tail _ (.tail _ (.head _))), ne h (.tail _ (.tail _ (.tail _ (.head _))))]; done)
    | (unfold deps at h; simp only at h; simp only [ne h (.head _), ne h (.tail _ (.head _)), ne h (.tail _ (.tail _ (.head _)))]; done)
    | (unfold deps at h; simp only at h; simp only [ne h (.head _), ne h (.tail _ (.head _))]; done)
    | (unfold deps at h; simp only at h; simp only [ne h (.head _)]; done)
set_option maxRecDepth 20000 in
theorem prop_upd {k : KLaunch} {g : Nat → Nat} {f u i : Nat} (h : (pdeps i).contains f = false) : prop k (upd g f u) i = prop k g i := by
  have ne {i : Nat} {l : List Nat} (h : l.contains f = false) (hi : i ∈ l) : upd g f u i = g i := by
    unfold upd; rw [ite_eq_right]; rintro rfl; rw [List.contains_iff_mem.2 hi] at h; cases h
  unfold prop
  split <;> first
    | rfl
    | (unfold pdeps at h; simp only at h; simp only [ne h (.head _), ne h (.tail _ (.head _)), ne h (.tail _ (.tail _ (.head _)))]; done)
    | (unfold pdeps at h; simp only at h; simp only [ne h (.head _), ne h (.tail _ (.head _))]; done)
    | (unfold pdeps at h; simp only at h; simp only [ne h (.head _)]; done)
end Lachesis.SparseScores.Pf
'''
open(OUT + '/KeepData.lean', 'w').write(data)
# ---- the lines
out = []
for p, (f, u, ex, pf, bd) in sorted(special.items()):
    m = re.match(r'\(none, alu \((.*?)\) (\d+) \[(.*)\]\)$', T[p]); op, x, args = m.group(1), int(m.group(2)), [a.strip() for a in m.group(3).split(',')]
    op = {'mov': '.mov'}.get(op, '(.' + op.replace('Cmp.', '.').replace('(', '').replace(')', '') + ')')
    pre, ns, vs = [], [], []
    for j, a in enumerate(args):
        n = a.split()[1]
        if a.startswith('imm'): ns.append(n); continue
        r = int(n)
        if r in held: pre.append(f'have h{j} := hk.val (r := {r}) hp (by decide +kernel) rfl'); ns.append('_')
        else: pre.append(f'obtain ⟨a{j}, h{j}⟩ := hk.any (r := {r}) hp (by decide +kernel)'); ns.append(f'a{j}')
        vs.append(f'h{j}')
    val = u if u is not None else f'(AluOp.apply {op} [{", ".join(ns).replace("_", "?")}])'
    if u is None: val = f'(AluOp.apply {op} [{", ".join(held.get(int(a.split()[1]), "") if False else n for a, n in zip(args, ns))}])'
    pfx = 'fun w hw => by cases hw; (try simp only [upd, Nat.reduceEqDiff, ↓reduceIte]); exact ' + pf if u is not None else 'fun w hw => by cases hw; rfl'
    exs = '(fun i hi => by simp at hi)' if not ex else '(fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; ' + ('rcases hi with ' + ' | '.join(['rfl'] * len(ex)) if len(ex) > 1 else 'subst hi') + '; all_goals (simp only [prop, upd, ↓reduceIte, Nat.reduceEqDiff]; first | exact hr _ rfl | omega))'
    facts = {827: 'have r0 : g 0 < pairs k := hr 0 rfl', 1068: '', 1069: '', 1075: f'have r2 : {props[2]} := hr 2 rfl; have r3 : {props[3]} := hr 3 rfl', 1568: f'have r4 : {props[4]} := hr 4 rfl; have r5 : {props[5]} := hr 5 rfl', 1569: f'have r6 : {props[6]} := hr 6 rfl', 1570: f'have r7 : {props[7]} := hr 7 rfl',
             829: 'have r1 : g 1 < pairs k := hr 1 rfl', 838: 'have r1 : g 1 < pairs k := hr 1 rfl', 1054: 'have r1 : g 1 < pairs k := hr 1 rfl', 1059: 'have r1 : g 1 < pairs k := hr 1 rfl'}.get(p, '')
    if p == 1055: facts = 'have r1 : g 1 < pairs k := hr 1 rfl'
    out.append(f'''set_option maxRecDepth 100000 in\ntheorem l{p} (h : Setup k d) (hk : KeepAt k g s) (hp : s.pc = {p}) : One k d t s := by
  have hr := hk.rel' hp; have hb := hk.lt; have hn := h.nums; {' '.join(['have b%d := hb %d;' % (i, i) for i in range(11)])} {facts}
  {'; '.join(pre)}
  refine one h hp (o := {op}) (x := {x}) (as := [{', '.join('.' + a for a in args)}]) (by decide) rfl (by simp only [List.mapM_cons, List.mapM_nil, TState.val, {', '.join(vs)}]; rfl) rfl rfl ⟨_, hk.move (f := {f}) (u := {val}) (xs := [{x}]) (ex := {list(ex)}) hp (congrArg (· + 1) hp) (by decide +kernel) {bd} (set_off _ _) (set_on {pfx if u is not None else pfx}) {exs}⟩
''')
open(OUT + '/KeepLine.lean', 'w').write('''import Kernels.SparseScores.KeepStep

/-! # The lines that give a register its number

Written by `scripts/keep.py`. -/

namespace Lachesis.SparseScores.Pf
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s : State} {g : Nat → Nat}

''' + '\n'.join(out) + '\ndef alu_lines : List Nat := ' + f'[{wrap([str(p) for p in sorted(special)], 40)}]' + '''
theorem alus (h : Setup k d) (hk : KeepAt k g s) : ∀ p ∈ alu_lines, s.pc = p → One k d t s := by
  unfold alu_lines
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨''' + ', '.join(f'l{p} h hk' for p in sorted(special)) + '''⟩
end
end Lachesis.SparseScores.Pf
''')
