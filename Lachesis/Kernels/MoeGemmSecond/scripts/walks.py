"""What every warp does before its loops, and after them."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
OUT = os.path.dirname(D)
MATS = {25: '.tokens', 30: '.weights', 35: '.tokenScales', 40: '.weightScales', 45: '.out'}
def begin(name, w, stop, e=0):
    v = L(w) if w < 4 else A('w'); wt = str(w) if w < 4 else 'w'
    regs = {0: A('(t.1 % 2)'), 1: A('t.2.val'), 2: A('(ln t)'), 3: A('t.1')}
    over = {11: (v, '((a_shr_div (P := 32) (by decide)).trans (by omega))')}
    if w == 1:
        over[55] = (A('(if t.1.val % 2 = 0 then 1 else 0)'), '(by rw [a_eq, Nat.mod_eq_of_lt (show t.1.val % 2 < 2 ^ 32 by omega)]; rfl)')
        over[56] = (A('(if t.1.val % 2 = 0 then 34 else 33)'), '(selIf rfl)')
    if w == 4: over.update({14: A('(w - 4)'), 15: 0, 17: 0, 19: 1, 161: 0, 163: 0, 165: 1, 1209: 0})
    k_ = Walk(0, regs, m='0', cl='0', over=over, opts={'e': e, 'mats': MATS})
    k_.run(stop)
    hE = '' if w not in (0, 1) else '(hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t))' if e else '(hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t))'
    b = ("{W : Nat} " if w in (0, 1) else "")+f"{{e : Prop}} [Decidable e] {hE}" + (' {w : Nat} (hw5 : 4 ≤ w ∧ w < 8)' if w == 4 else '') + f' (hw : t.2.val / 32 = {wt})'
    facts = [f'(({wt} : Nat) = {j}) = {"True" if w == j else "False"} := {"eq_true rfl" if w == j else "eq_false (by omega)"}' for j in (1, 2)]
    pre = ['have ht := t.2.isLt; have hn := h.nthreads; have hA := arg_lt h', 'have hl : ln t < 32 := Nat.mod_lt _ (by decide)'] + [f'have e{i} : {f}' for i, f in enumerate(facts)] + ['have em : m0 %s = %d := by %s' % (wt, 6 if w in (1, 2) else 5, 'rfl' if w < 4 else 'unfold m0; exact ite_eq_right (by omega)')]
    init = 'initsL, ' if w == 1 else ''
    if w == 1 and e:
        pre.append('have hfull : ∃ n : MbCount, mbCount ((if t.1.val % 2 = 0 then 34 else 33) % 2 ^ 32) = some n ∧ n.1 = (if t.1.val % 2 = 0 then 34 else 33) := by by_cases hc : t.1.val % 2 = 0 <;> simp only [hc, ↓reduceIte]; exact ⟨⟨34, by decide⟩, rfl, rfl⟩; exact ⟨⟨33, by decide⟩, rfl, rfl⟩')
    pre += ['simp only [start, only, em, ' + ('hE, ' if w == 1 else '') + init + ', '.join(f'e{i}' for i in range(len(facts))) + ', List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]']
    F = f'start t.1 {wt} e ++ ' + ('⟨0, 52, 5, .elect 170⟩ :: F' if w == 0 else 'F')
    return k_.theorem(name, b, F, pre=pre)
out = [begin('s0e', 0, 197, 1), begin('s0n', 0, 1730, 0), begin('s1e', 1, 499, 1), begin('s1n', 1, 499, 0), begin('s2', 2, 938), begin('s3', 3, 1730), begin('s4', 4, 1211)]
def end(w):
    k_ = Walk(1730, {14: L(w) if w == 0 else A('w')}, m='m', cl='4', over={1733: 1} if w else {}); k_.run(1738)
    wt = 'w' if w else '0'
    facts = [f'(({wt} : Nat) = 0) = {"False" if w else "True"} := {"eq_false (by omega)" if w else "eq_true rfl"}']
    return k_.theorem(f'end{w}', '{m : Nat}' + (' {w : Nat} (hw : 0 < w ∧ w < 8)' if w else ''), f'fin {wt} m ++ F', pre=[f'have e0 : {facts[0]}', 'simp only [fin, e0, List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]'])
out += [end(0), end(1)]
its = [x for s in range(8) for x in ((213056 + 8 * s, 1), (213120 + 8 * s, 1), (212992 + 8 * s, '(if c % 2 = 0 then 34 else 33)'))] + [(213184, 1), (213200, 256), (213216, 256), (213192, 1), (213208, 256), (213224, 256)]
L0 = 'theorem initsL (c : Nat) : ((inits c).zipIdx.map fun (p, i) => (⟨0, 4 + i, 4, .init p.1 p.2⟩ : Entry)) = [' + ', '.join(f'⟨0, {4 + i}, 4, .init {a} {c}⟩' for i, (a, c) in enumerate(its)) + '] := rfl\n\n'
open(OUT + '/WalkS.lean', 'w').write(HEAD % ('Walk', 'Before the loops, and after them', 'walks.py') + L0 + '\n'.join(out) + TAIL)
