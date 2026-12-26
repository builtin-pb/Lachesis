"""Writes Preds.lean: the lines that go to each head. Usage: preds.py BODY HEADS OUT (BODY: `pc<TAB>line`, HEADS: the banks' printout)."""
import re, sys
from collections import defaultdict
lines = [l.rstrip('\n').split('\t', 1)[1] for l in open(sys.argv[1]) if '\t' in l]
heads = [int(re.match(r'⟨(\d+),', l).group(1)) for l in open(sys.argv[2]) if l.startswith('⟨')]
pr = defaultdict(list)
for p, l in enumerate(lines):
    m = re.search(r', bra (\d+)\)$', l)
    if m:
        pr[int(m.group(1))].append(p)
        if l.startswith('(some'): pr[p + 1].append(p)
    elif re.match(r'\(none, (exit|trap)\)', l): pass
    else: pr[p + 1].append(p)
def tree(hs):
    if len(hs) == 1: return f'{sorted(set(pr[hs[0]]))}'
    m = len(hs) // 2
    return f'(bif Nat.blt q {hs[m]} then {tree(hs[:m])} else {tree(hs[m:])})'
open(sys.argv[3], 'w').write(f'''import Kernels.MegaMoe.Agree
import Kernels.MegaMoe.World

/-! # The lines that go to each head

Written by `scripts/preds.py`. -/

namespace Lachesis.MegaMoe

set_option maxRecDepth 100000
def predT (q : Nat) : List Nat := {tree(heads)}

theorem predT_all : ((List.range len).all fun p => (Warp.succs p (line p).1 (line p).2).all fun q => (cutOf q).isNone || (predT q).any (Nat.beq p)) = true := by decide +kernel

theorem predT_ok {{p q : Nat}} (hp : p < len) (h : q ∈ Warp.succs p (line p).1 (line p).2) (hc : (cutOf q).isSome) : p ∈ predT q := by
  have := List.all_eq_true.1 (List.all_eq_true.1 predT_all p (List.mem_range.2 hp)) q h
  rw [Bool.or_eq_true] at this
  rcases this with h | h
  · rw [Option.isNone_iff_eq_none] at h; rw [h] at hc; cases hc
  · obtain ⟨x, h1, h2⟩ := List.any_eq_true.1 h
    rw [Nat.beq_eq] at h2; exact h2 ▸ h1
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.predT_ok
''')
