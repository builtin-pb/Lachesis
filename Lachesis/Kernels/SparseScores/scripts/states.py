"""The registers at the heads of the text's loops, as the walks have them: read off the walks themselves."""
import re, os
D = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def thm(file, name):
    s = open(f'{D}/{file}.lean').read(); i = s.index(f'theorem {name} '); return s[i:s.index(' := by', i)]
def regs(t, which, kind):
    """The registers of the continuation (`which` = 0) or of the claim (1)."""
    m = re.findall(kind + r' k d t (\d+) (?:\(m \+ \d+\)|m) (\[.*?\]|\(fun [^=]*=> \[.*?\]\)) (?:F|\()', t)
    pc, r = m[which]; return int(pc), re.search(r'\[(.*)\]', r).group(0)
out = []
def d(name, file, th, which, params, kind='Gone', pre=''):
    pc, r = regs(thm(file, th), which, kind)
    fv = {'Gone': '', 'Gonv': ' (v102 : Nat)', 'Gonf': ' (g x : Nat → Nat)'}[kind]
    nat = [p for p in params.split() if p]
    out.append(f'abbrev {name}_{pc} {{k : KLaunch}} (t : Thread k)' + (f' ({params} : Nat)' if nat else '') + fv + f' : Regs :=\n  {r}\n')
d('b13', 'Walk13', 'w13_head1', 1, 'B j'); d('b13', 'Walk13', 'w13_split1', 1, 'B i j q'); d('b13', 'Walk13', 'w13_next1', 1, 'B j')
d('b12', 'Walk12', 'w12_head1', 1, 'B i j'); d('b12', 'Walk12', 'w12_has1', 1, 'B i j'); d('b12', 'Walk12', 'w12_split1', 1, 'B i j q'); d('b12', 'Walk12', 'w12_next1', 1, 'B i j')
d('b14', 'Walk14', 'w14_head1', 1, 'B i j'); d('b14', 'Walk14', 'w14_has1', 1, 'B i j'); d('b14', 'Walk14', 'w14_split1', 1, 'B i j q'); d('b14', 'Walk14', 'w14_next1', 1, 'B i j')
d('b15', 'Walk15', 'w15_head1', 1, 'B i j', 'Gonv'); d('b15', 'Walk15', 'w15_split', 1, 'B i j q', 'Gonv'); d('b15', 'Walk15', 'w15_next1', 1, 'B i j', 'Gonv')
d('b0', 'Walk0a', 'w0_head', 1, 'w B i P', 'Gonf'); d('b0', 'Walk0a', 'w0_has0', 1, 'w B i P', 'Gonf'); d('b0', 'Walk0b', 'p0A', 1, 'w B i P q', 'Gonf'); d('b0', 'Walk0d', 'p2A', 1, 'w B i P q', 'Gonf'); d('b0', 'Walk0a', 'w0_next0', 1, 'w B i P', 'Gonf')
d('b13', 'Walk13', 'w13_turn1', 1, 'B i j q'); d('b12', 'Walk12', 'w12_turn1', 1, 'B i j q'); d('b14', 'Walk14', 'w14_turn1', 1, 'B i j q'); d('b15', 'Walk15', 'w15_turn1', 1, 'B i j q', 'Gonv')
for f, n in (('b', 'p0s_1'), ('b', 'p0B'), ('b', 'p0t_1'), ('c', 'p1A'), ('c', 'p1s_1'), ('c', 'p1B'), ('c', 'p1t_1'), ('a', 'p1_turn1'), ('d', 'p2s_1'), ('d', 'p2B'), ('d', 'p2t_1')): d('b0', 'Walk0' + f, n, 1, 'w B i P q', 'Gonf')
open(D + '/States.lean', 'w').write('''import Kernels.SparseScores.WalkS
import Kernels.SparseScores.Walk0a
import Kernels.SparseScores.Walk0b
import Kernels.SparseScores.Walk0c
import Kernels.SparseScores.Walk0d
import Kernels.SparseScores.Walk12
import Kernels.SparseScores.Walk13
import Kernels.SparseScores.Walk14
import Kernels.SparseScores.Walk15

/-! # The registers at the heads of the text's loops

Written by `scripts/states.py`. -/

namespace Lachesis.SparseScores.Pf.Trip
open Front Flow

''' + '\n'.join(out) + '\nend Lachesis.SparseScores.Pf.Trip\n')
