"""Writes Table.lean from the banks that Cuts.lean found."""
import re
L=open('cuts.txt').read().split('\n')
pcs=[int(re.match(r'⟨(\d+)',l).group(1)) for l in L]
out='''import Kernels.MegaMoe.Cuts

/-! # The banks, quoted

Written by `scripts/table.py` from what `Cuts.lean` finds. -/

namespace Lachesis.MegaMoe
open Front Flow Flow.Term

set_option maxRecDepth 20000
'''
for p,l in zip(pcs,L):
    out+=f'def cut{p} : Cut := {l.replace("Lachesis.AluOp.","AluOp.").replace("Lachesis.","")}\n'
def tree(lo,hi):
    if hi==lo+1: return f'(bif Nat.beq p {pcs[lo]} then some cut{pcs[lo]} else none)'
    m=(lo+hi)//2
    return f'(bif Nat.blt p {pcs[m]} then {tree(lo,m)} else {tree(m,hi)})'
out+=f'''
/-- The heads of the blocks. -/
def headList : List Nat := {pcs}
/-- The bank at line `p`, if a block begins there. -/
def cutOf (p : Nat) : Option Cut := {tree(0,len(pcs))}

end Lachesis.MegaMoe
'''
open('Table.lean','w').write(out)
