"""Writes UnTab.lean from what the search of Unif.lean found."""
L=open('unif.txt').read().split('\n')
uv=eval(L[0]); apart=eval(L[1]); jn=eval(L[2])
uv=[v for v in uv if v>=100]
import sys
sys.setrecursionlimit(10000)
def member(xs):
    if len(xs)==1: return f'Nat.beq v {xs[0]}'
    m=len(xs)//2
    return f'(bif Nat.blt v {xs[m]} then {member(xs[:m])} else {member(xs[m:])})'
# intervals of (start, value) for a step function
def step(vals,show):
    seg=[]
    for i,x in enumerate(vals):
        if not seg or seg[-1][1]!=x: seg.append((i,x))
    def t(s):
        if len(s)==1: return show(s[0][1])
        m=len(s)//2
        return f'(bif Nat.blt p {s[m][0]} then {t(s[:m])} else {t(s[m:])})'
    return t(seg),len(seg)
A=set(apart)
cv,n1=step([i not in A for i in range(5930)],lambda x:'true' if x else 'false')
j,n2=step(jn,str)
print(len(uv),n1,n2)
open('UnTab.lean','w').write(f'''import Kernels.MegaMoe.Unif

/-! # What the lanes share, quoted

Written by `scripts/untab.py` from what `inferU` finds. -/

namespace Lachesis.MegaMoe

set_option maxRecDepth 20000
def sharedVar (v : Nat) : Bool := bif Nat.blt v 100 then !(Nat.beq v 1 || Nat.beq v 2) else {member(uv)}
def together (p : Nat) : Bool := {cv}
def joinAt (p : Nat) : Nat := {j}
def un : Un := ⟨sharedVar, together, joinAt⟩

end Lachesis.MegaMoe
''')
