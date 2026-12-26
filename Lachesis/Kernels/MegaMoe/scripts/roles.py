"""Prints `roleAt` from what Roles.lean infers. Usage: roles.py FILE (lines `line mask roles`)."""
import sys
iv = []
for l in open(sys.argv[1]).read().split('\n'):
    p, m, _ = l.split(' ', 2)
    if not iv or iv[-1][1] != int(m): iv.append((int(p), int(m)))
def tree(x):
    if len(x) == 1: return str(x[0][1])
    k = len(x) // 2
    return f'(bif Nat.blt p {x[k][0]} then {tree(x[:k])} else {tree(x[k:])})'
print('def roleAt (p : Nat) : Nat := ' + tree(iv))
