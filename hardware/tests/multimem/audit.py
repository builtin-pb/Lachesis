"""audit.py SASS KERNEL...: the memory instructions of a kernel's measured warp, in order (the traffic loop of the other warps and the
results left out), so that a reader sees what stands between two accesses."""
import re, sys
text = open(sys.argv[1]).read().split('Function : ')[1:]
bodies = {b.split(None, 1)[0]: b for b in text}
for name in sys.argv[2:]:
    ops = []
    for l in bodies[name].splitlines():
        m = re.match(r'\s+/\*([0-9a-f]{4})\*/\s+(.*?);', l)
        if m and re.search(r'\b(STG|LDG|LDGMC|REDG|UREDGR|ATOMG|MEMBAR|CCTL|GRID)', m[2]): ops.append(re.sub(r'desc\[\w+\]|\s+', lambda x: ' ' if x[0].isspace() else '', m[2]).strip())
    for i in range(len(ops)):                             # four plain stores running: the results
        if len(ops) > i + 3 and all(o.startswith('STG.E ') for o in ops[i:i + 4]): ops = ops[:i]; break
    print(name); print('   ' + '\n   '.join(ops))
