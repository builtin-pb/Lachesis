"""table.py FILE...: each row's trials and wrong ones, summed over the traffic modes (the number after @, probe.cu's `lever`; o0 where
`order` is 0), then the modes in which it was wrong. For T1856 the trials are lines of memory (or additions), and wrong ones the lines
whose copies differ (or the additions lost)."""
import re, sys
for path in sys.argv[1:]:
    rows = {}
    for line in open(path):
        if not re.match(r'T18\d\d\.\S+ \w+ ', line): continue
        name, mode = (line.split()[0] + '@').split('@')[:2]
        v = {k: int(x) for k, x in re.findall(r'(\w+)=(\d+)(?= |$)', line)}
        n = v['checked'] or v['cells']; bad = v['stale'] + v['odd'] + (v.get('lost', 0) if v['checked'] else v.get('differ', 0))
        r = rows.setdefault(name, [0, 0, 0, 0, []]); r[0] += n; r[1] += bad; r[2] += v['timeouts']; r[3] += v['mid']
        if bad: r[4].append(f'{mode or "-"}: {100 * bad / n:.2g} %')
    print(path.split('/')[-1])
    for name, (n, bad, late, mid, modes) in sorted(rows.items()):
        print(f'{name:44} {n:>13,} {bad:>12,}' + (f'  timeouts {late:,}' if late else '') + (f'  mid {mid:,}' if mid else '') + ('  ' + ', '.join(modes) if modes else ''))
