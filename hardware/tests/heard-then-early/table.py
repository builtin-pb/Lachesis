#!/usr/bin/env python3
"""table.py [-f] OUTPUT...: counts summed over floods and addresses (-f: a block per flood): a block per home of P's rows and trigger of W, a line per program."""
import re, sys

args = sys.argv[1:]; by = args[:1] == ["-f"]; table = {}
for path in args[by:]:
    for line in open(path):
        m = re.match(r"(\S+) w_(\w+) k_(\w+) how=\S+ wide=(\d) wearly=\d home=(\d) maps=\w+ (p=\S+ w=\S+) (.*)", line)
        if not m: continue
        name, trigger, k2, wide, home, flood, rest = m.groups()
        cell = table.setdefault((home, trigger, flood if by else ""), {}).setdefault((name + ("" if wide == "1" else "/1SM"), k2), {})
        for k, v in re.findall(r"(\w+)=([\d,/]+)", rest):
            n = [int(x) for x in re.split("[,/]", v)]; cell[k] = [a + b for a, b in zip(cell.get(k, [0] * len(n)), n)]
        cell["rows"] = [cell.get("rows", [0])[0] + 1]
for (home, trigger, flood), cells in table.items():
    print(f"P's rows on GPU {home}, W triggers {trigger} {flood}")
    for (name, k2), c in cells.items():
        k = c["keeper"]; early = c["early_old"]
        print(f"  {name:13} {k2:11} launches={c['launches'][0]} lines={c['lines'][0]} heard_old={c['heard_old'][0]} own_old={c['own_old'][0]} waited={c['waited'][0] // c['rows'][0]} early_old={early[2]}"
              + "".join(f" {x}={c[x][0]}" for x in ("odd", "timeouts") if c[x][0]) + (" keeper=" + " ".join(f"{k[2 * i]}/{k[2 * i + 1]}" for i in range(6)) if sum(k) else ""))
