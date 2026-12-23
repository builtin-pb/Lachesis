#!/usr/bin/env python3
"""table.py OUTPUT...: harness.cpp's rows, summed over the files, one line per program and pair of addresses; a question's failures first."""
import re, sys
from collections import OrderedDict

rows = OrderedDict()
for path in sys.argv[1:]:
    for line in open(path):
        m = re.match(r"(\S+) (\S+) (\S+) home=(\w+) maps=(\w+/\w+) prime=(\d) lever=(\d+) spin=(\d+) launches=\d+ (.*)", line)
        if not m or "checked=" not in line: continue
        name, w, r, homes, maps, prime, lever, spin, rest = m.groups()
        t = rows.setdefault((name, w, r, homes, maps, prime, spin), {})
        for k, v in re.findall(r"(\w+)=(\d+)(?= |$)", rest): t[k] = t.get(k, 0) + int(v)
        if int(re.search(r"stale=(\d+)", rest)[1]): t.setdefault("at", set()).add(int(lever))
bad = lambda t: t["stale"] + t["odd"] + t["timeouts"] + t.get("lost", 0) + t["torn"]
for k, t in sorted(rows.items(), key=lambda x: not (x[0][0].startswith("q") and bad(x[1]))):
    counts = [f"{f}={t[f]}" for f in ("checked", "stale", "odd", "timeouts", "primebad", "torn", "slots", "lost") if t.get(f)]
    print(*k, *counts, *(["levers=" + ",".join(map(str, sorted(t["at"])))] if "at" in t else []))
