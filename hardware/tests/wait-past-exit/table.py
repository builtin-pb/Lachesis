#!/usr/bin/env python3
"""table.py [-s] OUTPUT...: the outputs' counts, summed over settings (-s: a block for each setting) and builds, a line for each program.
launches; together: launch 1 saw every CTA of launch 3 started before it stored; back early: launch 3 came back from its wait (or passed the
place of it) in some CTA before the last signal launch 1 sends, after its stores, had landed; old, lost, few: launches with rows old, launch 3's stores overwritten, or
reductions missing; mid early: middles' CTAs that finished, or came back from their wait, before that signal; start: when launch 3 started after
launch 1's start, and back: when it came back after launch 1's last store, us, the least 1% and the greatest median; after 2:
when it started after the middles that signal had ended; waited: cycles; edges: ten times a
graph's edges plus the programmatic ones; ended: the host's questions answered yes, the stream has ended."""
import re, sys

args = sys.argv[1:]; by = args[:1] == ["-s"]; table = {}
SUM = ("launches", "together", "returned_early", "old_launches", "old", "lines", "odd", "lost_launches", "few_launches", "middles_seen", "middles_early", "ended")
for path in args[by:]:
    for line in open(path):
        f = dict(re.findall(r"(\w+)=(\S+)", line)); name = line.split(None, 1)[0] if line.strip() else ""
        if "k1" not in f: continue
        middles = f["middles"] if len(f["middles"]) < 12 else f"{f['middles'].count(',') + 1}xEXIT"
        setting = f"host={f['host']} wide={f['wide']} hold={f['hold']}" if by else ""
        c = table.setdefault(setting, {}).setdefault((name if len(f["middles"]) < 12 else "chain", f["k1"], middles, f["k3"], f["early"] if len(f["early"]) < 5 else "a.."), {k: 0 for k in SUM} | {"start": [], "back": [], "after": [], "waited": [], "edges": set()})
        for k in SUM: c[k] += int(f[k])
        c["start"] += map(float, f["start3_us"].split(",")[:2]); c["back"] += map(float, f["back3_us"].split(",")[:2]); c["after"] += map(float, f["after2_us"].split(",")[:2]); c["waited"].append(float(f["waited"])); c["edges"].add(f["edges"])
span = lambda v: f"{min(v):.0f}" if max(v) - min(v) < 1 else f"{min(v):.0f}..{max(v):.0f}"
for setting, cells in table.items():
    if setting: print(setting)
    print(f"{'program':16}{'K1':6}{'middles':12}{'K3':13}{'attr':5}{'launches':>9}{'together':>9}{'back early':>11}{'old':>7}{'lost':>7}{'few':>7}{'mid early':>16}  start us, back us, waited")
    for (name, k1, m, k3, e), c in cells.items():
        print(f"{name:16}{k1:6}{m:12}{k3:13}{e:5}{c['launches']:9}{c['together']:9}{c['returned_early']:11}{c['old_launches']:7}{c['lost_launches']:7}{c['few_launches']:7}{c['middles_early']:>8}/{c['middles_seen']:<7}"
              f"  {span(c['start'])}, {span(c['back'])}, {span(c['waited'])}" + (f" after 2: {span(c['after'])}" if any(c["after"]) else "") + (f" odd={c['odd']}" if c["odd"] else "") + (f" ended={c['ended']}" if c["ended"] else "") + (f" edges={','.join(sorted(c['edges']))}" if c["edges"] != {"0"} else ""))
