#!/usr/bin/env python3
"""audit.py SASS...: for each writer the memory instructions from its data to its flag, for each reader those from its flag to its data."""
import re, sys

KEEP = re.compile(r"\b(STG|LDG|ST|LD|REDG|MEMBAR|CCTL|FENCE|ERRBAR|CGAERRBAR|UBLKCP|DEPBAR|WARPSYNC)\b[\w.]*")
for path in sys.argv[1:]:
    print("==", path.split("/")[-1])
    for body in open(path).read().split("Function : ")[1:]:
        name = body.split(None, 1)[0]
        if not re.match(r"[wrb]_", name) or re.search("one|ALONE|WEAK", name): continue
        ops = [m[0] for l in body.splitlines() if re.match(r"\s+/\*[0-9a-f]{4}\*/", l) and (m := KEEP.search(l))]
        wdata = [i for i, o in enumerate(ops) if o.startswith("UBLKCP.G.S") or o == "STG.E"]
        rdata = [i for i, o in enumerate(ops) if o.startswith("UBLKCP.S.G") or o == "LDG.E"]
        strong = lambda o: "STRONG" in o
        parts = []
        if name[0] in "wb":
            f = next((i for i, o in enumerate(ops) if strong(o) and o.startswith(("STG", "REDG")) and (any(d < i for d in wdata) or "EARLY" in name)), None)
            first = [d for d in wdata if f is None or d < f][:1] or wdata[:1]
            lo, hi = sorted((first[0], f)); parts.append("data -> flag: " + " ".join(ops[lo:hi + 1]))
        if name[0] in "rb":
            polls = [i for i, o in enumerate(ops) if o.startswith("LDG") and (strong(o))]
            if polls:
                p = polls[-1]; d = next((i for i in rdata if i > p), None)
                if d is not None: parts.append("flag -> data: " + " ".join(ops[p:d + 1]))
        print(name, "|", " | ".join(parts))
