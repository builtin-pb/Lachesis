#!/usr/bin/env python3
"""audit.py SASS...: the memory, fence and launch-control instructions of every kernel, runs of one instruction counted."""
import re, sys
from itertools import groupby

KEEP = re.compile(r"\b(STG|LDG|REDG|ATOMG|MEMBAR|CCTL|FENCE|ERRBAR|CGAERRBAR|UBLKCP|DEPBAR|PREEXIT|ACQBULK|EXIT|SYNCS|BAR|WARPSYNC)\b[\w.]*")
for path in sys.argv[1:]:
    print("==", path.split("/")[-1])
    for body in open(path).read().split("Function : ")[1:]:
        ops = [m[0] for l in body.splitlines() if re.match(r"\s+/\*[0-9a-f]{4}\*/", l) and (m := KEEP.search(l))]
        print(body.split(None, 1)[0], "|", " ".join(o if (c := len(list(g))) == 1 else f"{o}*{c}" for o, g in groupby(ops)))
