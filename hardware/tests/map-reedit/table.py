# table.py RUN: per ptxas, each row of the plan with any copy that did not read its own edit, and the sums by what preceded the edit.
import collections, glob, re, sys
for path in sorted(glob.glob(sys.argv[1] + "/*.txt")):
    print("==", path.split("/")[-1]); sums = collections.defaultdict(lambda: [0] * 8)
    for line in open(path):
        d = dict(re.findall(r"(\w+)=(\d+)", line))
        if "fresh" not in d: 
            if not line.startswith(("group", "\n")): print(line.strip())
            continue
        name = line.split()[0]; op, order, fence, who, form, fields = name.split("_"); d = {k: int(v) for k, v in d.items()}
        key = ("load" if op[0] == "l" else "store", order, fence, who, "other warp's acquires" if d["how"] & 1 else "-", "gap" if d["gap"] else "-")
        for n, k in enumerate(("n", "fresh", "stale", "ahead", "mixed", "split", "torn", "timeouts")): sums[key][n] += d[k]
        wrong = d["n"] - d["fresh"]
        if wrong or d["timeouts"]: print(f"{name:32} copies={d['copies']} maps={d['maps']} bulk_ahead={d['bulk_ahead']} gap={d['gap']} how={d['how']} waited={d['waited']} n={d['n']} wrong={100 * wrong / max(d['n'], 1):.4f}% stale={d['stale']} ahead={d['ahead']} mixed={d['mixed']} split={d['split']} torn={d['torn']} timeouts={d['timeouts']}")
    print("-- sums: n fresh stale ahead mixed split torn timeouts")
    for key, v in sorted(sums.items()): print(" ".join(key), *v)
