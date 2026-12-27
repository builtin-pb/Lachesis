"""Report complete quiet rounds of the CSV emitted by timing.cu, in microseconds."""
import statistics
import sys


def spread(xs):
    qs = statistics.quantiles(xs, n=10, method="inclusive")
    return qs[0], statistics.median(xs), qs[-1]


def report(names, rounds):
    def stats(xs):
        lo, med, hi = spread(xs)
        return f"{med:.3f} [{lo:.3f},{hi:.3f}]"
    cols = dict(zip(names, zip(*rounds)))
    lows = [spread(xs)[0] for xs in cols.values()]
    kept = [row for row in rounds if all(abs(x - p) <= .02*p for x, p in zip(row, lows))]
    gap = max(statistics.median(xs) - p for xs, p in zip(cols.values(), lows))
    print(f"{len(kept)} of {len(rounds)} rounds within 2% of each p10, largest median-p10 {gap:.3f}")
    if gap > 1 or len(kept) < 2:
        print("no quiet price")
        return
    quiet = dict(zip(names, zip(*kept)))
    for name, xs in quiet.items():
        print(name, stats(xs))
    comparisons = [(a, "shipped") for a in names if a != "shipped"]
    comparisons += [(a, "ordinary") for a in ("normal-sum", "once", "twice", "serial", "warp", "gate")]
    comparisons += [(a, "today") for a in ("normal-sum", "ordinary")]
    comparisons += [(a, "weak") for a in ("release", "acquire", "ordinary")]
    comparisons += [("ordinary-relaxed", "coherent"), ("weak", "ordinary-relaxed")]
    comparisons += [("serial", "warp"), ("gate", "warp"), ("gate", "serial"), ("source", "serial"), ("source", "ordinary")]
    for a, b in comparisons:
        if a in quiet and b in quiet:
            print(a, "-", b, stats([x-y for x, y in zip(quiet[a], quiet[b])]))


for path in sys.argv[1:]:
    with open(path) as f:
        for line in f:
            if line.startswith("rows="):
                print(path, line.split()[0])
                n = int(line.split("samples=")[1].split()[0])
            if line.startswith("round,"):
                names = line.rstrip().split(",")[1:]
                rows = []
                for i in range(n):
                    index, *values = next(f).split(",")
                    assert int(index) == i and len(values) == len(names)
                    rows.append(list(map(float, values)))
                report(names, rows)
