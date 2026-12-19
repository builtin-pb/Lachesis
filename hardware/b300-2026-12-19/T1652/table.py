"""T1652's result table from go.sh outputs. Usage: python3 -I -B table.py RUN_DIR... > table.md
Per run, toolchain and shape: each arm's median per-round ratio over its adjacent PS batch (the harness's B) with
the order-statistic 95% interval, and RX over DF round by round, by cta2-whole's price.py statistics; the clock-event
reasons the bench's GPU samples carried; and the checks (every arm bitwise equal to PS, before and after timing).
"""
import csv, os, re, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "tests", "cta2-whole"))
from price import describe  # noqa: E402  (cta2-whole's statistics, not restated)

SHAPES = ("production", "f4k", "f8k", "witness")


def cell(d):
    return f"{d['median']:.4f} [{d['median_ci'][0]:.4f}, {d['median_ci'][1]:.4f}]"


def main(runs):
    print("| run | ptxas | shape | PS µs | RX | DF | R | CAL | RX over DF | reasons | checks |")
    print("|---|---|---|---|---|---|---|---|---|---|---|")
    for run in runs:
        for v in sorted((x for x in os.listdir(run) if re.fullmatch(r"\d+\.\d+\.\d+", x)), reverse=True):
            for shape in SHAPES:
                b = os.path.join(run, v, shape)
                rows = list(csv.DictReader(open(os.path.join(b, "timing.csv"))))
                ratio = {a: [float(r[f"{a}_us"]) / float(r[f"{a}_base_us"]) for r in rows] for a in ("R", "RX", "DF", "CAL")}
                ps = sorted(float(r["RX_base_us"]) for r in rows)[len(rows) // 2]
                rxdf = describe([x / y for x, y in zip(ratio["RX"], ratio["DF"])])
                reasons = set()
                for line in open(os.path.join(b, "gpu.csv")):
                    m = re.search(r"(0x[0-9a-fA-F]+)\s*$", line)
                    if m:
                        reasons.add(hex(int(m.group(1), 16)))
                checks = [l for l in open(os.path.join(b, "checks.txt")) if " ok=" in l]
                ok = "all ok, bitwise" if checks and all(l.rstrip().endswith("ok=1") for l in checks) and \
                    all("match=bitwise" in l for l in checks if not l.startswith("B ")) else "FAILED"
                print(f"| {os.path.basename(os.path.normpath(run))} | {v} | {shape} | {ps:.2f} | "
                      f"{cell(describe(ratio['RX']))} | {cell(describe(ratio['DF']))} | {cell(describe(ratio['R']))} | "
                      f"{cell(describe(ratio['CAL']))} | {cell(rxdf)} | {' '.join(sorted(reasons))} | {ok} ({len(checks)}) |")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit(__doc__)
    main(sys.argv[1:])
