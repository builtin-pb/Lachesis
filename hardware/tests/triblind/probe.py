#!/usr/bin/env python3
"""ours's harness probe: does the harness let a program's threads overlap?

usage: probe.py PROGDIR NAMES... --out DIR [--v2] [--launches N]

For each named program, one module per counted read: every other read and every final left out, this read counted
against the largest value its location is written (the plain result "saw the other thread's write", not the cycle's
outcome). A count of 0 or of every instance means the threads ran one after the other in every instance; a mixed
count means they overlapped. Names `p<number>r<thread><read>`. Writes DIR/manifest.tsv for blindrun.
"""
import copy, json, os, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import export  # noqa: E402

PTXAS = "/usr/local/cuda-13.3/bin/ptxas"


def main():
    a = sys.argv[1:]
    out = os.path.abspath(a[a.index("--out") + 1])
    launches = int(a[a.index("--launches") + 1]) if "--launches" in a else 400
    v2 = "--v2" in a
    flags = {"--out", "--launches"}
    names = [x for i, x in enumerate(a[1:], 1) if not x.startswith("--") and a[i - 1] not in flags]
    os.makedirs(out, exist_ok=True)
    man = []
    for n in names:
        p = json.load(open(os.path.join(a[0], n + ".json")))
        for ti, t in enumerate(p["threads"]):
            for ri, rd in enumerate(t["reads"]):
                if not rd[0]:
                    continue
                q = copy.deepcopy(p)
                for t2 in q["threads"]:
                    for rd2 in t2["reads"]:
                        rd2[1] = None
                q["threads"][ti]["reads"][ri][1] = max(p["locvals"][rd[2]])
                q["finals"] = []
                name = f"p{n[1:]}r{ti}{ri}"
                q["name"] = name
                text, (g, b, c, ni) = export.export(q, v2)
                ptx, mod = os.path.join(out, name + ".ptx"), os.path.join(out, name + ".cubin")
                open(ptx, "w").write(text)
                subprocess.run([PTXAS, "-arch=sm_103a", "-O3", ptx, "-o", mod], check=True)
                man.append(f"{name}\t{mod}\t{g}\t{b}\t{c}\t{launches}\t5000\t{sum(map(ord, name)) * 7919 % 1000003}")
    open(os.path.join(out, "manifest.tsv"), "w").write("\n".join(man) + "\n")
    print(len(man), "probes")


if __name__ == "__main__":
    main()
