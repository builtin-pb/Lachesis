#!/usr/bin/env python3
"""ours's runner: ours's run.py with gen2's sidecars and export2.py.

  run2.py build PROGDIR VERDICTS.tsv PTXAS OUTDIR [--launches N] [--names FILE] [--timeout-ms MS]
      CPU only. Picks the files analyze2.run_ok allows (clean, bad by a race alone, or a race witness with the rest
      of the search undecided; none judged to hang, undefined, leftover or refused, none whose hang search did not
      finish), exports each (export2.py), assembles it with PTXAS
      (-arch=sm_103a -O3; `jit` keeps the PTX for the driver), dumps its SASS, and writes OUTDIR/manifest.tsv.
  run2.py go OUTDIR BLINDRUN --budget SECONDS
      run.py's `go`: on the GPU, the manifest's programs not yet in OUTDIR/results.tsv, through blindrun.
"""
import json, os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import analyze2  # noqa: E402
import export2  # noqa: E402
import run  # noqa: E402


def build(progdir, vpath, ptxas, out, launches, names=None, tmo=5000):
    out = os.path.abspath(out)
    os.makedirs(out, exist_ok=True)
    v = run.verdicts(vpath)
    sel = sorted(n for n, t in v.items() if analyze2.run_ok(t))
    if names:
        want = set(open(names).read().split())
        sel = [n for n in sel if n in want]
    man = []
    for n in sel:
        p = json.load(open(os.path.join(progdir, n + ".json")))
        text, (g, b, c, ni) = export2.export(p)
        ptx = os.path.join(out, n + ".ptx")
        open(ptx, "w").write(text)
        if ptxas == "jit":
            mod = ptx
        else:
            mod = os.path.join(out, n + ".cubin")
            r = subprocess.run([ptxas, "-arch=sm_103a", "-O3", ptx, "-o", mod], capture_output=True, text=True)
            if r.returncode:
                open(os.path.join(out, n + ".ptxas-err"), "w").write(r.stderr)
                print(f"{n}\tPTXAS-FAIL\t{r.stderr.strip().splitlines()[0] if r.stderr.strip() else r.returncode}")
                continue
            sass = subprocess.run(["/usr/local/cuda-13.3/bin/cuobjdump", "-sass", mod], capture_output=True, text=True).stdout
            open(os.path.join(out, n + ".sass"), "w").write(sass)
        man.append(f"{n}\t{mod}\t{g}\t{b}\t{c}\t{launches}\t{tmo}\t{sum(map(ord, n)) * 7919 % 1000003}")
    open(os.path.join(out, "manifest.tsv"), "w").write("\n".join(man) + "\n")
    print(f"built {len(man)} of {len(sel)} runnable programs")


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[0] == "build":
        launches = int(a[a.index("--launches") + 1]) if "--launches" in a else 2000
        names = a[a.index("--names") + 1] if "--names" in a else None
        tmo = int(a[a.index("--timeout-ms") + 1]) if "--timeout-ms" in a else 5000
        build(a[1], a[2], a[3], a[4], launches, names, tmo)
    elif a[0] == "go":
        run.go(a[1], a[2], float(a[a.index("--budget") + 1]))
