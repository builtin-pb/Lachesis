#!/usr/bin/env python3
"""ours's runner.

  run.py build PROGDIR VERDICTS.tsv PTXAS OUTDIR [--launches N] [--names FILE] [--spin-after-setup]
      CPU only. Picks the programs the checker called clean or bad by a race alone (none judged to hang, undefined,
      leftover, undecided or refused is run), exports each (export.py), assembles it with PTXAS (-arch=sm_103a -O3; `jit` keeps the PTX for
      the driver), dumps its SASS, and writes OUTDIR/manifest.tsv. --spin-after-setup: harness v2 (export.py).
  run.py go OUTDIR BLINDRUN --budget SECONDS [--seed S]
      On the GPU: runs the manifest's programs not yet in OUTDIR/results.tsv through blindrun, restarting after a HANG
      or FAULT at the next program, until done or the budget is spent. Resumable.
"""
import json, os, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import export  # noqa: E402


def verdicts(path):
    v = {}
    for line in open(path):
        p = line.rstrip("\n").split("\t")
        v[p[0]] = p[5] if len(p) > 5 else " ".join(p[2:])
    return v


def build(progdir, vpath, ptxas, out, launches, names=None, spin_after_setup=False):
    out = os.path.abspath(out)
    os.makedirs(out, exist_ok=True)
    v = verdicts(vpath)
    # run only programs that cannot hang or be undefined: clean, or bad by a race alone (analyze.py's rules)
    sel = sorted(n for n, t in v.items() if t.startswith("clean") or t.startswith("bad [race],"))
    if names:
        want = set(open(names).read().split())
        sel = [n for n in sel if n in want]
    man = []
    for n in sel:
        p = json.load(open(os.path.join(progdir, n + ".json")))
        text, (g, b, c, ni) = export.export(p, spin_after_setup)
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
        man.append(f"{n}\t{mod}\t{g}\t{b}\t{c}\t{launches}\t5000\t{sum(map(ord, n)) * 7919 % 1000003}")
    open(os.path.join(out, "manifest.tsv"), "w").write("\n".join(man) + "\n")
    print(f"built {len(man)} of {len(sel)} clean programs")


def go(out, blindrun, budget):
    t0 = time.time()
    man = [l.split("\t") for l in open(os.path.join(out, "manifest.tsv")).read().split("\n") if l.strip()]
    res = os.path.join(out, "results.tsv")
    done = set()
    if os.path.exists(res):
        done = {l.split("\t")[0] for l in open(res) if l.strip() and not l.startswith("#")}
    todo = [m for m in man if m[0] not in done]
    while todo and time.time() - t0 < budget:
        sub = os.path.join(out, "manifest.part.tsv")
        # a batch small enough to stay inside the budget
        open(sub, "w").write("\n".join("\t".join(m) for m in todo[:40]) + "\n")
        left = max(30, int(budget - (time.time() - t0)))
        try:
            r = subprocess.run([blindrun, sub], capture_output=True, text=True, timeout=left,
                               env=dict(os.environ, CUDA_MODULE_LOADING="EAGER"))
            outtxt, code = r.stdout, r.returncode
        except subprocess.TimeoutExpired as e:
            outtxt, code = (e.stdout or b"").decode() if isinstance(e.stdout, bytes) else (e.stdout or ""), -9
        lines = [l for l in outtxt.split("\n") if l.strip()]
        with open(res, "a") as f:
            for l in lines:
                f.write(l + "\n")
        got = {l.split("\t")[0] for l in lines if not l.startswith("#")}
        if code == -9:
            break
        todo = [m for m in todo if m[0] not in got]
        if code in (3, 4) and todo:
            # the program that hung or faulted printed its line; go on with the rest
            continue
    print(f"done {len(man) - len(todo)} of {len(man)} in {time.time() - t0:.0f} s")


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[0] == "build":
        launches = int(a[a.index("--launches") + 1]) if "--launches" in a else 2000
        names = a[a.index("--names") + 1] if "--names" in a else None
        build(a[1], a[2], a[3], a[4], launches, names, "--spin-after-setup" in a)
    elif a[0] == "go":
        go(a[1], a[2], float(a[a.index("--budget") + 1]))
