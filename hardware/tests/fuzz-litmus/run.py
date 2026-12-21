#!/usr/bin/env python3
"""TRIFUZZ1's runner (README.md), TRIBLIND1's run.py with fuzzrun's manifest.

  run.py build GENDIR PTXAS RUNDIR [--launches N] [--jobs J]
      CPU only. Exports every program of GENDIR/runnable.txt (outcomes.py select) with export.py (TRIBLIND1's, with
      warps in a cluster's CTAs; harness v2, `spin_after_setup`), assembles it with PTXAS (-arch=sm_103a -O3), dumps its SASS and writes
      RUNDIR/manifest.tsv in fuzzrun's format (N launches each, default 2000; 5 s watchdog per batch of 32).
  run.py go RUNDIR FUZZRUN --budget SECONDS
      On the GPU: TRIBLIND1's `go` with fuzzrun for blindrun: runs the manifest's programs not yet in
      RUNDIR/results.tsv, restarting after a HANG or FAULT at the next program, until done or the budget is spent.
      fuzzrun writes RUNDIR/<name>.hist.
"""
import importlib.util, json, os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True  # importing TRIBLIND1's modules leaves no cache beside them


def _load(name, path):
    s = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


export = _load("fuzz_export", os.path.join(HERE, "export.py"))
tbrun = _load("triblind_run", os.path.join(HERE, "..", "triblind", "run.py"))


def build_one(gendir, ptxas, out, launches, n):
    p = json.load(open(os.path.join(gendir, "progs", n + ".json")))
    text, (g, b, c, ni) = export.export(p, spin_after_setup=True)
    ptx, mod = os.path.join(out, n + ".ptx"), os.path.join(out, n + ".cubin")
    open(ptx, "w").write(text)
    r = subprocess.run([ptxas, "-arch=sm_103a", "-O3", ptx, "-o", mod], capture_output=True, text=True)
    if r.returncode:
        open(os.path.join(out, n + ".ptxas-err"), "w").write(r.stderr)
        print(f"{n}\tPTXAS-FAIL\t{r.stderr.strip().splitlines()[0] if r.stderr.strip() else r.returncode}")
        return None
    sass = subprocess.run(["/usr/local/cuda-13.3/bin/cuobjdump", "-sass", mod], capture_output=True, text=True).stdout
    open(os.path.join(out, n + ".sass"), "w").write(sass)
    nout = sum(1 for t in p["threads"] for reg, _, _ in t["reads"] if reg is not None)
    assert not any(t["keep"] for t in p["threads"])  # outv holds the counted reads alone
    tm = [f"\t{m['global']}:{m['type']}:{','.join(map(str, m['dims']))}:{','.join(map(str, m['strides'])) or '-'}:"
          f"{','.join(map(str, m['box']))}" for m in p.get("tmaps", [])]   # fuzzrun's 12th field, one map at most
    assert len(tm) <= 1
    return (f"{n}\t{mod}\t{g}\t{b}\t{c}\t{launches}\t5000\t{sum(map(ord, n)) * 7919 % 1000003}\t{ni}\t{nout}\t"
            + (",".join(p["final_locs"]) or "-") + "".join(tm))


def build(gendir, ptxas, out, launches, jobs=1):
    """--jobs J (TRIFUZZ2): J programs exported and assembled at once; the manifest keeps runnable.txt's order."""
    import concurrent.futures
    out = os.path.abspath(out)
    os.makedirs(out, exist_ok=True)
    names = open(os.path.join(gendir, "runnable.txt")).read().split()
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        man = [m for m in ex.map(lambda n: build_one(gendir, ptxas, out, launches, n), names) if m]
    open(os.path.join(out, "manifest.tsv"), "w").write("\n".join(man) + "\n")
    print(f"built {len(man)} of {len(names)} runnable programs")


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[0] == "build":
        build(a[1], a[2], a[3], int(a[a.index("--launches") + 1]) if "--launches" in a else 2000,
              int(a[a.index("--jobs") + 1]) if "--jobs" in a else 1)
    elif a[0] == "go":
        tbrun.go(a[1], a[2], float(a[a.index("--budget") + 1]))
