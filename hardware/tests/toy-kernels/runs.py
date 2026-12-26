#!/usr/bin/env python3
"""ours's rows. Usage: runs.py SET VERSION BUILD OUT [TOYRUN]: run every row of SET (`right`, `soak`, `broken`, `delayed`, `traffic`; or one row, below) on
the cubins in BUILD (ptxas VERSION's builds of extract.py's PTX), writing OUT/<VERSION>/<row>.txt (toyrun's output,
with its command and exit code) and one summary line per row to stdout. Each row runs in its own process under a
`timeout` 30 s past toyrun's own per-batch watchdog."""
import json, os, re, subprocess, sys

S, VERSION, BUILD, OUT = sys.argv[1:5]
TOYRUN = sys.argv[5] if len(sys.argv) > 5 else "toyrun"
PTX = os.path.join(os.path.dirname(BUILD.rstrip("/")), "..", "ptx")


def rows_right():
    r = []
    for tr, k in ((0, 1), (1, 40)):  # traffic rows: launches / 40 (a launch beside the flood takes about 1.5 ms)
        for b in (1, 32, 33, 64, 256, 1024):
            r.append((f"bar-b{b}-t{tr}", "bar", ["--block", b, "--launches", 200000 // k, "--traffic", tr]))
        for b in (1, 2, 32, 33, 256, 1024):
            r.append((f"mb-b{b}-t{tr}", "mb", ["--block", b, "--launches", 200000 // k, "--traffic", tr]))
        for b in (2, 3, 33, 256, 1024):
            r.append((f"mbobs-b{b}-t{tr}", "mb-obs", ["--block", b, "--launches", 200000 // k, "--traffic", tr]))
        for b in (2, 3, 33, 128, 257, 1024):
            for n in (0, 1, 2, 3, 7, 64):
                r.append((f"ring-b{b}-n{n}-t{tr}", "ring", ["--block", b, "--n", n, "--launches", 20000 // k, "--traffic", tr]))
            r.append((f"ring-b{b}-n1000-t{tr}", "ring", ["--block", b, "--n", 1000, "--launches", 2000 // k, "--traffic", tr]))
        if tr == 0:
            for b in (2, 257, 1024):
                r.append((f"ring-b{b}-n100000-t0", "ring", ["--block", b, "--n", 100000, "--launches", 5, "--batch", 1, "--timeout", 30]))
        for g in (1, 2, 3, 64, 148, 1024, 4096):
            for b in (1, 32, 1024):
                n = 20000 if g <= 148 else 5000 if g <= 1024 else 2000
                r.append((f"counter-g{g}-b{b}-t{tr}", "counter",
                          ["--grid", g, "--block", b, "--launches", max(n // k, 50), "--batch", 64, "--traffic", tr]))
        for b in (1, 2, 4, 32, 256, 1024):
            r.append((f"copy-b{b}-t{tr}", "copy", ["--block", b, "--launches", 200000 // k, "--traffic", tr]))
        r.append((f"probe-b4-t{tr}", None, ["--kind", "probe", "--block", 4, "--launches", 20000 // k, "--traffic", tr]))
    return r


def rows_broken():
    """Twins that may race but neither hang nor fault (each checked by reading its code; the reader-parity-flipped ring
    twin, first put here, hung at its first launch: the reader's early arrive can complete empty's phase 0 before the
    producer's parity-1 wait, which then names the current phase; it moved to the empty-GPU set): first as their
    litmus files state them, then likelier (more pairs, more rounds, the writer or reader delayed, memory traffic)."""
    r = []
    for t in ("counter-kernel", "counter-kernel-atom-cta-scope", "counter-kernel-last-test-minus-two",
              "counter-kernel-nc-partial-load", "counter-kernel-no-acquire-fence", "counter-kernel-no-release-fence",
              "counter-kernel-release-fence-cta-scope", "ring-kernel-two-rounds", "ring-kernel-three-rounds",
              "ring-kernel-relaxed-full-arrive",
              "ring-kernel-three-rounds-reader-arrives-before-load", "ring-kernel-three-rounds-relaxed-empty-arrive",
              "copy-kernel", "copy-kernel-relaxed-wait"):
        r.append((f"lit-{t}", "lit-" + t, lit_args("lit-" + t) + ["--launches", 5000]))
    for b in (33, 64, 1024):
        r.append((f"bar-nobar-b{b}", "bar-nobar", ["--kind", "bar", "--block", b, "--launches", 200000]))
    for d in (200, 2000):
        r.append((f"bar-nobar-delay{d}-b33", f"bar-nobar-delay{d}", ["--kind", "bar", "--block", 33, "--launches", 20000]))
    for b in (2, 33, 1024):
        for tr in (0, 1):
            r.append((f"mb-relaxed-obs-b{b}-t{tr}", "mb-relaxed-obs", ["--kind", "mbobs", "--block", b, "--launches", 200000 // (1 + 39 * tr), "--traffic", tr]))
    for t in ("relaxed-full-arrive", "three-rounds-relaxed-empty-arrive", "three-rounds-reader-arrives-before-load",
              "three-rounds-reader-arrives-before-load-delay200", "three-rounds-reader-arrives-before-load-delay2000"):
        for b, n in ((2, 3), (2, 64), (33, 64), (1024, 64), (257, 1000)):
            r.append((f"twin-ring-{t}-b{b}-n{n}", f"twin-ring-kernel-{t}", ["--kind", "ring", "--block", b, "--n", n, "--launches", 20000 if n < 1000 else 2000]))
    for b in (2, 1024):
        r.append((f"twin-copy-relaxed-wait-b{b}", "twin-copy-kernel-relaxed-wait", ["--kind", "copy", "--block", b, "--launches", 200000]))
    for t in ("atom-cta-scope", "last-test-minus-two", "nc-partial-load", "no-acquire-fence", "no-release-fence",
              "release-fence-cta-scope"):
        for g, b, tr in ((2, 1, 0), (148, 32, 0), (4096, 32, 0), (2, 1, 1), (4096, 32, 1)):
            n = (20000 if g <= 148 else 2000) // (1 + 39 * tr)
            r.append((f"twin-counter-{t}-g{g}-b{b}-t{tr}", f"twin-counter-kernel-{t}", ["--kind", "counter", "--grid", g, "--block", b, "--launches", max(n, 50), "--batch", 64, "--traffic", tr]))
    return r


def rows_soak():
    """Long runs of typical launches, odd block sizes and the largest grid tried, beside and without traffic."""
    r = [("bar-b64-soak-t0", "bar", ["--block", 64, "--launches", 2000000]),
         ("bar-b999-soak-t0", "bar", ["--block", 999, "--launches", 200000]),
         ("mbobs-b33-soak-t0", "mb-obs", ["--block", 33, "--launches", 2000000]),
         ("mbobs-b999-soak-t0", "mb-obs", ["--block", 999, "--launches", 200000]),
         ("ring-b2-n100000-soak-t0", "ring", ["--block", 2, "--n", 100000, "--launches", 100, "--batch", 1, "--timeout", 30]),
         ("ring-b33-n64-soak-t0", "ring", ["--block", 33, "--n", 64, "--launches", 1000000]),
         ("ring-b1000-n7-soak-t0", "ring", ["--block", 1000, "--n", 7, "--launches", 200000]),
         ("counter-g148-b32-soak-t0", "counter", ["--grid", 148, "--block", 32, "--launches", 500000, "--batch", 64]),
         ("counter-g4096-b32-soak-t0", "counter", ["--grid", 4096, "--block", 32, "--launches", 20000, "--batch", 64]),
         ("counter-g65536-b1-soak-t0", "counter", ["--grid", 65536, "--block", 1, "--launches", 200, "--batch", 8]),
         ("copy-b32-soak-t0", "copy", ["--block", 32, "--launches", 2000000]),
         ("copy-b999-soak-t0", "copy", ["--block", 999, "--launches", 200000])]
    for row, prog, a in list(r):
        if "n100000" in row or "g65536" in row:
            continue
        n = int(a[a.index("--launches") + 1])
        b = list(a)
        b[b.index("--launches") + 1] = max(n // 40, 200)
        r.append((row.replace("-t0", "-t1"), prog, b + ["--traffic", 1]))
    return r


def rows_delayed():
    """The counter with CTA c's partial store delayed c * 2000 cycles: the right text (a control: the delay alone must
    break nothing) and four twins."""
    r = []
    for t in ("counter", "twin-counter-kernel-last-test-minus-two", "twin-counter-kernel-no-release-fence",
              "twin-counter-kernel-no-acquire-fence", "twin-counter-kernel-release-fence-cta-scope"):
        for g, b, n in ((2, 1, 20000), (3, 1, 20000), (148, 32, 2000)):
            r.append((f"{t}-ctadelay2000-g{g}-b{b}", f"{t}-ctadelay2000", ["--kind", "counter", "--grid", g, "--block", b, "--launches", n, "--batch", 64]))
    for c in (20000, 200000):  # the ring reader's load delayed after its early arrive, longer than the broken set's
        for b, n in ((2, 3), (2, 64), (33, 64)):
            r.append((f"twin-ring-three-rounds-reader-arrives-before-load-delay{c}-b{b}-n{n}", f"twin-ring-kernel-three-rounds-reader-arrives-before-load-delay{c}",
                      ["--kind", "ring", "--block", b, "--n", n, "--launches", 2000 if c == 20000 else 200]))
    for c in (2000, 20000):  # readers in warps 1 and up only; the ring itself so delayed is the control
        for t in ("ring", "twin-ring-kernel-three-rounds-reader-arrives-before-load"):
            for b, n in ((33, 3), (64, 3), (64, 64), (1024, 64)):
                r.append((f"{t}-warpdelay{c}-b{b}-n{n}", f"{t}-warpdelay{c}", ["--kind", "ring", "--block", b, "--n", n, "--launches", 2000]))
    return r


def rows_traffic():
    """The counter and its six twins beside the flood, longer than the broken set's 550 launches each."""
    r = []
    for t in ("counter", "last-test-minus-two", "no-release-fence", "no-acquire-fence", "release-fence-cta-scope",
              "atom-cta-scope", "nc-partial-load"):
        prog, name = ("counter", "counter-traffic") if t == "counter" else (f"twin-counter-kernel-{t}", f"twin-counter-{t}-traffic")
        for g, b, n in ((2, 1, 50000), (3, 1, 20000), (148, 32, 10000), (4096, 32, 1000)):
            r.append((f"{name}-g{g}-b{b}-t1", prog, ["--kind", "counter", "--grid", g, "--block", b, "--launches", n, "--batch", 64, "--traffic", 1]))
    return r

KIND = {"bar": "bar", "mb": "mb", "mb-obs": "mbobs", "ring": "ring", "counter": "counter", "copy": "copy"}


def lit_args(name):
    """A litmus program's launch, globals and finals, from extract.py's manifest."""
    m = json.load(open(os.path.join(PTX, "manifest.json")))[name]
    a = ["--kind", "lit", "--entry", name[4:].replace("-", "_"), "--grid", m["launch"].get("grid", 1),
         "--block", m["launch"].get("block", 1)]
    for d in m["decls"]:
        nm = d.split()[-1].split("[")[0].rstrip(";") if "=" not in d else d.split("=")[0].split()[-1].split("[")[0]
        if "=" in d:
            a += ["--set", nm + "=" + d.split("{")[1].split("}")[0].replace(" ", "")]
        else:
            a += ["--zero", nm]
    for f in m["finals"]:
        a += ["--final", f.replace(" ", "")]
    return a


ORDER = ["13.3", "13.0", "13.1", "13.2"]  # the order right.sh runs the versions in


def sass(version, prog):
    """The cubin's SASS without addresses and comments, or None."""
    f = os.path.join(os.path.dirname(BUILD.rstrip("/")), version, prog + ".sass")
    if not os.path.exists(f):
        return None
    return [re.sub(r"/\*[0-9a-f]*\*/", "", l).split(";")[0].strip() for l in open(f) if re.search(r"/\*[0-9a-f]{4}\*/", l)]


def same_as_earlier(prog):
    """An earlier version (in ORDER) whose build of prog has the same SASS: running it again would run the same code."""
    if prog is None or VERSION not in ORDER:
        return None
    mine = sass(VERSION, prog)
    for v in ORDER[:ORDER.index(VERSION)]:
        if mine is not None and sass(v, prog) == mine:
            return v
    return None


def run(row, prog, args):
    os.makedirs(os.path.join(OUT, VERSION), exist_ok=True)
    same = same_as_earlier(prog)
    if same:
        print(VERSION, row, "skipped: SASS identical to", same, flush=True)
        return
    cmd = [TOYRUN] + ([] if prog is None else ["--cubin", os.path.join(BUILD, prog + ".cubin")])
    if prog in KIND and "--kind" not in args:
        cmd += ["--kind", KIND[prog]]
    cmd += [str(x) for x in args]
    tmo = 30
    if "--timeout" in args:
        tmo += int(args[args.index("--timeout") + 1])
    try:
        p = subprocess.run(["timeout", str(600 + tmo), *cmd], capture_output=True, text=True)
        out, rc = p.stdout, p.returncode
    except Exception as e:  # noqa
        out, rc = str(e), -1
    open(os.path.join(OUT, VERSION, row + ".txt"), "w").write(" ".join(cmd) + "\n" + out + f"exit {rc}\n")
    res = [l for l in out.splitlines() if l.startswith(("RESULT", "HANG", "FAULT"))]
    print(VERSION, row, rc, res[-1] if res else "(no result)", flush=True)


if S == "right":
    for row, prog, args in rows_right():
        run(row, prog, args)
elif S == "soak":
    for row, prog, args in rows_soak():
        run(row, prog, args)
elif S == "delayed":
    for row, prog, args in rows_delayed():
        run(row, prog, args)
elif S == "traffic":
    for row, prog, args in rows_traffic():
        run(row, prog, args)
elif S == "broken":
    for row, prog, args in rows_broken():
        run(row, prog, args)
elif S.startswith("lit:"):  # lit:<program>:<launches>[:extra args...]
    _, name, n, *extra = S.split(":")
    run(name + (("-" + "-".join(extra).replace("--", "")) if extra else ""), name,
        lit_args(name) + ["--launches", n] + [x for e in extra for x in e.split("=", 1)])
else:  # a single row: <row>:<program>:<toyrun args, space separated>
    row, prog, args = S.split(":", 2)
    run(row, prog or None, args.split())
