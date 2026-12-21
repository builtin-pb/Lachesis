#!/usr/bin/env python3
"""TRIFUZZ1's model side (README.md): the litmus files asked of `evtchk`, and what its marks say.

  outcomes.py pre GENDIR
      GENDIR/pre/<name>.litmus for every generated program: the program with every read `_`, no `final`, `expect
      allowed`. Its verdict decides whether the program runs (`select`) and checks the `reads` length rule: one answer
      per load or atomic (`red` included, answered `_`), an mbarrier wait loop none.
  outcomes.py select GENDIR
      Reads GENDIR/pre-marks.tsv (model.sh's output over GENDIR/pre) into GENDIR/runnable.txt: the programs judged
      clean or bad by a race alone within the time limit, as TRIBLIND1's run.py picks them (never one judged to hang,
      undefined, leftover, undecided or refused, nor one without a mark). A runnable program whose all-`_` outcome
      is not admitted breaks the length rule: listed in GENDIR/length.txt, not run.
  outcomes.py files GENDIR RUNDIR
      For every RUNDIR/<name>.hist (fuzzrun) line, RUNDIR/outcomes/<name>-o<k>.litmus: the program, `expect allowed`,
      one `reads` line per thread with counted reads (the observed values in program order, `_` for a `red`) and one
      `final` line per global of the program (its observed final word).
  outcomes.py cal GENDIR
      GENDIR/cal/<name>.litmus for every runnable cycle: the program, `expect allowed`, its own outcome (each counted
      read's `want`, `_` where it has none, and each final's `want`). Marked by model.sh into GENDIR/cal-marks.tsv,
      it calibrates the harness: `summary` counts the cycles whose outcome the model admits that the machine showed.
  outcomes.py summary GENDIR RUNDIR
      Reads RUNDIR/outcome-marks.tsv (model.sh over RUNDIR/outcomes) and RUNDIR/results.tsv into RUNDIR/summary.txt
      (per program: its fuzzrun line, then each distinct outcome with its count and mark), RUNDIR/fails.txt (every
      outcome the machine showed and the model forbids: a candidate soundness bug) and RUNDIR/open.txt (every other
      outcome not marked PASS, such as a FAIL whose verdict is UNDECIDED: the search gave up or left some reads
      untried, so it forbids nothing). It also checks the histogram against the GPU's own count of the program's
      outcome (fuzzrun's c0): their disagreement would mean the host reads the stored registers in another order than
      export.py's `check`.
"""
import json, os, re, sys


def program(gendir, n):
    return open(os.path.join(gendir, "progs", n + ".litmus")).read(), json.load(open(os.path.join(gendir, "progs", n + ".json")))


def reads_lines(p, values=None):
    """`reads` lines: thread i's counted reads in program order; `values` the observed ones (None: all `_`)."""
    out, it = [], iter(values or [])
    for i, t in enumerate(p["threads"]):
        if not t["reads"]:
            continue
        ans = ["_" if reg is None or values is None else str(next(it)) for reg, _, _ in t["reads"]]
        out.append(f"reads {i} " + " ".join(ans))
    return out


def marks(path):
    """model.sh's lines: MARK FILE EXPECTATION VERDICT ...; by file stem."""
    m = {}
    for l in open(path):
        f = l.rstrip("\n").split("\t")
        if len(f) >= 4 and f[1].endswith(".litmus"):
            m[os.path.basename(f[1])[:-7]] = (f[0], f[3])
    return m


def pre(gendir):
    d = os.path.join(gendir, "pre")
    os.makedirs(d, exist_ok=True)
    names = sorted(f[:-7] for f in os.listdir(os.path.join(gendir, "progs")) if f.endswith(".litmus"))
    for n in names:
        text, p = program(gendir, n)
        open(os.path.join(d, n + ".litmus"), "w").write(text + "expect allowed\n" + "".join(l + "\n" for l in reads_lines(p)))
    print(f"{len(names)} files in {d}")


def select(gendir):
    m = marks(os.path.join(gendir, "pre-marks.tsv"))
    run, length, tally = [], [], {}
    missing = sum(f.endswith(".litmus") and f[:-7] not in m for f in os.listdir(os.path.join(gendir, "pre")))
    if missing:
        tally["no mark"] = missing
    for n, (mark, verdict) in sorted(m.items()):
        prog = verdict.split(", outcome")[0]
        key = "undecided" if "time limit" in verdict else "clean" if prog == "clean" else "race" if prog == "bad [race]" else prog
        tally[key] = tally.get(key, 0) + 1
        if key in ("clean", "race"):
            (run if "outcome admitted" in verdict else length).append(n)
    open(os.path.join(gendir, "runnable.txt"), "w").write("".join(n + "\n" for n in run))
    open(os.path.join(gendir, "length.txt"), "w").write("".join(n + "\n" for n in length))
    print(f"runnable {len(run)}, length-rule failures {len(length)}; program verdicts: "
          + ", ".join(f"{k} {v}" for k, v in sorted(tally.items(), key=lambda kv: -kv[1])))


def hist(rundir, n):
    return [list(map(int, l.split())) for l in open(os.path.join(rundir, n + ".hist")) if l.strip()]


def files(gendir, rundir):
    d = os.path.join(rundir, "outcomes")
    os.makedirs(d, exist_ok=True)
    count = 0
    for h in sorted(f for f in os.listdir(rundir) if f.endswith(".hist")):
        n = h[:-5]
        text, p = program(gendir, n)
        nr = sum(1 for t in p["threads"] for reg, _, _ in t["reads"] if reg is not None)
        for k, row in enumerate(hist(rundir, n)):
            vals = row[1:]
            assert len(vals) == nr + len(p["final_locs"]), (n, row)
            L = ["expect allowed"] + reads_lines(p, vals[:nr])
            L += [f"final {g} = {v}" for g, v in zip(p["final_locs"], vals[nr:])]
            open(os.path.join(d, f"{n}-o{k}.litmus"), "w").write(text + "".join(l + "\n" for l in L))
            count += 1
    print(f"{count} outcome files in {d}")


def cal(gendir):
    d = os.path.join(gendir, "cal")
    os.makedirs(d, exist_ok=True)
    n = 0
    for name in open(os.path.join(gendir, "runnable.txt")).read().split():
        text, p = program(gendir, name)
        if p["kind"] != "cycle":
            continue
        L, it = ["expect allowed"], iter([w for t in p["threads"] for reg, w, _ in t["reads"] if reg is not None])
        for i, t in enumerate(p["threads"]):
            if t["reads"]:
                L.append(f"reads {i} " + " ".join("_" if reg is None else ("_" if (w := next(it)) is None else str(w)) for reg, _, _ in t["reads"]))
        L += [f"final {f['name']} = {f['want']}" for f in p["finals"]]
        open(os.path.join(d, name + ".litmus"), "w").write(text + "".join(l + "\n" for l in L))
        n += 1
    print(f"{n} cycle outcomes in {d}")


def target(p, row, nr):
    """Whether a histogram row shows the program's own outcome (its reads' `want` and its finals; export.py's c0)."""
    wants = [w for t in p["threads"] for reg, w, _ in t["reads"] if reg is not None]
    finals = dict(zip(p["final_locs"], row[1 + nr:]))
    return all(w is None or w == v for w, v in zip(wants, row[1:1 + nr])) and all(finals[f["name"]] == f["want"] for f in p["finals"])


def summary(gendir, rundir):
    m = marks(os.path.join(rundir, "outcome-marks.tsv"))
    res = {}
    for l in open(os.path.join(rundir, "results.tsv")):
        if l.strip() and not l.startswith("#"):
            res[l.split("\t")[0]] = l.rstrip("\n")
    out, fails, opens, tally, c0bad = [], [], [], {}, []
    for n in sorted(res):
        out.append(res[n])
        if not os.path.exists(os.path.join(rundir, n + ".hist")):
            continue
        _, p = program(gendir, n)
        nr = sum(1 for t in p["threads"] for reg, _, _ in t["reads"] if reg is not None)
        rows = hist(rundir, n)
        # the host's histogram against the GPU's own count of the program's outcome (blindrun's c0)
        if sum(r[0] for r in rows if target(p, r, nr)) != int(res[n].split("\t")[3]):
            c0bad.append(n)
        for k, row in enumerate(rows):
            f = f"{n}-o{k}"
            mark, verdict = m.get(f, ("MISSING", ""))
            if mark == "FAIL" and "outcome forbidden" not in verdict:
                mark = "FAIL-OPEN"
            tally[mark] = tally.get(mark, 0) + 1
            out.append(f"  o{k}\t{row[0]}\treads {' '.join(map(str, row[1:1 + nr]))}\tfinal {' '.join(map(str, row[1 + nr:]))}\t{mark}\t{verdict}")
            if mark != "PASS":
                (fails if mark == "FAIL" else opens).append(
                    f"{os.path.join(rundir, 'outcomes', f + '.litmus')}\t{row[0]} instances\t{mark}\t{verdict}")
    calm = os.path.join(gendir, "cal-marks.tsv")
    cal_line = ""
    if os.path.exists(calm):
        cm = marks(calm)
        adm = [n for n, (mk, v) in cm.items() if mk == "PASS" and n in res]
        seen = [n for n in adm if int(res[n].split("\t")[3]) > 0]
        cal_line = f"; calibration: {len(seen)} of {len(adm)} run cycles whose outcome the model admits shown"
    head = (f"programs run {len(res)}, distinct outcomes {sum(tally.values())}; marks "
            + ", ".join(f"{k} {v}" for k, v in sorted(tally.items()))
            + f"; histogram disagrees with c0 in {len(c0bad)}" + (f" ({' '.join(c0bad)})" if c0bad else "") + cal_line)
    open(os.path.join(rundir, "summary.txt"), "w").write(head + "\n" + "\n".join(out) + "\n")
    open(os.path.join(rundir, "fails.txt"), "w").write("".join(l + "\n" for l in fails))
    open(os.path.join(rundir, "open.txt"), "w").write("".join(l + "\n" for l in opens))
    print(head + f"; forbidden outcomes seen in {os.path.join(rundir, 'fails.txt')}, others not PASS in open.txt")


ACCESS = re.compile(r"(ld|st|atom|red)((?:\.(?:weak|relaxed|acquire|release|acq_rel|volatile|cta|cluster|gpu|sys))*)\.global"
                    r"(?:\.(add|exch|cas))?\.[ub]32 (?:(%r\d+), )?\[(%rd\d+)\](?:, (\d+))?(?:, (\d+))?;")
MEMBAR = {"cta": "cta", "gl": "gpu", "sys": "sys"}


def ptx8_program(p, decls):
    """The program in TRICHKMEM1's `check/ptx8.py` input (a reading of PTX's memory-model chapter written apart from
    the model), or None when it uses what that reading leaves out (barriers, mbarriers, shared memory). `atom` and
    `red` without `.sem` are `.relaxed`, without a scope `.gpu` (S:27292–27299, S:27720–27727); `membar` is `fence.sc`
    at the scope its level names (S:27074–27076). A grid program's CTAs are in no cluster: CTA i is
    put at 2i, so the comparison's clusters of two hold one thread each."""
    threads, places = [], []
    for t in p["threads"]:
        regs, ops = {}, []
        for l in t["body"]:
            if m := re.fullmatch(r"mov\.u64 (%rd\d+), (\w+);", l):
                regs[m[1]] = m[2]
            elif m := re.fullmatch(r"fence\.(sc|acq_rel)\.(cta|cluster|gpu|sys);", l):
                ops.append({"kind": "fence", "sem": m[1], "scope": m[2]})
            elif m := re.fullmatch(r"membar\.(cta|gl|sys);", l):
                ops.append({"kind": "fence", "sem": "sc", "scope": MEMBAR[m[1]]})
            elif m := ACCESS.fullmatch(l):
                q = m[2].split(".")[1:]
                sem = next((x for x in q if x not in ("cta", "cluster", "gpu", "sys")), "relaxed" if m[1] in ("atom", "red") else "weak")
                op = {"kind": m[3] if m[1] == "atom" else m[1], "loc": regs[m[5]], "sem": sem,
                      "scope": next((x for x in q if x in ("cta", "cluster", "gpu", "sys")), "gpu"), "space": "global"}
                if m[1] == "red":
                    op["kind"] = "red"
                if op["kind"] == "cas":
                    op["compare"], op["value"] = int(m[6]), int(m[7])
                elif m[6] is not None:
                    op["value"] = int(m[6])
                ops.append(op)
            else:
                return None
        threads.append(ops)
        g = {"cta": (0, 0, t["tid"] // 32), "cluster": (0, t["cta"], t["tid"] // 32), "grid": (t["cta"], 2 * t["cta"], 0)}
        c, cta, w = g[p["placement"]]
        places.append({"cluster": c, "cta": cta, "warp": w, "gpu": 0})
    return {"threads": threads, "places": places,
            "locations": {n: {"size": 4, "initial": v, "space": "global"} for n, v in decls.items()}}


def ptx8(gendir):
    """GENDIR/ptx8.jsonl: `{"name", "program"}` for every generated program `ptx8_program` covers, the input of
    TRICHKMEM1's `check/compare.py --corpus file`."""
    rows, skipped = [], 0
    for n in sorted(f[:-5] for f in os.listdir(os.path.join(gendir, "progs")) if f.endswith(".json")):
        text, p = program(gendir, n)
        decls = {m[1]: int(m[2] or 0) for m in re.finditer(r"^decl \.global (?:\.align \d+ )?\.u32 (\w+)(?: = (\d+))?;", text, re.M)}
        if re.search(r"^local ", text, re.M) or (q := ptx8_program(p, decls)) is None:
            skipped += 1
            continue
        rows.append(json.dumps({"name": n, "program": q}))
    open(os.path.join(gendir, "ptx8.jsonl"), "w").write("".join(r + "\n" for r in rows))
    print(f"{len(rows)} programs in {os.path.join(gendir, 'ptx8.jsonl')}, {skipped} not covered")


if __name__ == "__main__":
    a = sys.argv[1:]
    {"pre": pre, "select": select, "cal": cal, "files": files, "summary": summary, "ptx8": ptx8}[a[0]](*a[1:])
