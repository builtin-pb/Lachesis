#!/usr/bin/env python3
"""Extract the proved toy kernels' PTX texts from their Lean files, verbatim, and turn the toys' litmus programs into
PTX modules, mechanically. Usage: extract.py REPO OUTDIR. Writes OUTDIR/<name>.ptx and OUTDIR/manifest.json.

Lean texts: every `def <id> : String := "...` in the named files as they stand at commit `PROOFS`, Lean's string
escapes undone (`\\\\`, `\\"`, `\\n`, `\\t`), nothing else changed.

Litmus programs: one `.entry` named after the file. Each `decl` line becomes a module-scope `.visible` declaration (so
the host can find and reset it), each `local` line a declaration inside the entry, and thread 0 0's code the entry's
body; every other listed thread's code must be a single `bra` to a label of thread 0 0's code (checked), so every thread
of the launch runs that code, as the litmus file's threads do. Registers the code names (`%r<n>`, `%rd<n>`, `%p<n>`,
`%f<n>`) are declared as `.reg` arrays. `.version 9.0`, `.target sm_90`, `.address_size 64`, as the Lean texts.
"""
import json, os, re, subprocess, sys

PROOFS = "17e2c04c7b"  # the last commit that holds the toy kernels' proofs
LEAN = {  # file -> [(def name, program name)]
    "Lachesis/Proofs/Small/BarHandoff/Theorem.lean": [("text", "bar")],
    "Lachesis/Proofs/Small/BarHandoff/Twins.lean": [("textNoBar", "bar-nobar"), ("textSkip", "bar-skip")],
    "Lachesis/Proofs/Small/MbHandoff/Kernel.lean": [("text", "mb")],
    "Lachesis/Proofs/Small/MbHandoff/Twin.lean": [("textRelaxed", "mb-relaxed")],
    "Lachesis/Proofs/Small/RingKernel/Kernel.lean": [("text", "ring")],
    "Lachesis/Proofs/Small/LastArriver/Kernel.lean": [("text", "counter")],
    "Lachesis/Proofs/Small/CopyHandoff/Kernel.lean": [("text", "copy")],
}
LITMUS_GLOBS = [("litmus/mbarrier", "ring-kernel-"), ("litmus/async", "copy-kernel"), ("litmus/memory", "counter-kernel"),
                ("litmus/mbarrier", "mb-handoff-2d-block-races-bad")]


def lean_string(src, name):
    m = re.search(r"^def " + re.escape(name) + r" : String := \"", src, re.M)
    if not m:
        raise SystemExit(f"no def {name}")
    i, out = m.end(), []
    while True:
        c = src[i]
        if c == "\\":
            n = src[i + 1]
            out.append({"\\": "\\", '"': '"', "n": "\n", "t": "\t"}[n])
            i += 2
        elif c == '"':
            return "".join(out)
        else:
            out.append(c)
            i += 1


def litmus_module(path):
    name = os.path.basename(path)[:-len(".litmus")]
    meta, decls, locals_, threads, finals, cur = {}, [], [], {}, [], None
    for line in open(path):
        line = line.rstrip("\n")
        if line.startswith("  ") and cur is not None:
            threads[cur].append(line.strip())
            continue
        cur = None
        if not line.strip():
            continue
        key, _, rest = line.partition(" ")
        if key == "thread":
            cur = tuple(int(x) for x in rest.split())
            threads[cur] = []
        elif key == "decl":
            decls.append(rest)
        elif key == "local":
            locals_.append(rest)
        elif key == "final":
            finals.append(rest)
        else:
            meta[key] = rest
    first = min(threads)
    body = threads[first]
    labels = {l[:-1] for l in body if l.endswith(":")}
    for t, code in threads.items():
        if t == first:
            continue
        if len(code) != 1 or not re.fullmatch(r"bra (\w+);", code[0]) or code[0][4:-1] not in labels:
            raise SystemExit(f"{path}: thread {t} is not a bra to thread {first}'s code: {code}")
    code = "\n".join(body)
    regs = []
    for fam, ty in (("rd", ".b64"), ("r", ".b32"), ("p", ".pred"), ("f", ".f32")):
        ns = [int(x) for x in re.findall(r"%" + fam + r"(\d+)\b", code)]
        if ns:
            regs.append(f"\t.reg {ty} \t%{fam}<{max(ns) + 1}>;")
    other = set(re.findall(r"%([a-z_]+)\b", code)) - {"tid", "ntid", "ctaid", "nctaid"}
    if other:
        raise SystemExit(f"{path}: undeclared registers {other}")
    ptx = [".version 9.0", ".target sm_90", ".address_size 64", ""]
    ptx += [".visible " + d for d in decls]
    ptx += ["", f".visible .entry {name.replace('-', '_')}()", "{"] + regs + ["\t" + l for l in locals_] + [""]
    ptx += [("" if l.endswith(":") else "\t") + l for l in body] + ["}", ""]
    launch = {k: int(meta[k]) for k in ("grid", "block") if k in meta}
    return name, "\n".join(ptx), {"expect": meta.get("expect"), "program": meta.get("program"), "launch": launch,
                                 "finals": finals, "decls": decls, "source": path}


OBS = [  # (program, name of its observed copy)
    ("mb", "mb-obs"), ("mb-relaxed", "mb-relaxed-obs")]


def observed(text):
    """The mbarrier hand-off's text with each reader's loaded `%value` stored to global word `obs + 4 * %tid.x`: one
    added parameter, two added registers and five added lines after the load, nothing else changed (each edit checked
    to apply once). The text itself stores nothing to global memory, so its output is otherwise unobservable."""
    edits = [(".visible .entry mbar_handoff()", ".visible .entry mbar_handoff(.param .u64 obs)"),
             ("    .reg .b32 %id, %value;\n", "    .reg .b32 %id, %value;\n    .reg .b64 %oa, %ob;\n"),
             ("    ld.shared.u32 %value, [slot];\n",
              "    ld.shared.u32 %value, [slot];\n    ld.param.u64 %oa, [obs];\n    cvta.to.global.u64 %oa, %oa;\n"
              "    mul.wide.u32 %ob, %id, 4;\n    add.s64 %oa, %oa, %ob;\n    st.global.u32 [%oa], %value;\n")]
    for a, b in edits:
        if text.count(a) != 1:
            raise SystemExit(f"observed: {a!r} occurs {text.count(a)} times")
        text = text.replace(a, b)
    return text


def main():
    repo, out = sys.argv[1], sys.argv[2]
    os.makedirs(out, exist_ok=True)
    manifest = {}
    for f, defs in LEAN.items():
        src = subprocess.run(["git", "-C", repo, "show", f"{PROOFS}:{f}"], check=True, capture_output=True, text=True).stdout
        for d, nm in defs:
            text = lean_string(src, d)
            open(os.path.join(out, nm + ".ptx"), "w").write(text)
            manifest[nm] = {"source": f"{f}:{d}"}
            for base, obs in OBS:
                if base == nm:
                    open(os.path.join(out, obs + ".ptx"), "w").write(observed(text))
                    manifest[obs] = {"source": f"{f}:{d}, observed (extract.py's observed)"}
    for d, pre in LITMUS_GLOBS:
        for fn in sorted(os.listdir(os.path.join(repo, d))):
            if fn.startswith(pre) and fn.endswith(".litmus"):
                nm, text, meta = litmus_module(os.path.join(repo, d, fn))
                open(os.path.join(out, "lit-" + nm + ".ptx"), "w").write(text)
                manifest["lit-" + nm] = meta
    json.dump(manifest, open(os.path.join(out, "manifest.json"), "w"), indent=1)
    print(len(manifest), "programs")


main()
