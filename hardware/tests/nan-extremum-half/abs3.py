#!/usr/bin/env python3
"""The three-source `.abs` family of the NaN-extremum probe: `min` and `max` `{.ftz}{.NaN}.abs.f32 d, a, b, c`.

  abs3.py seal                     write reference-abs3.json from a fresh generation
  abs3.py prepare OUT              write OUT/inputs.bin and OUT/kernel.ptx, check them against reference-abs3.json
  abs3.py audit SASS               check each kernel is one FMNMX3 with the form's modifiers (exit 1 otherwise)
  abs3.py classify INPUTS ACTUAL   fit every row to each rule (exit 1 if a result word was not written)
  abs3.py dry-check OUT            synthetic outputs from each rule, through the CPU harness and the fit

Inputs have cases.py's layout with three words per case and the magic NANX0003; harness.cpp runs them. Instructions: the
eight `.abs` forms (`min`, `max`, with and without `.ftz` and `.NaN`, S:12399, S:12531) and as controls the same eight
without `.abs`. Cases (f32): every triple of nine finite words (1.0, -2.5, -0.5, +0, -0, +inf, -inf, the largest
subnormal and the negative subnormal of least magnitude), so signed zeros, infinities, subnormals and the largest and smallest
magnitude negative occur in each position; each of the probe's twelve NaNs in each position beside every pair of 1.0,
-2.5, -0, -inf; each ordered pair of NaNs in each two positions beside -2.5 and beside -0; and 144 NaN triples
(n_i, n_j, n_(i+j mod 12)), each NaN in each position and every pair of NaNs in every two positions.

Rules for a row (a, b, c), the sources flushed to the zero of their sign first under `.ftz` (S:12480). `pick` is PTX's
two-input min or max (S:12422-12454): -0 below +0; without `.NaN` a NaN gives way to the other source and two give a NaN;
under `.NaN` any NaN gives the canonical NaN 0x7fffffff (T1112, T1168). A NaN in a rule's result is "any NaN" without
`.NaN`. Without `.abs` every rule is the left fold pick(pick(a, b), c), the model's reading (`Float.Arith.pick`).
  A  PTX's text (S:12409, S:12419, S:12456-12470): pick(pick(|a|, |b|), |c|).
  B  the absolute value of the plain three-way result: |pick(pick(a, b), c)|, a NaN left a NaN.
  C  `.abs` of a and b only ("both input arguments", S:12409): pick(pick(|a|, |b|), c).
  D  `.abs` ignored: pick(pick(a, b), c).
"""

from __future__ import annotations

from pathlib import Path
import re
import struct
import subprocess
import sys

import audit
import cases
import report

HERE = Path(__file__).resolve().parent
REFERENCE = HERE / "reference-abs3.json"
MAGIC = b"NANX0003"
RULES = "ABCD"
SIGN, MAG, CANON = 0x80000000, 0x7FFFFFFF, report.ALLONES["f32"]
# cases.py's instruction shape: name, PTX opcode, format, packed, extremum, NaN modifier
ALL = [(f"{ext}{'_ftz' * ftz}{'_nan' * nan}{'_abs' * ab}3_f32", f"{ext}{'.ftz' * ftz}{'.NaN' * nan}{'.abs' * ab}.f32",
        "f32", False, ext, nan)
       for ab in (True, False) for nan in (True, False) for ext in ("min", "max") for ftz in (False, True)]
INSTR = {i[0]: i for i in ALL}
FINITE = [0x3F800000, 0xC0200000, 0xBF000000, 0x00000000, 0x80000000, 0x7F800000, 0xFF800000, 0x007FFFFF, 0x80000001]
BESIDE = [0x3F800000, 0xC0200000, 0x80000000, 0xFF800000]
NANS = cases.nans("f32")


def is_nan(w):
    return w is None or cases.is_nan("f32", w)


def cases_for(instr):
    f, n = FINITE, NANS
    out = [(f"fin/{x:x}/{y:x}/{z:x}", x, y, z) for x in f for y in f for z in f]
    for pos in range(3):
        out += [(f"nan@{pos}/{x:x}/{y:x}/{z:x}", *t) for x in n for y in BESIDE for z in BESIDE
                for t in [tuple((x, y, z)[(k - pos) % 3] for k in range(3))]]
    for fin in range(3):
        out += [(f"fin@{fin}/{x:x}/{y:x}/{z:x}", *t) for x in (0xC0200000, 0x80000000) for y in n for z in n
                for t in [tuple((x, y, z)[(k - fin) % 3] for k in range(3))]]
    out += [(f"nan3/{x:x}/{y:x}/{n[(i + j) % 12]:x}", x, y, n[(i + j) % 12]) for i, x in enumerate(n) for j, y in enumerate(n)]
    return out


def inputs_bytes():
    out = bytearray(MAGIC + struct.pack("<I", len(ALL)))
    for instr in ALL:
        cs = cases_for(instr)
        out += instr[0].encode().ljust(32, b"\0") + struct.pack("<I", len(cs))
        for _, a, b, c in cs:
            out += struct.pack("<III", a, b, c)
    return bytes(out)


def parse_inputs(data):
    """[(name, [(a, b, c), ...])] from an input file."""
    assert data[:8] == MAGIC, "bad magic"
    (count,) = struct.unpack_from("<I", data, 8)
    pos, out = 12, []
    for _ in range(count):
        name = data[pos:pos + 32].rstrip(b"\0").decode()
        (n,) = struct.unpack_from("<I", data, pos + 32)
        pos += 36
        out.append((name, [struct.unpack_from("<III", data, pos + 12 * i) for i in range(n)]))
        pos += 12 * n
    assert pos == len(data), "trailing bytes"
    return out


def kernel(instr):
    name, op = instr[0], instr[1]
    return f"""
.visible .entry k_{name}(.param .u64 pa, .param .u64 pb, .param .u64 pc, .param .u64 po, .param .u32 pn)
{{
    .reg .pred %p;
    .reg .b32 %n, %t, %c, %d;
    .reg .b64 %a, %b, %e, %r, %off;
    .reg .f32 %x, %y, %w, %z;
    ld.param.u64 %a, [pa];
    ld.param.u64 %b, [pb];
    ld.param.u64 %e, [pc];
    ld.param.u64 %r, [po];
    ld.param.u32 %n, [pn];
    cvta.to.global.u64 %a, %a;
    cvta.to.global.u64 %b, %b;
    cvta.to.global.u64 %e, %e;
    cvta.to.global.u64 %r, %r;
    mov.u32 %t, %tid.x;
    mov.u32 %c, %ctaid.x;
    mov.u32 %d, %ntid.x;
    mad.lo.u32 %t, %c, %d, %t;
    setp.ge.u32 %p, %t, %n;
    @%p ret;
    mul.wide.u32 %off, %t, 4;
    add.u64 %a, %a, %off;
    add.u64 %b, %b, %off;
    add.u64 %e, %e, %off;
    add.u64 %r, %r, %off;
    ld.global.f32 %x, [%a];
    ld.global.f32 %y, [%b];
    ld.global.f32 %w, [%e];
    {op} %z, %x, %y, %w;
    st.global.f32 [%r], %z;
    ret;
}}
"""


def ptx_text():
    return cases.PTX_HEADER + "".join(kernel(i) for i in ALL)


def key(w):
    """An order on non-NaN words with -0 below +0."""
    return -(w & MAG) - 1 if w & SIGN else w


def pick(hi, nan, x, y):
    if is_nan(x) or is_nan(y):
        return CANON if nan else None if is_nan(x) and is_nan(y) else y if is_nan(x) else x
    return x if (key(x) >= key(y)) == hi else y


def expect(rule, instr, a, b, c):
    """The row's word under `rule`, or None for any NaN."""
    op, ext, nan = instr[1], instr[4], instr[5]
    a, b, c = (report.flush("f32", w) if ".ftz" in op else w for w in (a, b, c))
    if ".abs" not in op:
        rule = "D"
    mag = lambda w: w if is_nan(w) else w & MAG
    if rule in "AC":
        a, b = mag(a), mag(b)
    if rule == "A":
        c = mag(c)
    d = pick(ext == "max", nan, pick(ext == "max", nan, a, b), c)
    return mag(d) if rule == "B" and d != CANON else d


def kind(a, b, c):
    return ("finite", "one NaN", "two NaN", "three NaN")[sum(map(is_nan, (a, b, c)))]


def nan_relation(w, srcs):
    """How a NaN result word relates to the row's NaN sources."""
    nan_srcs = [s for s in srcs if is_nan(s)]
    if w == CANON:
        return "canonical"
    if w in nan_srcs:
        return f"source {'abc'[srcs.index(w)]} as it is"
    if w in [s & MAG for s in nan_srcs]:
        return f"source {'abc'[[s & MAG for s in srcs].index(w)]} with its sign cleared"
    return "other"


def classify(inputs, actual, out=print):
    """Per instruction a FIT line: rows by kind, misses per rule, the rules that fit every row."""
    words = struct.unpack(f"<{len(actual) // 4}I", actual)
    failures, fits, pos = [], {}, 0
    blocks = parse_inputs(inputs)
    if sum(len(t) for _, t in blocks) != len(words):
        sys.exit("output size does not match inputs")
    d = lambda w: "any NaN" if w is None else f"0x{w:08x}"
    for name, triples in blocks:
        instr, results = INSTR[name], words[pos:pos + len(triples)]
        pos += len(triples)
        kinds, miss, first, nanwords, rel = {}, dict.fromkeys(RULES, 0), {}, {}, {}
        bad = sum(r == 0xDEADBEEF for r in results)
        if bad:
            failures.append(f"{name}: {bad} words unwritten")
        for (a, b, c), r in zip(triples, results):
            k = kind(a, b, c)
            kinds[k] = kinds.get(k, 0) + 1
            if is_nan(r):
                nanwords[r] = nanwords.get(r, 0) + 1
                rr = f"{k}: {nan_relation(r, (a, b, c))}"
                rel[rr] = rel.get(rr, 0) + 1
            for rule in RULES:
                want = expect(rule, instr, a, b, c)
                if not (is_nan(r) if want is None else r == want):
                    miss[rule] += 1
                    first.setdefault(rule, (a, b, c, r, want))
        fit = [rule for rule in RULES if not miss[rule]]
        fits[name] = fit
        out(f"FIT {instr[1]}: rows {len(triples)} ({', '.join(f'{k} {v}' for k, v in kinds.items())}); "
            + "; ".join(f"{rule} misses {miss[rule]}" for rule in RULES) + f"; fits {''.join(fit) or 'none'}")
        out(f"    NaN results {{{', '.join(f'{d(w)} x{n}' for w, n in sorted(nanwords.items()))}}}; "
            f"{{{', '.join(f'{k} x{n}' for k, n in sorted(rel.items()))}}}")
        for rule, (a, b, c, r, want) in sorted(first.items()):
            out(f"    first {rule} miss: a {d(a)} b {d(b)} c {d(c)} gave {d(r)}, {rule} {d(want)}")
    for ab in (True, False):
        forms = [i[0] for i in ALL if (".abs" in i[1]) == ab]
        for rule in RULES:
            held = [n for n in forms if rule in fits[n]]
            out(f"SUMMARY {'.abs' if ab else 'without .abs'}: rule {rule} fits every row of {len(held)} of {len(forms)} forms"
                + (f" (not {', '.join(INSTR[n][1] for n in forms if n not in held)})" if 0 < len(held) < len(forms) else ""))
    for f in failures:
        out(f"CONTROL FAIL {f}")
    out("CONTROLS " + ("FAIL" if failures else "PASS"))
    return not failures, fits


def audit_sass(path):
    """Per kernel the instructions between its last load and its store. PASS: one FMNMX3 between them, unpredicated,
    with FTZ iff `.ftz` and NAN iff `.NaN`, three register sources, each |R| iff `.abs`, and selector PT (min) or !PT (max);
    UNDECIDED otherwise (read the printed sequence)."""
    parts = audit.FUNCTION.split(Path(path).read_text())
    bodies = dict(zip(parts[1::2], parts[2::2]))
    status = 0
    for instr in ALL:
        key_ = "k_" + instr[0]
        if key_ not in bodies:
            print(f"MISSING   {instr[1]:24s} {key_}")
            status = 1
            continue
        ins = audit.instructions(bodies[key_])
        loads = [i[0] for i in ins if i[2].startswith("LDG")]
        stores = [i[0] for i in ins if i[2].startswith("STG")]
        between = [i for i in ins if loads and stores and max(loads) < i[0] < min(stores)]
        ext = [i for i in ins if i[2].split(".")[0].startswith(("FMNMX", "FMAX", "FMIN"))]
        want = ".".join(["FMNMX3"] + ["FTZ"] * (".ftz" in instr[1]) + ["NAN"] * instr[5])
        reg = r"\|R\d+\|" if ".abs" in instr[1] else r"R\d+"
        ok = (len(ext) == 1 and not ext[0][1] and ext[0][2] == want and len(ext[0][3]) == 5
              and re.fullmatch(r"R\d+", ext[0][3][0]) and all(re.fullmatch(reg, x) for x in ext[0][3][1:4])
              and ext[0][3][4] == ("PT" if instr[4] == "min" else "!PT")
              and len(loads) >= 3 and stores and max(loads) < ext[0][0] < min(stores))
        status |= not ok
        print(f"{'PASS' if ok else 'UNDECIDED':9s} {instr[1]:24s} {key_}: {len(loads)} LDG; "
              + "; ".join(f"{(i[1] or '').strip()} {i[2]} {', '.join(i[3])}".strip() for i in between) + " ; STG")
    print("AUDIT", "FAIL" if status else "PASS")
    return status


def synthetic(inputs, rule):
    out = bytearray()
    for name, triples in parse_inputs(inputs):
        for a, b, c in triples:
            w = expect(rule, INSTR[name], a, b, c)
            out += struct.pack("<I", CANON if w is None else w)
    return bytes(out)


def dry_check(out_dir):
    """Each rule's synthetic output must fit that rule in every `.abs` form and every rule without `.abs`."""
    out_dir = Path(out_dir)
    inputs = (out_dir / "inputs.bin").read_bytes()
    spec, inputs2, ptx2 = report.fresh(sys.modules[__name__])
    assert inputs == inputs2 and (out_dir / "kernel.ptx").read_bytes() == ptx2, "generator output differs between runs"
    report.check_reference(inputs, ptx2, REFERENCE)
    print("determinism: a second generation is byte-identical; inputs.bin sha256", spec["files"]["inputs.bin"])
    failed = 0
    for rule in RULES:
        path = out_dir / f"synthetic-{rule}.bin"
        path.write_bytes(synthetic(inputs, rule))
        subprocess.run([str(out_dir / "harness"), str(out_dir / "inputs.bin"), str(path)],
                       check=True, stdout=subprocess.DEVNULL)
        lines = []
        ok, fits = classify(inputs, path.read_bytes(), out=lines.append)
        right = ok and all(fits[n] == (list(RULES) if ".abs" not in INSTR[n][1] else [rule]) for n in fits)
        failed += not right
        print(f"== synthetic {rule}: {'OK' if right else 'WRONG'}")
        for line in lines:
            if line.startswith(("SUMMARY", "CONTROL")):
                print("     ", line)
    print("dry-check", "FAILED" if failed else "passed", f"({len(RULES)} synthetic outputs)")
    sys.exit(1 if failed else 0)


def main():
    argv = sys.argv[1:]
    arity = {"seal": 0, "prepare": 1, "audit": 1, "classify": 2, "dry-check": 1}
    if not argv or argv[0] not in arity or len(argv) != arity[argv[0]] + 1:
        sys.exit(__doc__)
    me = sys.modules[__name__]
    if argv[0] == "seal":
        report.seal(me, REFERENCE)
    elif argv[0] == "prepare":
        report.prepare(argv[1], me, REFERENCE)
    elif argv[0] == "audit":
        sys.exit(audit_sass(argv[1]))
    elif argv[0] == "classify":
        ok, _ = classify(Path(argv[1]).read_bytes(), Path(argv[2]).read_bytes())
        sys.exit(0 if ok else 1)
    else:
        dry_check(argv[1])


if __name__ == "__main__":
    main()
