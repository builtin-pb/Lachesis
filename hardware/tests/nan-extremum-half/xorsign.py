#!/usr/bin/env python3
"""The `.xorsign.abs` family of the NaN-extremum probe: `min` and `max` `.xorsign.abs`, with and without `.NaN`.

  xorsign.py seal                     write reference-xorsign.json from a fresh generation
  xorsign.py prepare OUT              write OUT/inputs.bin and OUT/kernel.ptx, check them against reference-xorsign.json
  xorsign.py audit SASS               audit the SASS (exit 1 unless every kernel passes)
  xorsign.py classify INPUTS ACTUAL   fit every lane to each rule (exit 1 if a result word was not written)
  xorsign.py dry-check OUT            synthetic outputs from each rule, through the CPU harness and the fit

The files have cases.py's layout and harness.cpp runs them. The cases are cases.py's over the format's finite values
and their negations, so every pair of signs occurs among the finite operands and beside every NaN.

Rules for one lane (a, b) with sign bits sa and sb, the operands flushed first under `.ftz` (S:12480, S:14268). With no
NaN, every rule gives the min or max of |a| and |b| with the sign sa ^ sb (S:12409-12417, S:14210-14217). A NaN in a or b:
  A  PTX's text (S:12419, S:12468, S:14219, S:14236, S:14352): under `.NaN` the canonical NaN, its sign untouched;
     without `.NaN`, one NaN gives the other operand's magnitude with the sign sa ^ sb (the NaN's sign counts) and two
     give any NaN. Without `.NaN` this is the model's reading (Front/Compute.lean, minMax).
  B  as A, but under `.NaN` the canonical NaN's sign set to sa ^ sb.
  C  the packed max block read literally (S:14373): the sign set to sa ^ sb only where a is not a NaN; under `.NaN`
     the canonical NaN with that sign where b alone is a NaN, untouched where a is; without `.NaN` b's magnitude
     unsigned where a is the NaN.
  D  as A, but without `.NaN` one NaN gives the other operand as it is: the NaN's sign does not count.
The canonical NaN is 0x7fff for f16 and bf16 (T1459) and 0x7fffffff for f32 (T1112, T1168).
"""

from __future__ import annotations

from pathlib import Path
import struct
import subprocess
import sys

import audit
import cases
import report

HERE = Path(__file__).resolve().parent
REFERENCE = HERE / "reference-xorsign.json"
RULES = "ABCD"
# (format, packed, .ftz): .ftz where PTX's syntax has it (S:12398, S:12530, S:14189-14190, S:14305-14306)
FORMS = [("f32", False, False), ("f32", False, True), ("f16", False, False), ("f16", False, True),
         ("bf16", False, False), ("f16", True, False), ("f16", True, True), ("bf16", True, False)]
# cases.py's instruction shape: name, PTX opcode, format, packed, extremum, NaN modifier
ALL = [(f"{ext}{'_ftz' * ftz}{'_nan' * nan}_xs_{fmt}{'x2' * packed}",
        f"{ext}{'.ftz' * ftz}{'.NaN' * nan}.xorsign.abs.{fmt}{'x2' * packed}", fmt, packed, ext, nan)
       for nan in (True, False) for ext in ("min", "max") for fmt, packed, ftz in FORMS]
INSTR = {i[0]: i for i in ALL}


def finite(fmt):
    """cases.FINITE and the negation of each."""
    top = 1 << (cases.LAYOUT[fmt][0] - 1)
    return list(dict.fromkeys(w ^ s for w in cases.FINITE[fmt] for s in (0, top)))


def cases_for(instr):
    fmt, packed = instr[2], instr[3]
    return (cases.packed_cases if packed else cases.scalar_cases)(fmt, finite(fmt))


def inputs_bytes():
    return cases.inputs_bytes(ALL, cases_for)


def ptx_text():
    return cases.PTX_HEADER + "".join(cases.kernel(i) for i in ALL)


def expect(rule, instr, a, b):
    """The lane's word under `rule`, or None for any NaN."""
    _, op, fmt, _, ext, nan = instr
    top = 1 << (cases.LAYOUT[fmt][0] - 1)
    na, nb = cases.is_nan(fmt, a), cases.is_nan(fmt, b)
    sign = (a ^ b) & top
    if ".ftz" in op:
        a, b = report.flush(fmt, a), report.flush(fmt, b)
    if not (na or nb):  # non-negative floats order as their words
        return (min if ext == "min" else max)(a & ~top, b & ~top) | sign
    flip = 0 if (rule in "AD" and nan) or (rule == "C" and na) else sign
    if nan:
        return report.ALLONES[fmt] | flip
    if na and nb:
        return None
    other = b if na else a
    return other if rule == "D" else (other & ~top) | flip


def lanes(instr, a, b, r):
    return report.lanes(instr, a, b, r if instr[3] or instr[2] == "f32" else r & 0xFFFF)


def unwritten(instr, r):
    return r == 0xDEADBEEF or (not instr[3] and instr[2] != "f32" and r > 0xFFFF)


def classify(inputs, actual, out=print):
    """Per instruction a FIT line: lanes by kind, misses per rule, the rules that fit every lane."""
    failures, fits = [], {}
    for instr, pairs, results in report.load(inputs, actual, INSTR):
        name, op, fmt = instr[0], instr[1], instr[2]
        kinds, miss, first, nanwords = {"finite": 0, "one NaN": 0, "two NaN": 0}, dict.fromkeys(RULES, 0), {}, {}
        bad = sum(unwritten(instr, r) for r in results)
        if bad:
            failures.append(f"{name}: {bad} words unwritten or out of range")
        for (a, b), r in zip(pairs, results):
            for _, la, lb, lr, _, _ in lanes(instr, a, b, r):
                n = cases.is_nan(fmt, la) + cases.is_nan(fmt, lb)
                kinds[("finite", "one NaN", "two NaN")[n]] += 1
                if n:
                    nanwords[lr] = nanwords.get(lr, 0) + 1
                for rule in RULES:
                    want = expect(rule, instr, la, lb)
                    if not (cases.is_nan(fmt, lr) if want is None else lr == want):
                        miss[rule] += 1
                        first.setdefault(rule, (la, lb, lr, want))
        fit = [rule for rule in RULES if not miss[rule]]
        fits[name] = fit
        d = lambda w: report.describe(fmt, w) if w is not None else "any NaN"
        out(f"FIT {op}: lanes {sum(kinds.values())} ({', '.join(f'{k} {v}' for k, v in kinds.items())}); "
            + "; ".join(f"{rule} misses {miss[rule]}" for rule in RULES) + f"; fits {''.join(fit) or 'none'}")
        out(f"    NaN-lane words {{{', '.join(f'{d(w)} x{c}' for w, c in sorted(nanwords.items()))}}}")
        for rule, (la, lb, lr, want) in sorted(first.items()):
            out(f"    first {rule} miss: a {d(la)} b {d(lb)} gave {d(lr)}, {rule} {d(want)}")
    for nan in (True, False):
        forms = [i[0] for i in ALL if i[5] == nan]
        for rule in RULES:
            held = [n for n in forms if rule in fits[n]]
            out(f"SUMMARY {'.NaN' if nan else 'without .NaN'}: rule {rule} fits every lane of {len(held)} of "
                f"{len(forms)} forms" + (f" (not {', '.join(INSTR[n][1] for n in forms if n not in held)})"
                                         if 0 < len(held) < len(forms) else ""))
    for f in failures:
        out(f"CONTROL FAIL {f}")
    out("CONTROLS " + ("FAIL" if failures else "PASS"))
    return not failures, fits


def audit_sass(path):
    """audit.check per kernel, which must also carry XORSIGN on its min/max; otherwise the sequence is printed."""
    parts = audit.FUNCTION.split(Path(path).read_text())
    bodies = dict(zip(parts[1::2], parts[2::2]))
    status = 0
    for instr in ALL:
        key = "k_" + instr[0]
        if key not in bodies:
            verdict, why = "FAIL", "kernel not in the SASS"
        else:
            verdict, why = audit.check(instr, bodies[key])
            ins = audit.instructions(bodies[key])
            found = [i for i in ins if i[2].split(".")[0] in audit.EXTREMUM]
            if verdict == "PASS" and not any("XORSIGN" in m for m in found[0][2].split(".")):
                verdict = "UNDECIDED"
                why += ": no XORSIGN modifier; between loads and store: " + "; ".join(
                    f"{i[2]} {', '.join(i[3])}" for i in ins
                    if max(j[0] for j in ins if j[2].startswith("LDG")) < i[0]
                    < min(j[0] for j in ins if j[2].startswith("STG")))
        print(f"{verdict:9s} {instr[1]:32s} {key}: {why}")
        status |= verdict != "PASS"
    print("AUDIT", "FAIL" if status else "PASS")
    return status


def synthetic(inputs, rule):
    """The output words `rule` predicts, any NaN as the canonical one."""
    out = bytearray()
    for name, pairs in cases.parse_inputs(inputs):
        instr = INSTR[name]
        fmt = instr[2]
        word = lambda a, b: (lambda w: report.ALLONES[fmt] if w is None else w)(expect(rule, instr, a, b))
        for a, b in pairs:
            out += struct.pack("<I", word(a & 0xFFFF, b & 0xFFFF) | word(a >> 16, b >> 16) << 16
                               if instr[3] else word(a, b))
    return bytes(out)


def dry_check(out_dir):
    """Each rule's synthetic output must fit that rule in every form, and another rule only where the two coincide:
    A and D under .NaN, A and B without it."""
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
        want = {n: {s for s in RULES if s == rule or {s, rule} == set("AD" if INSTR[n][5] else "AB")} for n in fits}
        right = ok and all(set(fits[n]) == want[n] for n in fits)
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
