#!/usr/bin/env python3
"""Prepare, classify and dry-check the NaN-extremum half-format probe.

  report.py seal                       write reference.json from a fresh generation
  report.py prepare OUT                write OUT/inputs.bin and OUT/kernel.ptx, check them against reference.json
  report.py classify INPUTS ACTUAL     classify a run's output words (exit 1 on a control failure)
  report.py dry-check OUT              synthetic outputs for each hypothesis, run through the CPU harness and classify

Hypotheses for a NaN-modifier min/max result when an input lane is NaN:
  H1  one fixed word, positive, all exponent and fraction bits set (0x7fff for f16 and bf16)
  H2  one other fixed word (0x7e00 f16, 0x7fc0 bf16, a negative word, ...)
  H3  not one word: depends on payload, sign, operand position or the other lane
"""

from __future__ import annotations

from hashlib import sha256
from pathlib import Path
import json
import struct
import subprocess
import sys

import cases

HERE = Path(__file__).resolve().parent
REFERENCE = HERE / "reference.json"
ALLONES = {"f16": 0x7FFF, "bf16": 0x7FFF, "f32": 0x7FFFFFFF}
CANON = {"f16": 0x7E00, "bf16": 0x7FC0, "f32": 0x7FC00000}
INSTR = {i[0]: i for i in cases.ALL}
# (scalar, packed) pairs whose NaN results are compared lane by lane
PAIRS = [("min_nan_f16", "min_nan_f16x2"), ("max_nan_f16", "max_nan_f16x2"),
         ("min_nan_bf16", "min_nan_bf16x2"), ("max_nan_bf16", "max_nan_bf16x2"),
         ("min_ftz_nan_f16", "min_ftz_nan_f16x2")]


def digest(data):
    return sha256(data).hexdigest()


def fresh(family=cases):
    """A family (this module's cases, or xorsign) has ALL, cases_for, inputs_bytes and ptx_text."""
    inputs, ptx = family.inputs_bytes(), family.ptx_text().encode()
    return {"files": {"inputs.bin": digest(inputs), "kernel.ptx": digest(ptx)},
            "cases": {i[0]: len(family.cases_for(i)) for i in family.ALL}}, inputs, ptx


def seal(family=cases, reference=REFERENCE):
    spec, inputs, _ = fresh(family)
    spec2, inputs2, _ = fresh(family)
    assert spec == spec2 and inputs == inputs2, "generation is not deterministic"
    reference.write_text(json.dumps(spec, indent=2) + "\n")
    print(reference.name, spec["files"])


def check_reference(inputs, ptx, reference=REFERENCE):
    spec = json.loads(reference.read_text())
    got = {"inputs.bin": digest(inputs), "kernel.ptx": digest(ptx)}
    bad = [k for k in got if spec["files"][k] != got[k]]
    if bad:
        sys.exit(f"{reference.name} mismatch for {', '.join(bad)}: regenerate or investigate the generator")
    print(f"{reference.name}: inputs.bin and kernel.ptx hashes match")


def prepare(out, family=cases, reference=REFERENCE):
    out = Path(out)
    _, inputs, ptx = fresh(family)
    check_reference(inputs, ptx, reference)
    (out / "inputs.bin").write_bytes(inputs)
    (out / "kernel.ptx").write_bytes(ptx)


# ---- value model -------------------------------------------------------------------------

def value(fmt, w):
    if fmt == "f16":
        return struct.unpack("<e", struct.pack("<H", w))[0]
    if fmt == "bf16":
        return struct.unpack("<f", struct.pack("<I", w << 16))[0]
    return struct.unpack("<f", struct.pack("<I", w))[0]


def flush(fmt, w):
    """`.ftz`'s flush of an element (S:14268): a subnormal becomes the zero of its sign."""
    width, inf, _, frac = cases.LAYOUT[fmt]
    if w & inf == 0 and w & frac:
        return w & (1 << (width - 1))
    return w


def lanes(instr, a, b, r):
    """[(lane, a, b, r, other_a, other_b)] for one case; scalar cases have one lane."""
    if not instr[3]:
        return [(0, a, b, r, None, None)]
    m = 0xFFFF
    return [(0, a & m, b & m, r & m, a >> 16, b >> 16), (1, a >> 16, b >> 16, r >> 16, a & m, b & m)]


def describe(fmt, w):
    return f"0x{w:0{cases.LAYOUT[fmt][0] // 4}x}"


# ---- the synthetic models --------------------------------------------------------------

def model_lane(instr, a, b, other_nan, mode):
    folded = instr[0].startswith("fold_")
    _, _, fmt, _, ext, nanmod = instr
    na, nb = cases.is_nan(fmt, a), cases.is_nan(fmt, b)
    if na or nb:
        if not nanmod:  # plain: the other operand; two NaNs, the first
            return b if na and not nb else a
        if mode == "folddiff" and folded:
            return CANON[fmt]
        if fmt == "f32":
            return CANON[fmt] if mode == "badctl" else ALLONES[fmt]
        if mode == "H2":
            return CANON[fmt]
        if mode == "H3":
            return (a if na else b) | cases.LAYOUT[fmt][2]
        if mode == "H3lane" and other_nan:
            return CANON[fmt]
        return ALLONES[fmt]
    if "ftz" in instr[0]:
        a, b = flush(fmt, a), flush(fmt, b)
    x, y = value(fmt, a), value(fmt, b)
    return a if (x <= y) == (ext == "min") else b


def model_outputs(inputs, mode):
    out = bytearray()
    for name, pairs in cases.parse_inputs(inputs):
        instr = INSTR[name]
        fmt = instr[2]
        for a, b in pairs:
            if mode == "badplain" and not instr[5] and any(
                    cases.is_nan(fmt, x) for x in (a & 0xFFFF, b & 0xFFFF, a >> 16, b >> 16)):
                out += struct.pack("<I", ALLONES[fmt])
            elif instr[3]:
                lo = model_lane(instr, a & 0xFFFF, b & 0xFFFF,
                                cases.is_nan(fmt, a >> 16) or cases.is_nan(fmt, b >> 16), mode)
                hi = model_lane(instr, a >> 16, b >> 16,
                                cases.is_nan(fmt, a & 0xFFFF) or cases.is_nan(fmt, b & 0xFFFF), mode)
                out += struct.pack("<I", lo | hi << 16)
            else:
                out += struct.pack("<I", model_lane(instr, a, b, False, mode))
    return bytes(out)


# ---- classification --------------------------------------------------------------------

def load(inputs, actual, instr=INSTR):
    words = struct.unpack(f"<{len(actual) // 4}I", actual)
    blocks, pos = [], 0
    for name, pairs in cases.parse_inputs(inputs):
        blocks.append((instr[name], pairs, words[pos:pos + len(pairs)]))
        pos += len(pairs)
    if pos != len(words):
        sys.exit("output size does not match inputs")
    return blocks


def classify(inputs, actual, out=print):
    failures, verdicts, nan_results, scalar_map, packed_map, folds = [], {}, {}, {}, {}, []
    for instr, pairs, results in load(inputs, actual):
        name, _, fmt, packed, ext, nanmod = instr
        if name.startswith("fold_"):
            folds.append((instr, pairs, results))
            continue
        width = cases.LAYOUT[fmt][0]
        nanset, groups, one_nan_bad, one_nan, two_nan = {}, {}, 0, 0, {}
        finite_bad = unwritten = 0
        for (a, b), r in zip(pairs, results):
            if (not packed and width == 16 and r > 0xFFFF) or (fmt == "f32" and r == 0xDEADBEEF):
                unwritten += 1
            for lane, la, lb, lr, oa, ob in lanes(instr, a, b, r if packed or fmt == "f32" else r & 0xFFFF):
                na, nb = cases.is_nan(fmt, la), cases.is_nan(fmt, lb)
                if not na and not nb:
                    if "ftz" in name:
                        la, lb = flush(fmt, la), flush(fmt, lb)
                    x, y = value(fmt, la), value(fmt, lb)
                    if lr not in (la, lb) or value(fmt, lr) != (min if ext == "min" else max)(x, y):
                        finite_bad += 1
                elif nanmod:
                    nanset.setdefault(lr, []).append((lane, la, lb, oa, ob))
                    groups.setdefault((lane, la, lb), set()).add(lr)
                    if packed:
                        packed_map.setdefault((name, la, lb), set()).add(lr)
                    else:
                        scalar_map[(name, la, lb)] = lr
                elif na != nb:
                    one_nan += 1
                    one_nan_bad += lr != (lb if na else la)
                else:
                    two_nan[lr] = two_nan.get(lr, 0) + 1
        if finite_bad:
            failures.append(f"{name}: {finite_bad} finite lanes did not return the min/max operand")
        if unwritten:
            failures.append(f"{name}: {unwritten} words unwritten or out of range")
        if not nanmod:
            out(f"CONTROL {name}: one-NaN lanes {one_nan}, not the other operand {one_nan_bad}; "
                f"two-NaN results {{{', '.join(f'{describe(fmt, k)} x{v}' for k, v in sorted(two_nan.items()))}}}")
            if one_nan_bad:
                failures.append(f"{name}: plain {ext} with one NaN returned a non-operand word in {one_nan_bad} lanes")
            continue
        words = sorted(nanset)
        if fmt == "f32":
            out(f"CONTROL {name}: NaN results {[describe(fmt, w) for w in words]} (expected ['0x7fffffff'])")
            if words != [0x7FFFFFFF]:
                failures.append(f"{name}: f32 NaN result is not 0x7fffffff")
            continue
        lane_dep = sum(len(v) > 1 for v in groups.values()) if packed else 0
        hyp, verdict = hypothesis(fmt, words, nanset, lane_dep, packed)
        nan_results[name] = (hyp, words, lane_dep)
        verdicts[name] = verdict
        out(f"VERDICT {name}: {verdict}")
    for scalar, packed in PAIRS:
        if scalar in verdicts and packed in verdicts:
            mine = [(a, b, r) for (n, a, b), r in scalar_map.items() if n == scalar]
            diff = sum(1 for a, b, r in mine if packed_map.get((packed, a, b), {r}) != {r})
            out(f"AGREE {scalar} vs {packed}: {'yes' if not diff else 'NO'} "
                f"({diff} of {len(mine)} scalar NaN cases differ from some packed lane)")
    fold_results = fold_report(folds, verdicts, scalar_map, packed_map, failures, out)
    for fmt in ("f16", "bf16"):
        kinds = {(h, tuple(w)) for n, (h, w, _) in nan_results.items() if INSTR[n][2] == fmt}
        if len(kinds) == 1:
            h, w = next(iter(kinds))
            out(f"SUMMARY {fmt}: every NaN-modifier instruction gives {h}"
                + (f", {describe(fmt, w[0])}" if len(w) == 1 else ""))
        elif kinds:
            out(f"SUMMARY {fmt}: instructions differ: " + "; ".join(
                f"{n} {h}" for n, (h, _, _) in sorted(nan_results.items()) if INSTR[n][2] == fmt))
    for f in failures:
        out(f"CONTROL FAIL {f}")
    out("CONTROLS " + ("FAIL" if failures else "PASS"))
    return not failures, nan_results, verdicts, fold_results


def hypothesis(fmt, words, nanset, lane_dep, packed):
    width = cases.LAYOUT[fmt][0]
    if len(words) == 1 and words[0] == ALLONES[fmt]:
        return "H1", f"H1 fixed {describe(fmt, words[0])}"
    if len(words) == 1:
        w, sign = words[0], "negative" if words[0] >> (width - 1) else "positive"
        note = "canonical quiet NaN" if w == CANON[fmt] else ("all-ones" if w & 0x7FFF == 0x7FFF else "")
        return "H2", f"H2 fixed {describe(fmt, w)} ({sign}{', ' + note if note else ''})"
    return "H3", f"H3 {len(words)} distinct words " + describe_h3(fmt, nanset, lane_dep, packed)


def fold_report(folds, verdicts, scalar_map, packed_map, failures, out):
    """Folded (immediate-operand) results beside the run-time verdict of the same instruction."""
    res, byfmt = {}, {}
    for instr, pairs, results in folds:
        name, _, fmt, packed, _, _ = instr
        base = name[5:]
        nanset, diff, total = {}, 0, 0
        for (a, b), r in zip(pairs, results):
            if (not packed and fmt != "f32" and r > 0xFFFF) or r == 0xDEADBEEF:
                failures.append(f"{name}: unwritten or out-of-range folded word")
                continue
            for lane, la, lb, lr, oa, ob in lanes(instr, a, b, r if packed or fmt == "f32" else r & 0xFFFF):
                if not (cases.is_nan(fmt, la) or cases.is_nan(fmt, lb)):
                    continue
                nanset.setdefault(lr, []).append((lane, la, lb, oa, ob))
                run = packed_map.get((base, la, lb)) if packed else {scalar_map[(base, la, lb)]}
                total += 1
                diff += run is not None and lr not in run
        words = sorted(nanset)
        if fmt == "f32":
            hyp, text = ("H1" if words == [0x7FFFFFFF] else "other"), ", ".join(describe(fmt, w) for w in words)
        else:
            hyp, text = hypothesis(fmt, words, nanset, 0, packed)
        run_text = verdicts.get(base, "f32 run-time control (0x7fffffff expected)" if fmt == "f32" else "?")
        agree = diff == 0
        res[name] = (hyp, words, agree)
        byfmt.setdefault(fmt, []).append(agree)
        out(f"FOLDED {base}: {text}; run-time {run_text}; agree {'yes' if agree else 'NO'} "
            f"({diff} of {total} NaN lanes differ from the run-time result)")
    for fmt, flags in byfmt.items():
        out(f"FOLD SUMMARY {fmt}: folded results agree with the run-time ones in {sum(flags)} of {len(flags)} "
            f"instructions" + ("" if all(flags) else " (FOLDED DIFFERS)"))
    return res


def describe_h3(fmt, nanset, lane_dep, packed):
    quiet = cases.LAYOUT[fmt][2]
    n = sum(len(v) for v in nanset.values())
    pas = quiet_pass = neg = 0
    for r, cs in nanset.items():
        for _, la, lb, _, _ in cs:
            ins = [x for x in (la, lb) if cases.is_nan(fmt, x)]
            pas += r in ins
            quiet_pass += r in [x | quiet for x in ins]
            neg += r >> 15 & 1
    text = (f"(NaN lanes {n}: result equals a NaN input {pas}, equals a NaN input with the quiet bit set "
            f"{quiet_pass}, has the sign bit {neg}")
    if packed:
        text += f"; lane-input groups whose result depends on the other lane {lane_dep}"
    return text + ")"


# ---- dry check -------------------------------------------------------------------------

def dry_check(out_dir):
    out_dir = Path(out_dir)
    inputs, ptx = (out_dir / "inputs.bin").read_bytes(), (out_dir / "kernel.ptx").read_bytes()
    spec, inputs2, ptx2 = fresh()
    assert inputs == inputs2 and ptx == ptx2, "generator output differs between runs"
    check_reference(inputs, ptx)
    print("determinism: a second generation is byte-identical; inputs.bin sha256", spec["files"]["inputs.bin"])
    # mode -> (controls pass, expected hypothesis for scalar and for packed NaN instructions)
    expect = {"folddiff": (True, "H1", "H1"), "H1": (True, "H1", "H1"), "H2": (True, "H2", "H2"), "H3": (True, "H3", "H3"),
              "H3lane": (True, "H1", "H3"), "badctl": (False, "H1", "H1"), "badplain": (False, "H1", "H1")}
    failed = 0
    for mode, (controls, scalar_h, packed_h) in expect.items():
        actual = model_outputs(inputs, mode)
        path = out_dir / f"synthetic-{mode}.bin"
        path.write_bytes(actual)
        subprocess.run([str(out_dir / "harness"), str(out_dir / "inputs.bin"), str(path)],
                       check=True, stdout=subprocess.DEVNULL)
        lines = []
        ok, results, verdicts, folded = classify(inputs, actual, out=lines.append)
        right = ok == controls and all(results[n][0] == (packed_h if INSTR[n][3] else scalar_h) for n in results)
        if mode == "H3lane":
            right = right and all((results[n][2] > 0) == INSTR[n][3] for n in results)
        else:
            right = right and all(results[n][2] == 0 for n in results)
        if mode == "H2":
            right = right and verdicts["min_nan_f16"].startswith("H2 fixed 0x7e00") \
                and verdicts["max_nan_bf16x2"].startswith("H2 fixed 0x7fc0")
        if mode == "folddiff":  # run-time H1, folded 0x7e00/0x7fc0/0x7fc00000: differs everywhere
            right = right and all(not agree for *_, agree in folded.values()) and folded["fold_min_nan_f16"][0] == "H2"
        else:
            right = right and all(agree for *_, agree in folded.values())
            if mode in ("H1", "H2"):
                right = right and all(folded[f"fold_{n}"][:2] == results[n][:2] for n in results)
        failed += not right
        print(f"== synthetic {mode}: {'OK' if right else 'WRONG'}: controls {'PASS' if ok else 'FAIL'}; "
              f"min_nan_f16: {verdicts['min_nan_f16'][:60]}; min_nan_bf16x2: {verdicts['min_nan_bf16x2'][:60]}")
        for line in lines:
            if line.startswith(("CONTROL FAIL", "AGREE min_nan_f16 ", "FOLDED min_nan_f16x2", "FOLD SUMMARY")) and mode in ("folddiff", "H1") or line.startswith("CONTROL FAIL") or (mode == "H3lane" and line.startswith("SUMMARY")):
                print("     ", line)
    print("dry-check", "FAILED" if failed else "passed", f"({len(expect)} synthetic outputs)")
    sys.exit(1 if failed else 0)


def main():
    argv = sys.argv[1:]
    arity = {"seal": 0, "prepare": 1, "classify": 2, "dry-check": 1}
    if not argv or argv[0] not in arity or len(argv) != arity[argv[0]] + 1:
        sys.exit(__doc__)
    if argv[0] == "seal":
        seal()
    elif argv[0] == "prepare":
        prepare(argv[1])
    elif argv[0] == "classify":
        ok, *_ = classify(Path(argv[1]).read_bytes(), Path(argv[2]).read_bytes())
        sys.exit(0 if ok else 1)
    else:
        dry_check(argv[1])


if __name__ == "__main__":
    main()
