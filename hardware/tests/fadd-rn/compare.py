#!/usr/bin/env python3
"""HWADD1's comparison (README.md).

  compare.py MODEL HW        MODEL: gen.py's directory holding the model's pairs.expect and cumsum.expect
                             (Expect.lean); HW: one toolchain's directory, OUT/<tag>, whose inputs are
                             OUT/inputs. The pairs.bin and cumsum.bin files themselves must hash alike on both sides.
  compare.py --selftest MODEL  stands in for the hardware with gen.py's exact-arithmetic IEEE add (ieee_add), compares,
                             then injects one wrong word per class and per cumsum record and requires each be caught,
                             and checks the control's reading (an unwritten row prefix reported, not counted).

Per pair class: the pairs, those the model computed, the NaN expectations among them, the mismatches, and the first
few as `index a b expected got` in hex. A model NaN (0xffffffff) matches any NaN word but the harness's prefill,
0xffffffff (a result never written), and the NaN words seen are listed. Per c111 record: its words and mismatches, the
first few as `row k expected got`, and, if any word holds the prefill, how many (`unwritten`), the rows they hit and how
many lie in an unwritten prefix of their row (`in_prefix`: the kernel writes each row front to back, so a prefill
landing after its first stores covers each row's first words). Two c111 rows (run.sh): `c111`, prefilled with
0xffffffff on the kernel's own stream, whose unwritten words are mismatches; and the control `c111-legacy`, HWADD1's
calls (the copy, a 0xffbadbad prefill and the readback on the legacy default stream, which driver.hpp's blocking
stream orders with the launch), whose unwritten words are reported in all, 0 expected, not counted (its other
mismatches are). A toolchain whose ptxas refused c111 (`fadd-rn-c111.ptxas`) has no c111 row. The last line is
the verdict: `verdict=agree` only when every pair and every c111 word of the run was compared and none
differs (`partial` when the model computed fewer pairs; then exit 1 as on a mismatch or a missing result).
"""
import array
import collections
import hashlib
import os
import shutil
import struct
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen  # noqa: E402

NAN_MARK = 0xFFFFFFFF
SHOW = 5
# The c111 rows (run.sh passes the same fills): name, prefill word, whether its unwritten words count as mismatches.
C111_ROWS = [("c111", 0xFFFFFFFF, True), ("c111-legacy", 0xFFBADBAD, False)]


def words(path):
    a = array.array("I")
    with open(path, "rb") as f:
        a.frombytes(f.read())
    if sys.byteorder != "little":
        a.byteswap()
    return a


def is_nan(x):
    return (x & 0x7F800000) == 0x7F800000 and x & 0x7FFFFF


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 24), b""):
            h.update(chunk)
    return h.hexdigest()


def records(model):
    """c111 records of cumsum.bin: (L, R, G, T, the bf16 words' byte offset)."""
    data = open(os.path.join(model, "cumsum.bin"), "rb").read()
    out, at = [], 0
    while at + 12 <= len(data):
        length, rows, ctas, threads = struct.unpack_from("<IIHH", data, at)
        out.append((length, rows, ctas, threads, at + 12))
        at += 12 + 2 * length * rows
    return out, data


def c111(recs, expect, got, name, fill, counted, out):
    """One c111 row's words against the model's, record by record (module docstring); returns the mismatches."""
    total = blanks = at = 0
    for length, rows, ctas, threads, _ in recs:
        n, shown, by_kind = 0, [], collections.Counter()
        unwritten = hit = in_prefix = 0
        for r in range(rows):
            lo = at + r * length
            if expect[lo:lo + length] == got[lo:lo + length] and NAN_MARK not in expect[lo:lo + length]:
                continue
            row_unwritten, prefix = 0, True
            for k in range(length):
                e, g = expect[lo + k], got[lo + k]
                blank = g == fill
                prefix = prefix and blank
                row_unwritten += blank
                in_prefix += prefix
                if (blank and not counted) or ((is_nan(g) and g != fill) if e == NAN_MARK else g == e):
                    continue
                n += 1
                by_kind[r % 4] += 1
                if len(shown) < SHOW:
                    shown.append(f"  {r} {k} {e:08x} {g:08x}")
            unwritten += row_unwritten
            hit += row_unwritten > 0
        kinds = " ".join(f"kind{k}={v}" for k, v in sorted(by_kind.items()))
        out(f"{name} L={length} rows={rows} ctas={ctas} threads={threads} words={length * rows} mismatches={n}"
            + (f" {kinds}" if kinds else "")
            + (f" unwritten={unwritten} rows_hit={hit} in_prefix={in_prefix}" if unwritten else ""))
        for line in shown:
            out(line)
        total += n
        blanks += unwritten
        at += length * rows
    if not counted:
        out(f"{name} unwritten={blanks} (0 expected: the blocking stream orders the legacy-stream prefill)")
    return total


def compare(model, hw, out=print):
    for name in ("pairs.bin", "cumsum.bin"):
        mine, theirs = sha256(os.path.join(model, name)), sha256(os.path.join(hw, "..", "inputs", name))
        if mine != theirs:
            out(f"inputs differ: {name} model {mine} hardware {theirs}\nverdict=inputs_differ")
            return 1
    names = open(os.path.join(model, "pairs.names")).read().split()
    cls = open(os.path.join(model, "pairs.cls"), "rb").read()
    pairs = words(os.path.join(model, "pairs.bin"))
    expect = words(os.path.join(model, "pairs.expect"))
    result = os.path.join(hw, "fadd-rn-pairs.result")
    if not os.path.exists(result):
        out("pairs: no hardware result\nverdict=missing")
        return 1
    got = words(result)
    if len(got) != len(cls) or len(expect) > len(cls) or 2 * len(cls) != len(pairs):
        out(f"pairs: {len(cls)} pairs, {len(got)} hardware words, {len(expect)} model words\nverdict=missing")
        return 1
    total = collections.Counter(cls)
    compared, nans, wrong = collections.Counter(), collections.Counter(), collections.Counter()
    nan_words, shown = collections.defaultdict(collections.Counter), collections.defaultdict(list)
    for i, (e, g) in enumerate(zip(expect, got)):
        c = cls[i]
        compared[c] += 1
        if e == NAN_MARK:
            nans[c] += 1
            nan_words[c][g] += 1
            ok = is_nan(g) and g != NAN_MARK
        else:
            ok = g == e
        if not ok:
            wrong[c] += 1
            if len(shown[c]) < SHOW:
                shown[c].append(f"  {i} {pairs[2 * i]:08x} {pairs[2 * i + 1]:08x} {e:08x} {g:08x}")
    for c, name in enumerate(names):
        seen = " ".join(f"{w:08x}x{n}" for w, n in nan_words[c].most_common(3))
        out(f"class {name} pairs={total[c]} compared={compared[c]} nan_expected={nans[c]} mismatches={wrong[c]}"
            + (f" nan_words={seen}" if seen else ""))
        for line in shown[c]:
            out(line)
    mismatches, model_pairs = sum(wrong.values()), len(expect)
    out(f"pairs total={len(cls)} compared={model_pairs} mismatches={mismatches}")

    recs, _ = records(model)
    refused = os.path.join(hw, "fadd-rn-c111.ptxas")
    if os.path.exists(refused) and not os.path.exists(os.path.join(hw, "fadd-rn-c111.result")):
        out(f"c111: not run under this toolchain (ptxas refused: {open(refused).readline().strip()})")
    else:
        expect = words(os.path.join(model, "cumsum.expect"))
        for name, fill, counted in C111_ROWS:
            result = os.path.join(hw, f"fadd-rn-{name}.result")
            if not os.path.exists(result):
                out(f"{name}: no hardware result" + ("\nverdict=missing" if counted else ""))
                if counted:
                    return 1
                continue
            got = words(result)
            if len(got) != len(expect) or len(expect) != sum(l * r for l, r, *_ in recs):
                out(f"{name}: {len(expect)} model words, {len(got)} hardware words\nverdict=missing")
                return 1
            if not counted:
                out(f"{name}: the control, HWADD1's calls, prefilled with {fill:08x} on the legacy default stream; "
                    "its unwritten words are reported, not counted")
            mismatches += c111(recs, expect, got, name, fill, counted, out)
    verdict = "mismatch" if mismatches else "partial" if model_pairs < len(cls) else "agree"
    out(f"verdict={verdict}")
    return 0 if verdict == "agree" else 1


def selftest(model):
    """Fake hardware from ieee_add, compare (expect 0), inject one wrong word per class and record (expect each)."""
    root = tempfile.mkdtemp()
    try:
        hw = os.path.join(root, "fake")
        os.makedirs(hw)
        os.makedirs(os.path.join(root, "inputs"))
        for name in ("inputs.txt", "pairs.bin", "cumsum.bin"):
            os.symlink(os.path.abspath(os.path.join(model, name)), os.path.join(root, "inputs", name))
        pairs = words(os.path.join(model, "pairs.bin"))
        res = array.array("I", (gen.ieee_add(pairs[2 * i], pairs[2 * i + 1])[0] for i in range(len(pairs) // 2)))
        recs, data = records(model)
        fold = array.array("I")
        for length, rows, _, _, off in recs:
            for r in range(rows):
                acc = 0
                for k in range(length):
                    at = off + 2 * (r * length + k)
                    acc = gen.ieee_add(acc, int.from_bytes(data[at:at + 2], "little") << 16)[0]
                    fold.append(acc)

        def write(p, c, control):
            for name, words_ in (("pairs", p), ("c111", c), ("c111-legacy", control)):
                with open(os.path.join(hw, f"fadd-rn-{name}.result"), "wb") as f:
                    f.write(words_.tobytes())

        # The control as the race leaves it: each record's first row's first four words hold its prefill.
        raced, at = array.array("I", fold), 0
        for length, rows, *_ in recs:
            raced[at:at + 4] = array.array("I", [C111_ROWS[1][1]] * 4)
            at += length * rows
        write(res, fold, raced)
        lines = []
        rc = compare(model, hw, lines.append)
        print("\n".join(lines))
        print(f"selftest clean: rc={rc} (0: the model's words equal ieee_add's on every compared pair and word)")
        read = [l for l in lines if l.startswith("c111-legacy L=")
                and " mismatches=0 unwritten=4 rows_hit=1 in_prefix=4" in l]
        print(f"selftest control: {len(read)} of {len(recs)} records read as an unwritten prefix, none counted")
        cls = open(os.path.join(model, "pairs.cls"), "rb").read()
        expect = words(os.path.join(model, "pairs.expect"))
        hit, first = array.array("I", res), {}
        for i in range(len(expect)):
            first.setdefault(cls[i], i)
        for c, i in first.items():
            hit[i] = NAN_MARK if expect[i] == NAN_MARK else hit[i] ^ 1  # a NaN expectation: the unwritten prefill
        bent, at = array.array("I", fold), 0
        for length, rows, *_ in recs:
            bent[at + length * rows - 1] ^= 1
            at += length * rows
        write(hit, bent, bent)
        lines = []
        compare(model, hw, lines.append)
        caught = [l for l in lines if " mismatches=1" in l and l.startswith(("class ", "c111 ", "c111-legacy "))]
        want = len(first) + 2 * len(recs)
        print(f"selftest injected={want} caught={len(caught)}")
        # The model's words for half the pairs only: the verdict must be partial, not agree.
        half = os.path.join(root, "half")
        os.makedirs(half)
        for name in os.listdir(model):
            if name != "pairs.expect":
                os.symlink(os.path.abspath(os.path.join(model, name)), os.path.join(half, name))
        with open(os.path.join(half, "pairs.expect"), "wb") as f:
            f.write(expect[:len(expect) // 2].tobytes())
        write(res, fold, fold)
        lines = []
        partial = compare(half, hw, lines.append)
        print(f"selftest half the model's pairs: {lines[-1]} rc={partial}")
        return 0 if (rc == 0 and len(read) == len(recs) and len(caught) == want and partial == 1
                     and lines[-1] == "verdict=partial") else 1
    finally:
        shutil.rmtree(root)


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "--selftest":
        sys.exit(selftest(sys.argv[2]))
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    sys.exit(compare(sys.argv[1], sys.argv[2]))


if __name__ == "__main__":
    main()
