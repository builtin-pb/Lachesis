"""Write one arm of T1652 from kernels/in-scope/fa4-clc-causal-2cta.ptx as it stands (every recorded edit applied).
Usage: python3 -I -B edit.py ARM kernel.ptx out.ptx out.sites, ARM one of PS, RX, DF, CAL.

The 18 sites are E-pair-scope-1 to -18 (kernels/in-scope/index.json): the MMA warp's eight waits on the pair's
hand-off words, made `.acquire.cluster`, and the ten remote arrives of H-P, H-R and H-E, made `.release.cluster`.
- PS: the file as it is.
- RX: PTX's canonical tcgen05 hand-off (S:41348-41395): each of the ten arrives `.relaxed.cluster`, each of the eight
  waits `mbarrier.try_wait.parity.relaxed.cluster.shared::cta.b64` (same operands, same loop).
- DF: each site back to its patch's `old` text, the compiled default (a remote arrive at default `.release.cta`, a
  wait at default `.acquire.cta`); every other edit kept.
- CAL: PS with hardware/tests/cta2-whole's 1% start spin and clock words (its edit.py's CAL_DECL, CAL_SPIN, CAL_EXIT)
  at K:5, before the second cluster barrier (K:253-254) and at `ret` (K:7461).
Each site's PS text, and each patch's `new` text within it, is checked before editing; afterwards the arm is compared
with the kernel line by line, and exactly the listed lines may differ.
"""
import hashlib, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, os.path.join(REPO, "hardware", "tests", "cta2-whole"))
from edit import CAL_DECL, CAL_SPIN, CAL_EXIT  # noqa: E402  (cta2-whole's CAL, not restated)

LINES = 7463
SHA256 = "430819fae9a8384c1828d4ce70019f08ca2126898a3086c22946aa3f89ac885b"  # index.json's for this file
WAITS = [1138, 1191, 1304, 1351, 1486, 1539, 1562, 1609]  # E-pair-scope-1 to -8, in line order
ARRIVES = [3227, 3244, 4753, 4770, 5810, 5827, 6394, 6615, 6989, 7359]  # E-pair-scope-9 to -18
PS_WAIT, RX_WAIT = "mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64", \
    "mbarrier.try_wait.parity.relaxed.cluster.shared::cta.b64"
PS_ARRIVE, RX_ARRIVE = "mbarrier.arrive.release.cluster.shared::cluster.b64", \
    "mbarrier.arrive.relaxed.cluster.shared::cluster.b64"
CAL = {5: (".extern .shared .align 1024 .b8 __dynamic_shmem__0[];", CAL_DECL),
       253: ("barrier.cluster.arrive;", CAL_SPIN), 7461: ("ret;", CAL_EXIT)}


def patches(repo):
    """E-pair-scope's 18 patches, in line order: (the changed line's old text, its new text)."""
    index = json.load(open(os.path.join(repo, "kernels", "in-scope", "index.json")))
    entry = next(k for k in index["kernels"] if k["id"] == "fa4-clc-causal-2cta")
    edit = next(e for e in entry["edits"] if e.get("name", "").startswith("E-pair-scope-1,"))
    out = []
    for p in edit["patches"]:
        changed = [(a, b) for a, b in zip(p["old"].splitlines(), p["new"].splitlines()) if a != b]
        if len(changed) != 1:
            raise SystemExit(f"edit.py: a patch changes {len(changed)} lines, not 1")
        out.append(tuple(" ".join(s.split()) for s in changed[0]))
    if len(out) != 18:
        raise SystemExit(f"edit.py: E-pair-scope has {len(out)} patches, not 18")
    return out


def edits(arm, lines):
    """{line: new text}; every site's current line must hold its patch's new text and the PS form."""
    e = {}
    if arm in ("RX", "DF"):
        for n, (old, new) in zip(WAITS + ARRIVES, patches(REPO)):
            line = lines[n - 1]
            ps, rx = (PS_WAIT, RX_WAIT) if n in WAITS else (PS_ARRIVE, RX_ARRIVE)
            norm = " ".join(line.split())
            if new not in norm or norm.count(ps) != 1:
                raise SystemExit(f"edit.py: K:{n} is {line.strip()!r}: not E-pair-scope's {new!r}")
            if arm == "RX":
                e[n] = line.replace(ps, rx)
            else:  # the patch's old text in place of its new text, the rest of the line (E-tc-before's fence) kept
                indent = line[: len(line) - len(line.lstrip())]
                e[n] = indent + norm.replace(new, old) + "\n"
    if arm == "CAL":
        for n, (text, payload) in CAL.items():
            line = lines[n - 1]
            if " ".join(line.split()) != text:
                raise SystemExit(f"edit.py: K:{n} is {line.strip()!r}, not {text!r}")
            indent = line[: len(line) - len(line.lstrip())]
            e[n] = indent + payload + line.lstrip()
    return e


def main(arm, kernel, out_ptx, out_sites):
    if arm not in ("PS", "RX", "DF", "CAL"):
        raise SystemExit(__doc__)
    raw = open(kernel, "rb").read()
    lines = raw.decode().splitlines(keepends=True)
    if len(lines) != LINES or hashlib.sha256(raw).hexdigest() != SHA256:
        raise SystemExit(f"edit.py: {kernel} is not index.json's fa4-clc-causal-2cta ({len(lines)} lines)")
    e = edits(arm, lines)
    out = [e.get(n, line) for n, line in enumerate(lines, 1)]
    differ = [n for n, (a, b) in enumerate(zip(lines, out), 1) if a != b]
    if differ != sorted(e):
        raise SystemExit(f"edit.py: lines {differ} differ, {sorted(e)} listed")
    with open(out_ptx, "w") as f:
        f.writelines(out)
    with open(out_sites, "w") as f:
        f.write(f"# {arm}: {len(differ)} edited lines of the kernel's {LINES}\n")
        for n in differ:
            f.write(f"K:{n}\n-\t{lines[n - 1].strip()}\n+\t{out[n - 1].strip()}\n")
    print(f"{arm}: {len(differ)} edited lines")


if __name__ == "__main__":
    if len(sys.argv) != 5:
        raise SystemExit(__doc__)
    main(*sys.argv[1:])
