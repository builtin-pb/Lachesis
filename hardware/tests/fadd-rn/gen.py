#!/usr/bin/env python3
"""HWADD1's inputs, deterministic from one seed (README.md). Writes, into a new directory DIR:

  pairs.bin    one record per pair: operands a and b, two little-endian u32 words (the bits of f32 values)
  pairs.cls    one byte per pair: its class's index in pairs.names
  pairs.names  the class names, one per line
  cumsum.bin   c111-cumsum's inputs: per record, u32 length L, u32 rows R, u16 CTAs G, u16 threads per CTA T, then
               R*L bf16 words (u16), row r's L elements in memory order (the model reads L and R and skips G and T)
  inputs.txt   the seed, the counts per class and record, and each file's SHA-256

The edge classes come first and the two hashed classes after them, interleaved, so a prefix of the file holds every edge
pair and an even share of each hashed class (the model side may stop at a prefix). `--hashed N` sets the hashed pairs
(default 2^24, half per hashed class); `--small` writes a few of each class, for a local check. Exact rational
arithmetic (`ieee_add`) only sorts constructed pairs into their class (a tie is kept only if it is one); the expected
words come from the model (`Expect.lean`), never from here.
"""

import argparse
import hashlib
import os
import struct
import sys

M64 = (1 << 64) - 1
SEED = 0x4857414444310001  # "HWADD1" and a run number
MAX = 0x7F7FFFFF
INF = 0x7F800000
SIGN = 0x80000000


class Rng:
    """splitmix64, one independent stream per class."""

    def __init__(self, seed, stream):
        self.s = (seed ^ (stream * 0xD1B54A32D192ED03)) & M64

    def next(self):
        self.s = (self.s + 0x9E3779B97F4A7C15) & M64
        z = self.s
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
        return z ^ (z >> 31)

    def below(self, n):
        return self.next() % n

    def bits(self, k):
        return self.next() & ((1 << k) - 1)


def word(sign, field, frac):
    return (sign << 31) | (field << 23) | frac


def field(x):
    return (x >> 23) & 0xFF


def is_nan(x):
    return field(x) == 0xFF and x & 0x7FFFFF


def units(x):
    """A finite word's value in units of 2^-149, signed."""
    f, m = field(x), x & 0x7FFFFF
    n = m if f == 0 else (m | 0x800000) << (f - 1)
    return -n if x & SIGN else n


def ieee_add(a, b):
    """IEEE 754 binary32 a + b to nearest even, and whether its rounding was an exact tie. Sorting only (above)."""
    if is_nan(a) or is_nan(b):
        return 0x7FC00000, False
    if field(a) == 0xFF or field(b) == 0xFF:
        if field(a) == 0xFF and field(b) == 0xFF and (a ^ b) & SIGN:
            return 0x7FC00000, False
        return (a if field(a) == 0xFF else b), False
    s = units(a) + units(b)
    if s == 0:
        return (SIGN if a & b & SIGN else 0), False
    sign, n = (1 if s < 0 else 0), abs(s)
    if n < 1 << 23:
        return word(sign, 0, n), False
    shift = n.bit_length() - 24
    q, r = n >> shift, n & ((1 << shift) - 1)
    half = 1 << (shift - 1) if shift else 0
    tie = shift > 0 and r == half
    if shift and (r > half or (tie and q & 1)):
        q += 1
        if q == 1 << 24:
            q, shift = q >> 1, shift + 1
    f = shift + 1
    if f >= 0xFF:
        return word(sign, 0xFF, 0), tie
    return word(sign, f, q - (1 << 23)), tie


def finite(rng, lo=0, hi=254):
    """A finite word with a uniform exponent field in [lo, hi], a uniform fraction and sign."""
    return word(rng.bits(1), lo + rng.below(hi - lo + 1), rng.bits(23))


def exact_word(sign, odd, e):
    """The word of sign * odd * 2^e, or None when that is no finite word."""
    if e < -149:
        return None
    b = struct.unpack("<I", struct.pack("<f", float(odd) * 2.0 ** e))[0] | (sign << 31)
    return None if field(b) == 0xFF or units(b) != (-1 if sign else 1) * odd * 2 ** (e + 149) else b


def ties(rng, n):
    """a + b exactly halfway between two neighbours, kept only when it is one. Half: b an odd multiple of half a's last
    place, either sign (a's fraction random, all ones, zero or odd: ties within a binade, and carries by rounding).
    A quarter: equal exponents and signs, so the sum carries a binade before rounding (a tie when the fractions' sum
    is odd). A quarter: a near a power of two less an odd multiple of a quarter of its last place, so the sum drops a
    binade and is a tie there."""
    out = []
    while len(out) < n:
        mode, s = rng.below(4), rng.bits(1)
        if mode < 2:
            f = 2 + rng.below(253)
            frac = {0: rng.bits(23), 1: 0x7FFFFF, 2: 0, 3: rng.bits(23) | 1}[rng.below(4)]
            a = word(s, f, frac)
            b = exact_word(rng.bits(1), 2 * rng.bits(rng.below(23)) + 1, f - 127 - 24)
        elif mode == 2:
            f = 1 + rng.below(254)
            a, b = word(s, f, rng.bits(23)), word(s, f, rng.bits(23))
        else:
            f = 3 + rng.below(252)
            a = word(s, f, rng.bits(rng.below(6)))
            b = exact_word(1 - s, 2 * rng.bits(rng.below(12)) + 1, f - 127 - 25)
        if b is None:
            continue
        pair = (a, b) if rng.bits(1) else (b, a)
        if ieee_add(*pair)[1]:
            out.append(pair)
    return out


def overflow(rng, n):
    """Results at the largest finite value: the exact thresholds (MAX's last place is 2^104, so MAX + 2^103 is a tie
    that rounds to infinity, MAX + (2^103 - ulp) to MAX, and (MAX - ulp) + 2^103 a tie to the even MAX - ulp), then
    operands in the top binades whose sum lands just under, at or over 2^128, either sign."""
    exact = []
    for s in (0, SIGN):
        for b in (0x73000000, 0x72FFFFFF, 0x73000001, 0x73800000, MAX, MAX - 1, 0x3F800000):
            exact.append((MAX | s, b | s))
            exact.append((b | s, MAX | s))
        exact.append(((MAX - 1) | s, 0x73000000 | s))
        exact.append((0x7F000000 | s, 0x7F000000 | s))  # 2^127 + 2^127 = 2^128
    out = exact[:]
    while len(out) < n:
        s = rng.bits(1)
        a = word(s, 253 + rng.below(2), rng.bits(23))
        b = word(s if rng.below(8) else 1 - s, 225 + rng.below(30), rng.bits(23))
        if rng.below(4) == 0:
            a = word(s, 254, 0x7FFFFF - rng.bits(rng.below(8)))
        out.append((a, b) if rng.bits(1) else (b, a))
    return out


def subnormal(rng, n):
    """Sums of two subnormals (into the subnormals or the smallest normals), and normal operands near 2^-126 whose
    sum is subnormal, either sign."""
    out = [(0x00000001, 0x00000001), (0x007FFFFF, 0x00000001), (0x00800000, 0x80000001), (0x80800000, 0x00000001),
           (0x00800001, 0x80800000), (0x007FFFFF, 0x007FFFFF), (0x80400000, 0x80400000)]
    while len(out) < n:
        kind = rng.below(3)
        if kind == 0:
            a, b = word(rng.bits(1), 0, rng.bits(23)), word(rng.bits(1), 0, rng.bits(23))
        elif kind == 1:
            s = rng.bits(1)
            a = word(s, 1 + rng.below(2), rng.bits(23))
            b = word(1 - s, 1 + rng.below(2), rng.bits(23))
        else:
            s = rng.bits(1)
            a = word(s, 1, rng.bits(23))
            b = word(1 - s if rng.bits(1) else s, 0, rng.bits(23))
        out.append((a, b))
    return out


def cancel_zero(rng, n):
    """Exact zero sums: the four signed-zero pairs, and x + (-x) over finite x, subnormals included."""
    out = [(0, 0), (0, SIGN), (SIGN, 0), (SIGN, SIGN)]
    while len(out) < n:
        x = finite(rng) if rng.below(4) else word(rng.bits(1), 0, rng.bits(23))
        out.append((x, x ^ SIGN))
    return out


def zero_operand(rng, n):
    """A signed zero beside a nonzero finite word of any field, subnormals included, either order: the sum is that word."""
    out = []
    while len(out) < n:
        x = finite(rng) if rng.below(4) else word(rng.bits(1), 0, rng.bits(23))
        if x & 0x7FFFFFFF == 0:
            continue
        z = rng.bits(1) << 31
        out.append((x, z) if rng.bits(1) else (z, x))
    return out


def opposite_close(rng, n):
    """Opposite signs, magnitudes within a few last places or within a factor of two (cancellation, exact results)."""
    out = []
    while len(out) < n:
        a = finite(rng, 1, 254)
        if rng.bits(1):
            m = (a & 0x7FFFFFFF) + rng.below(9) - 4
            if not 0 < m < INF:
                continue
            b = m | ((a & SIGN) ^ SIGN)
        else:
            b = word(1 - (a >> 31), max(0, field(a) - rng.below(2)), rng.bits(23))
        out.append((a, b) if rng.bits(1) else (b, a))
    return out


def infinities(rng, n):
    """An infinity with a finite operand of any class, or with an infinity (opposite infinities give a NaN)."""
    out = [(INF, INF), (INF, INF | SIGN), (INF | SIGN, INF), (INF | SIGN, INF | SIGN)]
    while len(out) < n:
        i = INF | (rng.bits(1) << 31)
        x = finite(rng)
        out.append((i, x) if rng.bits(1) else (x, i))
    return out


def nans(rng, n):
    """A NaN operand (quiet or signalling, either sign, any payload) beside any word; only NaN-ness is compared."""
    out = []
    while len(out) < n:
        q = rng.below(3)
        payload = {0: 0x400000 | rng.bits(22), 1: max(1, rng.bits(22)), 2: rng.bits(23) or 1}[q]
        x = word(rng.bits(1), 0xFF, payload)
        y = rng.next() & 0xFFFFFFFF
        out.append((x, y) if rng.bits(1) else (y, x))
    return out


def hashed_uniform(rng, n):
    """Uniform 32-bit words, both operands: every exponent field equally likely, NaNs and infinities included."""
    return [(rng.bits(32), rng.bits(32)) for _ in range(n)]


def hashed_near(rng, n):
    """a over the whole finite exponent range, b's exponent field within 27 of a's (where the sum rounds)."""
    out = []
    for _ in range(n):
        a = finite(rng)
        fb = min(254, max(0, field(a) + rng.below(55) - 27))
        out.append((a, word(rng.bits(1), fb, rng.bits(23))))
    return out


EDGES = [("ties", ties, 65536), ("overflow", overflow, 32768), ("subnormal", subnormal, 65536),
         ("cancel_zero", cancel_zero, 16384), ("zero_operand", zero_operand, 16384),
         ("opposite_close", opposite_close, 65536),
         ("infinities", infinities, 4096), ("nan", nans, 4096)]
HASHED = [("hashed_near", hashed_near), ("hashed_uniform", hashed_uniform)]

# c111-cumsum: (length L, rows R, CTAs G, threads per CTA T). HWADD1's records first, so their elements are unchanged:
# 4, 8, 16, 1,024 and 65,536 were its task's; 12 and 28 reach the kernel's three-chunk tail (12 alone, 28 after one
# unrolled iteration); 512 rows of 16 give each thread two rows (the kernel's outer loop, K:c111-cumsum:61-69, 255-258).
# Then the proof's launch (`LaunchOK`'s one CTA of 32 threads, a CTA bound of 1 by 1, 32 rows) at every length from 4
# to 16, inside `LaunchOK`, and at each power of two from 32 to 65,536, beyond its load's 16-element rows (HWADD2).
# Row r's kind is r % 4 (`bf16_row`).
CUMSUM = ([(4, 128, 2, 128), (8, 128, 2, 128), (12, 128, 2, 128), (16, 128, 2, 128), (28, 128, 2, 128),
           (16, 512, 2, 128), (1024, 128, 2, 128), (65536, 16, 2, 128)]
          + [(length, 32, 1, 32) for length in [4, 8, 12, 16] + [1 << k for k in range(5, 17)]])


def bf16_row(rng, kind, length):
    """Row kinds: 0 magnitudes 2^-8..2^9 either sign; 1 tiny: subnormals and the two lowest binades either sign, one in
    eight a signed zero, the first element -0 (partial sums subnormal, zero or tiny; the +0 start shows in its first
    word); 2 positive 2^-8..2^9 (a growing sum, small addends rounded off); 3 every finite exponent either sign
    (overflow to an infinity inside the row)."""
    out = []
    for k in range(length):
        if kind == 0:
            v = (rng.bits(1) << 15) | ((119 + rng.below(17)) << 7) | rng.bits(7)
        elif kind == 1:
            v = 0x8000 if k == 0 else (rng.bits(1) << 15) | (0 if rng.below(8) == 0 else (rng.below(3) << 7) | rng.bits(7))
        elif kind == 2:
            v = ((119 + rng.below(17)) << 7) | rng.bits(7)
        else:
            v = (rng.bits(1) << 15) | (rng.below(255) << 7) | rng.bits(7)
        out.append(v)
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("dir")
    p.add_argument("--seed", type=lambda s: int(s, 0), default=SEED)
    p.add_argument("--hashed", type=int, default=1 << 24)
    p.add_argument("--small", action="store_true", help="64 pairs per edge class, 1,024 hashed, short cumsum rows")
    args = p.parse_args()
    if os.path.exists(args.dir):
        sys.exit(f"{args.dir} exists; give a new directory")
    os.makedirs(args.dir)
    names, pairs, cls, counts = [], [], bytearray(), []
    for k, (name, make, n) in enumerate(EDGES):
        got = make(Rng(args.seed, k + 1), 64 if args.small else n)
        names.append(name)
        pairs += got
        cls += bytes([k]) * len(got)
        counts.append((name, len(got)))
    hashed = 1024 if args.small else args.hashed
    streams = []
    for j, (name, make) in enumerate(HASHED):
        names.append(name)
        streams.append(make(Rng(args.seed, 100 + j), hashed // 2))
        counts.append((name, hashed // 2))
    for i in range(hashed // 2):
        for j, s in enumerate(streams):
            pairs.append(s[i])
            cls.append(len(EDGES) + j)
    with open(os.path.join(args.dir, "pairs.bin"), "wb") as f:
        f.write(b"".join(struct.pack("<II", a, b) for a, b in pairs))
    with open(os.path.join(args.dir, "pairs.cls"), "wb") as f:
        f.write(bytes(cls))
    with open(os.path.join(args.dir, "pairs.names"), "w") as f:
        f.write("\n".join(names) + "\n")
    rng = Rng(args.seed, 200)
    records = ([(4, 8, 2, 128), (8, 8, 2, 128), (12, 8, 2, 128), (16, 8, 2, 128), (28, 8, 2, 128), (16, 260, 2, 128),
                (1024, 4, 2, 128), (4, 32, 1, 32), (64, 32, 1, 32)] if args.small else CUMSUM)
    with open(os.path.join(args.dir, "cumsum.bin"), "wb") as f:
        for length, rows, ctas, threads in records:
            f.write(struct.pack("<IIHH", length, rows, ctas, threads))
            for r in range(rows):
                f.write(struct.pack(f"<{length}H", *bf16_row(rng, r % 4, length)))
    lines = [f"seed {args.seed:#018x}", f"pairs {len(pairs)}"] + [f"class {n} {c}" for n, c in counts]
    lines += [f"cumsum L={l} rows={r} ctas={g} threads={t}" for l, r, g, t in records]
    for name in ("pairs.bin", "pairs.cls", "pairs.names", "cumsum.bin"):
        with open(os.path.join(args.dir, name), "rb") as f:
            lines.append(f"sha256 {name} {hashlib.sha256(f.read()).hexdigest()}")
    with open(os.path.join(args.dir, "inputs.txt"), "w") as f:
        f.write("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
