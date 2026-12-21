#!/usr/bin/env python3
"""TRIHWALU1's generator (README.md): one table of register computations, each a form (one instruction, or a chain of
two to four), with its inputs; for each form a single-entry PTX module for the GPU, its input rows, and, per input row
and machine result, a single-thread litmus file for the model.

    gen.py forms OUT [--seed S] [--rand N] [--chains K] [--family all|kernel|every|bits|hwforms|hwforms2]
        writes OUT/forms.json, OUT/ptx/<id>.ptx (one entry `probe`) and OUT/in/<id>.bin (rows of 8-byte slots,
        little-endian, one slot per source), and OUT/manifest.tsv (id, rows, input slots, output slots). `--family
        kernel`: the central kernels' register computations with an immediate operand instead (`kernel_forms`);
        `every`: both; `bits`: `popc`, `clz`, `shf`, `prmt` (`bit_forms`); `hwforms`: integer `abs`, `dp4a`,
        `dp2a`, the 6-bit float conversions, `ue8m0x2` to `bf16x2`, stochastic rounding `cvt.rs` and four float
        spellings (`hwforms_forms`); `hwforms2`: `cvt.pack.sat`, `set`/`setp` on `.bf16x2` and `.f16x2`, `cvt` to
        `.tf32` and the scaled `cvt` to `.bf16x2` (`hwforms2_forms`). Every family carries the controls.
    gen.py litmus OUT RESULTS... LITDIR
        RESULTS: directories of <id>.out files (rows of 8-byte output slots, as the harness writes). Writes one litmus
        file per distinct (form, row, result) into LITDIR, its twin `<name>.x.litmus` with every result's bit 0 flipped
        (a result the model leaves open passes both: README.md, What a result says), and LITDIR/index.tsv (file, id,
        row, values). A control form's results are judged by its original's litmus (README.md, Controls).

The instruction lines of a form are one text: the GPU entry loads each source from its row's slot (`ld.global`), the
litmus thread moves the same value in (`mov` of the immediate), then both run the form's lines verbatim and store each
destination (`st.global`); a predicate source is set by `setp.ne.u32` from a 32-bit word, a predicate destination
stored through `selp.u32 1, 0` (the same lines on both sides).
"""
import json
import math
import os
import random
import re
import struct
import sys

KINDS = {'h': ('%rs', 16, 'u16', 2), 'r': ('%r', 32, 'u32', 4), 'd': ('%rd', 64, 'u64', 8), 'p': ('%p', 1, None, 4)}
INTS = [('u16', 'h', 16, False), ('s16', 'h', 16, True), ('u32', 'r', 32, False), ('s32', 'r', 32, True),
        ('u64', 'd', 64, False), ('s64', 'd', 64, True)]
BITS = [('b16', 'h', 16), ('b32', 'r', 32), ('b64', 'd', 64)]
AMTS = [0, 1, 2, 7, 8, 15, 16, 17, 31, 32, 33, 48, 63, 64, 65, 127, 128, 200, 255, 256, 257, 511,
        0x7fffffff, 0x80000000, 0xffffffff]
LUTS = [0x00, 0xff, 0xf0, 0xcc, 0xaa, 0x96, 0xe8, 0xea, 0x80, 0xfe, 0x1e, 0x6a, 0xb4, 0x01, 0x7f]


# Floating-point formats: (exponent bits, fraction bits, element bits), e4m3 with no infinities (S:3500-3530).
FMTS = {'f64': (11, 52, 64), 'f32': (8, 23, 32), 'f16': (5, 10, 16), 'bf16': (8, 7, 16), 'e4m3': (4, 3, 8),
        'e5m2': (5, 2, 8), 'e2m3': (2, 3, 8), 'e3m2': (3, 2, 8), 'e2m1': (2, 1, 4)}
# The formats without infinities or NaNs: every code a finite number (S:3433-3501).
FINITE = ('e2m3', 'e3m2', 'e2m1')
# A value class: a scalar format, or a packed one (its element format and count), and its register kind.
FCLS = {'f64': ('f64', 1, 'd'), 'f32': ('f32', 1, 'r'), 'f16': ('f16', 1, 'h'), 'bf16': ('bf16', 1, 'h'),
        'f32x2': ('f32', 2, 'd'), 'f16x2': ('f16', 2, 'r'), 'bf16x2': ('bf16', 2, 'r'), 'e4m3x2': ('e4m3', 2, 'h'),
        'e5m2x2': ('e5m2', 2, 'h')}


def fedges(fmt):
    """Each sign's zero, least and largest subnormal, least normal, one and its neighbours, 1.5, two, the largest
    finite, infinity, a quiet and a signalling NaN and one with a full payload, and the half and whole unit in the last
    place of one (ties when added to one)."""
    e, m, _ = FMTS[fmt]
    bias = (1 << (e - 1)) - 1
    one = bias << m
    inf = ((1 << e) - 1) << m
    vs = [0, 1, (1 << m) - 1, 1 << m, one, one + 1, one - 1, one | (1 << (m - 1)), (bias + 1) << m,
          inf - 1, inf, inf | (1 << (m - 1)), inf | 1, inf | ((1 << m) - 1), (bias - m - 1) << m, (bias - m) << m,
          ((bias - m - 1) << m) | (1 << (m - 1))]
    if fmt == 'e4m3':   # no infinities: 0x7f is the NaN, 0x7e the largest finite
        vs = [v for v in vs if v < 0x7f] + [0x7f, 0x7e]
    vs = sorted({v for v in vs if 0 <= v < (1 << (e + m))})
    return vs + [v | (1 << (e + m)) for v in vs]


def edges(w):
    """Zero, one, the extremes of each sign at width w, values around them and the byte and half boundaries below it."""
    m = (1 << w) - 1
    vs = {0, 1, 2, 3, m, m - 1, m - 2, (1 << (w - 1)) - 1, 1 << (w - 1), (1 << (w - 1)) + 1, (1 << (w - 1)) - 2}
    for b in (7, 8, 15, 16, 31, 32, 63):
        if b < w:
            vs |= {(1 << b) - 1, 1 << b, (1 << b) + 1}
    vs |= {0x5555555555555555 & m, 0xaaaaaaaaaaaaaaaa & m, 0x0123456789abcdef & m, 0xfedcba9876543210 & m}
    return sorted(v & m for v in vs)


class Rng:
    def __init__(self, seed):
        self.r = random.Random(seed)

    def val(self, w):
        """Uniform, or a random magnitude of a random length, either sign (two's complement)."""
        r = self.r
        k = r.random()
        if k < 0.4:
            return r.getrandbits(w)
        n = r.randint(0, w - 1)
        v = r.getrandbits(n) if n else 0
        if k < 0.7:
            return v
        return ((1 << w) - v) & ((1 << w) - 1)

    def fval(self, fmt):
        """Uniform bits; a number within eight binades of one, either sign; or any exponent."""
        e, m, _ = FMTS[fmt]
        r = self.r
        k = r.random()
        if k < 0.25:
            return r.getrandbits(1 + e + m)
        bias = (1 << (e - 1)) - 1
        ex = r.randint(max(1, bias - 8), min((1 << e) - 2, bias + 8)) if k < 0.8 else r.randint(0, (1 << e) - 2)
        return (r.getrandbits(1) << (e + m)) | (ex << m) | r.getrandbits(m)

    def fcls(self, cls, pick=None):
        """A value of class cls: each element random, or each an edge (pick)."""
        fmt, n, _ = FCLS[cls]
        bits = FMTS[fmt][2]
        v = 0
        for i in range(n):
            x = self.r.choice(pick) if pick else self.fval(fmt)
            v |= x << (bits * i)
        return v

    def amt(self):
        r = self.r
        k = r.random()
        if k < 0.6:
            return r.randint(0, 70)
        if k < 0.85:
            return r.randint(0, 300)
        return r.getrandbits(32)


def src_values(cls, rng, w):
    if cls == 'amt':
        return AMTS
    if cls == 'pred':
        return [0, 1, 2, 0x80000000]
    if cls in FCLS:
        fmt, n, _ = FCLS[cls]
        es = fedges(fmt)
        if n == 1:
            return es
        # a packed value: its elements' edges, each element in turn beside a random edge
        return sorted({rng.fcls(cls, es) for _ in range(len(es))} | {x | (x << FMTS[fmt][2]) for x in es})
    return edges(w)


def rand_of(cls, rng, w):
    if cls == 'val':
        return rng.val(w)
    if cls == 'amt':
        return rng.amt()
    if cls == 'pred':
        return rng.r.getrandbits(1)
    return rng.fcls(cls)


def rows_for(srcs, rng, nrand, cross_cap=900):
    """Input rows: the cross product of each source's edge values (sampled down to cross_cap), its rows with the
    second source equal to the first or one off, and nrand random rows."""
    sets = [src_values(c, rng, w) for (_, c, w) in srcs]
    rows = [[]]
    for s in sets:
        rows = [r + [v] for r in rows for v in s]
    if len(rows) > cross_cap:
        amt = [i for i, (_, c, _) in enumerate(srcs) if c == 'amt']
        if amt:
            # every combination of the counts, positions and lengths, each with two of the other sources' tuples
            groups = {}
            for r in rows:
                groups.setdefault(tuple(r[i] for i in amt), []).append(r)
            rows = [x for g in groups.values() for x in rng.r.sample(g, min(2, len(g)))]
        else:
            rows = rng.r.sample(rows, cross_cap)
    if len(srcs) >= 2 and srcs[0][1] == 'val' and srcs[1][1] == 'val' and srcs[0][2] == srcs[1][2]:
        w = srcs[0][2]
        m = (1 << w) - 1
        for a in edges(w):
            for b in (a, (a + 1) & m, (a - 1) & m):
                r = [a, b] + [rng.val(x[2]) if x[1] == 'val' else rng.amt() for x in srcs[2:]]
                rows.append(r)
    for _ in range(nrand):
        rows.append([rand_of(c, rng, w) for (_, c, w) in srcs])
    # distinct rows, in a fixed order
    seen, out = set(), []
    for r in rows:
        t = tuple(r)
        if t not in seen:
            seen.add(t)
            out.append(list(t))
    return out


def reg(kind, n):
    return f"{KINDS[kind][0]}{n}"


class Form:
    nrand = None   # random rows, if not the run's
    cap = None     # rows of the edge cross product kept, if not 900
    rows = None    # the rows themselves, if given (`hwforms_forms`)
    version = '8.8'   # the module's PTX ISA version

    def __init__(self, fid, family, lines, srcs, dsts, note=''):
        # srcs: [(register, class, width)]; class 'val' (a value of the width), 'amt' (a 32-bit count), 'pred'
        # dsts: [(register, kind)]
        self.id, self.family, self.lines, self.srcs, self.dsts, self.note = fid, family, lines, srcs, dsts, note


def kind_of(r):
    if r.startswith('%rs'):
        return 'h'
    if r.startswith('%rd'):
        return 'd'
    if r.startswith('%r'):
        return 'r'
    if r.startswith('%p'):
        return 'p'
    raise ValueError(r)


def single_forms():
    F = []

    def add(fid, family, line, srcs, dsts, note=''):
        F.append(Form(fid, family, [line], srcs, dsts, note))

    for t, k, w, sg in INTS:
        a, b, c, d = reg(k, 1), reg(k, 2), reg(k, 3), reg(k, 5)
        for op in ('add', 'sub', 'mul.lo', 'mul.hi', 'div', 'rem', 'min', 'max'):
            add(f"{op}.{t}", op.split('.')[0] + ('.hi' if op == 'mul.hi' else ''), f"{op}.{t} {d}, {a}, {b};",
                [(a, 'val', w), (b, 'val', w)], [(d, k)])
        add(f"mad.lo.{t}", 'mad.lo', f"mad.lo.{t} {d}, {a}, {b}, {c};", [(a, 'val', w), (b, 'val', w), (c, 'val', w)],
            [(d, k)])
        if w < 64:
            k2 = 'r' if k == 'h' else 'd'
            d2, c2 = reg(k2, 5), reg(k2, 3)
            add(f"mul.wide.{t}", 'mul.wide', f"mul.wide.{t} {d2}, {a}, {b};", [(a, 'val', w), (b, 'val', w)], [(d2, k2)])
            add(f"mad.wide.{t}", 'mad.wide', f"mad.wide.{t} {d2}, {a}, {b}, {c2};",
                [(a, 'val', w), (b, 'val', w), (c2, 'val', 2 * w)], [(d2, k2)])
        if sg:
            add(f"neg.{t}", 'neg', f"neg.{t} {d}, {a};", [(a, 'val', w)], [(d, k)])
        r1, r5 = reg('r', 1), reg('r', 5)
        cmps = ['eq', 'ne', 'lt', 'le', 'gt', 'ge'] + ([] if sg else ['lo', 'ls', 'hi', 'hs'])
        for cmp in cmps:
            add(f"setp.{cmp}.{t}", 'setp', f"setp.{cmp}.{t} %p5, {a}, {b};", [(a, 'val', w), (b, 'val', w)],
                [('%p5', 'p')])
        if w >= 32:
            add(f"bfe.{t}", 'bfe', f"bfe.{t} {d}, {a}, %r2, %r3;", [(a, 'val', w), ('%r2', 'amt', 32),
                                                                   ('%r3', 'amt', 32)], [(d, k)])
            add(f"bfind.{t}", 'bfind', f"bfind.{t} {r5}, {a};", [(a, 'val', w)], [(r5, 'r')])
            add(f"bfind.shiftamt.{t}", 'bfind', f"bfind.shiftamt.{t} {r5}, {a};", [(a, 'val', w)], [(r5, 'r')])
        add(f"shr.{t}", 'shr', f"shr.{t} {d}, {a}, %r4;", [(a, 'val', w), ('%r4', 'amt', 32)], [(d, k)])
    for t, k, w in BITS:
        a, b, d = reg(k, 1), reg(k, 2), reg(k, 5)
        for op in ('and', 'or', 'xor'):
            add(f"{op}.{t}", op, f"{op}.{t} {d}, {a}, {b};", [(a, 'val', w), (b, 'val', w)], [(d, k)])
        add(f"not.{t}", 'not', f"not.{t} {d}, {a};", [(a, 'val', w)], [(d, k)])
        add(f"shl.{t}", 'shl', f"shl.{t} {d}, {a}, %r4;", [(a, 'val', w), ('%r4', 'amt', 32)], [(d, k)])
        add(f"shr.{t}", 'shr', f"shr.{t} {d}, {a}, %r4;", [(a, 'val', w), ('%r4', 'amt', 32)], [(d, k)])
        for cmp in ('eq', 'ne'):
            add(f"setp.{cmp}.{t}", 'setp', f"setp.{cmp}.{t} %p5, {a}, {b};", [(a, 'val', w), (b, 'val', w)],
                [('%p5', 'p')])
        add(f"selp.{t}", 'selp', f"selp.{t} {d}, {a}, {b}, %p1;", [(a, 'val', w), (b, 'val', w), ('%p1', 'pred', 1)],
            [(d, k)])
        add(f"mov.{t}", 'mov', f"mov.{t} {d}, {a};", [(a, 'val', w)], [(d, k)])
        if w >= 32:
            add(f"bfi.{t}", 'bfi', f"bfi.{t} {d}, {a}, {b}, %r3, %r4;",
                [(a, 'val', w), (b, 'val', w), ('%r3', 'amt', 32), ('%r4', 'amt', 32)], [(d, k)])
            add(f"brev.{t}", 'brev', f"brev.{t} {d}, {a};", [(a, 'val', w)], [(d, k)])
    for op in ('and', 'or', 'xor'):
        add(f"{op}.pred", op, f"{op}.pred %p5, %p1, %p2;", [('%p1', 'pred', 1), ('%p2', 'pred', 1)], [('%p5', 'p')])
    add("not.pred", 'not', "not.pred %p5, %p1;", [('%p1', 'pred', 1)], [('%p5', 'p')])
    add("mov.pred", 'mov', "mov.pred %p5, %p1;", [('%p1', 'pred', 1)], [('%p5', 'p')])
    for t in ('u16', 's16', 'u32', 's32', 'u64', 's64', 'f32', 'f64'):
        k = {'16': 'h', '32': 'r', '64': 'd'}[t[1:]]
        w = int(t[1:])
        a, b, d = reg(k, 1), reg(k, 2), reg(k, 5)
        add(f"selp.{t}", 'selp', f"selp.{t} {d}, {a}, {b}, %p1;", [(a, 'val', w), (b, 'val', w), ('%p1', 'pred', 1)],
            [(d, k)])
    for lut in LUTS:
        add(f"lop3.b32.0x{lut:02x}", 'lop3', f"lop3.b32 %r5, %r1, %r2, %r3, 0x{lut:02x};",
            [('%r1', 'val', 32), ('%r2', 'val', 32), ('%r3', 'val', 32)], [('%r5', 'r')])
    # cvt between integer types: 8-bit types in 16-bit registers; then wider registers on either side
    cvts = [('u8', 'h', 8), ('s8', 'h', 8), ('u16', 'h', 16), ('s16', 'h', 16), ('u32', 'r', 32), ('s32', 'r', 32),
            ('u64', 'd', 64), ('s64', 'd', 64)]
    for dt, dk, dw in cvts:
        for st, sk, sw in cvts:
            a, d = reg(sk, 1), reg(dk, 5)
            add(f"cvt.{dt}.{st}", 'cvt', f"cvt.{dt}.{st} {d}, {a};", [(a, 'val', KINDS[sk][1])], [(d, dk)])
    for dt, st, dk, sk in [('u32', 'u16', 'r', 'r'), ('s32', 's16', 'r', 'r'), ('u32', 'u8', 'r', 'r'),
                           ('s32', 's8', 'r', 'r'), ('u64', 'u32', 'd', 'd'), ('s64', 's32', 'd', 'd'),
                           ('u16', 'u32', 'r', 'r'), ('u8', 'u32', 'r', 'r'), ('u32', 'u64', 'd', 'd'),
                           ('u16', 'u8', 'r', 'h'), ('s16', 's8', 'h', 'r'), ('u64', 'u16', 'd', 'r')]:
        a, d = reg(sk, 1), reg(dk, 5)
        add(f"cvt.{dt}.{st}.{dk}{sk}", 'cvt', f"cvt.{dt}.{st} {d}, {a};", [(a, 'val', KINDS[sk][1])], [(d, dk)],
            'registers wider than the types')
    # the two-element pack and unpack
    add("mov.b32.pack", 'pack', "mov.b32 %r5, {%rs1, %rs2};", [('%rs1', 'val', 16), ('%rs2', 'val', 16)], [('%r5', 'r')])
    add("mov.b64.pack", 'pack', "mov.b64 %rd5, {%r1, %r2};", [('%r1', 'val', 32), ('%r2', 'val', 32)], [('%rd5', 'd')])
    add("mov.b32.unpack", 'unpack', "mov.b32 {%rs5, %rs6}, %r1;", [('%r1', 'val', 32)], [('%rs5', 'h'), ('%rs6', 'h')])
    add("mov.b64.unpack", 'unpack', "mov.b64 {%r5, %r6}, %rd1;", [('%rd1', 'val', 64)], [('%r5', 'r'), ('%r6', 'r')])
    # immediates: the literal's conversion at its use (S:2405-2412) and constant amounts
    for n in (0, 1, 15, 16, 17, 31, 32, 33, 64, 255):
        add(f"shl.b32.imm{n}", 'shl', f"shl.b32 %r5, %r1, {n};", [('%r1', 'val', 32)], [('%r5', 'r')])
        add(f"shr.s32.imm{n}", 'shr', f"shr.s32 %r5, %r1, {n};", [('%r1', 'val', 32)], [('%r5', 'r')])
    for n in (15, 16, 17):
        add(f"shr.s16.imm{n}", 'shr', f"shr.s16 %rs5, %rs1, {n};", [('%rs1', 'val', 16)], [('%rs5', 'h')])
        add(f"shl.b64.imm{n + 48}", 'shl', f"shl.b64 %rd5, %rd1, {n + 48};", [('%rd1', 'val', 64)], [('%rd5', 'd')])
    for pos, ln in ((0, 8), (24, 8), (28, 8), (31, 1), (0, 32), (16, 0), (8, 255), (255, 1)):
        add(f"bfe.s32.imm{pos}.{ln}", 'bfe', f"bfe.s32 %r5, %r1, {pos}, {ln};", [('%r1', 'val', 32)], [('%r5', 'r')])
        add(f"bfe.u32.imm{pos}.{ln}", 'bfe', f"bfe.u32 %r5, %r1, {pos}, {ln};", [('%r1', 'val', 32)], [('%r5', 'r')])
    for op, t, k, lit in (('add', 's32', 'r', '-1'), ('and', 'b32', 'r', '-16'), ('add', 's64', 'd', '-1'),
                          ('min', 's32', 'r', '-5'), ('max', 'u32', 'r', '-5'), ('setp.lt', 's32', 'r', '-1'),
                          ('setp.lo', 'u32', 'r', '-1'), ('add', 'u16', 'h', '-1'), ('mul.hi', 's32', 'r', '-3'),
                          ('div', 's32', 'r', '-7'), ('rem', 's32', 'r', '-7'), ('div', 'u32', 'r', '7'),
                          ('mul.lo', 'u64', 'd', '0x100000001'), ('xor', 'b64', 'd', '-1'), ('sub', 'u32', 'r', '1')):
        a = reg(k, 1)
        if op.startswith('setp'):
            add(f"{op}.{t}.imm{lit}", 'setp', f"{op}.{t} %p5, {a}, {lit};", [(a, 'val', KINDS[k][1])], [('%p5', 'p')])
        else:
            d = reg(k, 5)
            add(f"{op}.{t}.imm{lit}", op.split('.')[0], f"{op}.{t} {d}, {a}, {lit};", [(a, 'val', KINDS[k][1])],
                [(d, k)])
    return F


def extra_forms():
    """Immediate positions and lengths for `bfe` and `bfi` around the width (ptxas folds them), and `lop3` with a
    repeated source, alone and followed by a `xor` with its first source (ptxas fuses the two into one LUT)."""
    F = []
    for t, k, w in (('u32', 'r', 32), ('s32', 'r', 32), ('u64', 'd', 64), ('s64', 'd', 64)):
        for pos in (0, 1, 8, 31, 32, 33, 63, 64, 65, 128, 255):
            for ln in (0, 1, 8, 31, 32, 33, 64, 255):
                a, d = reg(k, 1), reg(k, 5)
                f = Form(f"bfe.{t}.i{pos}.{ln}", 'bfe', [f"bfe.{t} {d}, {a}, {pos}, {ln};"], [(a, 'val', w)], [(d, k)])
                f.nrand = 32
                F.append(f)
                if t[0] == 'u':
                    b = reg(k, 2)
                    f = Form(f"bfi.b{w}.i{pos}.{ln}", 'bfi', [f"bfi.b{w} {d}, {a}, {b}, {pos}, {ln};"],
                             [(a, 'val', w), (b, 'val', w)], [(d, k)])
                    f.nrand, f.cap = 32, 64
                    F.append(f)
    pats = {'abb': ('%r1', '%r2', '%r2'), 'aab': ('%r1', '%r1', '%r2'), 'aba': ('%r1', '%r2', '%r1'),
            'aaa': ('%r1', '%r1', '%r1'), 'abc': ('%r1', '%r2', '%r3')}
    for lut in range(256):
        for pn, (x, y, z) in pats.items():
            srcs = [(r, 'val', 32) for r in ('%r1', '%r2', '%r3') if r in (x, y, z)]
            if pn != 'abc':
                f = Form(f"lop3.{pn}.0x{lut:02x}", 'lop3', [f"lop3.b32 %r5, {x}, {y}, {z}, 0x{lut:02x};"], srcs,
                         [('%r5', 'r')])
                f.nrand, f.cap = 32, 16
                F.append(f)
            if pn != 'aaa':
                f = Form(f"lop3xor.{pn}.0x{lut:02x}", 'lop3', [f"lop3.b32 %r5, {x}, {y}, {z}, 0x{lut:02x};",
                                                               "xor.b32 %r6, %r5, %r1;"], srcs,
                         [('%r5', 'r'), ('%r6', 'r')])
                f.nrand, f.cap = 32, 16
                F.append(f)
    return F


def bit_forms():
    """`popc`, `clz`, `shf` and `prmt` (TRIINS6 decodes them): register operands, immediate shift amounts and selectors
    (ptxas folds them), and three chains of the kernels' uses (a count feeding a shift, a mask counted, two
    permutes)."""
    F = []

    def add(fid, family, lines, srcs, dsts):
        F.append(Form(fid, family, lines, srcs, dsts))

    for t, k, w in (('b32', 'r', 32), ('b64', 'd', 64)):
        a = reg(k, 1)
        for op in ('popc', 'clz'):
            add(f"{op}.{t}", op, [f"{op}.{t} %r5, {a};"], [(a, 'val', w)], [('%r5', 'r')])
    abc = [('%r1', 'val', 32), ('%r2', 'val', 32)]
    for lr in ('l', 'r'):
        for mode in ('clamp', 'wrap'):
            op = f"shf.{lr}.{mode}.b32"
            add(op, 'shf', [f"{op} %r5, %r1, %r2, %r4;"], abc + [('%r4', 'amt', 32)], [('%r5', 'r')])
            for n in (0, 1, 8, 31, 32, 33, 40, 63, 64, 255):
                add(f"{op}.imm{n}", 'shf', [f"{op} %r5, %r1, %r2, {n};"], abc, [('%r5', 'r')])
    add("prmt.b32", 'prmt', ["prmt.b32 %r5, %r1, %r2, %r3;"], abc + [('%r3', 'val', 32)], [('%r5', 'r')])
    for sel in (0x3210, 0x5410, 0x7632, 0x0123, 0x4567, 0x1032, 0x8888, 0xba98, 0xffff, 0x7f3b, 0x76543210):
        add(f"prmt.b32.imm{sel:x}", 'prmt', [f"prmt.b32 %r5, %r1, %r2, 0x{sel:x};"], abc, [('%r5', 'r')])
    add("chain.clz.shl", 'chain', ["clz.b32 %r5, %r1;", "shl.b32 %r6, %r1, %r5;"], [('%r1', 'val', 32)],
        [('%r5', 'r'), ('%r6', 'r')])
    add("chain.and.popc", 'chain', ["and.b32 %r5, %r1, %r2;", "popc.b32 %r6, %r5;"], abc, [('%r5', 'r'), ('%r6', 'r')])
    add("chain.prmt.prmt", 'chain', ["prmt.b32 %r5, %r1, %r2, %r3;", "prmt.b32 %r6, %r5, %r1, 0x5410;"],
        abc + [('%r3', 'val', 32)], [('%r5', 'r'), ('%r6', 'r')])
    return F


def float_forms():
    """The floating-point computations job TRIFP1's front end gives a value (`fltOf`), at the rounding modes, `.ftz`,
    `.sat`, `.NaN` and formats the central kernels use and their neighbours, and two it leaves open."""
    F = []

    def add(line, cls_srcs, dcls, note=''):
        regs = {'h': 0, 'r': 0, 'd': 0}
        srcs = []
        names = []
        for c in cls_srcs:
            k = FCLS[c][2] if c in FCLS else {'s32': 'r', 'u32': 'r', 's64': 'd', 'u64': 'd', 's16': 'h'}[c]
            regs[k] += 1
            r = reg(k, regs[k])
            names.append(r)
            srcs.append((r, c if c in FCLS else 'val', KINDS[k][1]))
        if dcls == 'pred':
            d, dk = '%p5', 'p'
        else:
            dk = FCLS[dcls][2] if dcls in FCLS else {'s32': 'r', 'u32': 'r', 's64': 'd', 'u64': 'd'}[dcls]
            d = reg(dk, 5)
        text = line.format(d, *names)
        fid = text.split()[0] + ('' if not note else '.' + note)
        F.append(Form(fid, 'float', [text], srcs, [(d, dk)]))

    modes = ('rn', 'rz', 'rm', 'rp')
    for op in ('add', 'sub', 'mul'):
        for md in modes:
            for mods in ('', '.ftz', '.sat', '.ftz.sat'):
                add(f"{op}.{md}{mods}.f32 {{}}, {{}}, {{}};", ['f32', 'f32'], 'f32')
    for md in modes:
        for mods in ('', '.ftz', '.sat', '.ftz.sat'):
            add(f"fma.{md}{mods}.f32 {{}}, {{}}, {{}}, {{}};", ['f32', 'f32', 'f32'], 'f32')
        add(f"div.{md}.f32 {{}}, {{}}, {{}};", ['f32', 'f32'], 'f32')
        add(f"div.{md}.ftz.f32 {{}}, {{}}, {{}};", ['f32', 'f32'], 'f32')
        add(f"rcp.{md}.f32 {{}}, {{}};", ['f32'], 'f32')
        add(f"add.{md}.f32x2 {{}}, {{}}, {{}};", ['f32x2', 'f32x2'], 'f32x2')
        add(f"add.{md}.f64 {{}}, {{}}, {{}};", ['f64', 'f64'], 'f64')
    for x in ('neg.f32', 'neg.ftz.f32', 'abs.f32', 'abs.ftz.f32', 'neg.f64', 'abs.f64', 'neg.f16', 'abs.bf16',
              'neg.f16x2', 'abs.f16x2'):
        c = x.split('.')[-1]
        add(f"{x} {{}}, {{}};", [c], c)
    for op in ('min', 'max'):
        for mods in ('', '.ftz', '.NaN', '.ftz.NaN'):
            add(f"{op}{mods}.f32 {{}}, {{}}, {{}};", ['f32', 'f32'], 'f32')
        add(f"{op}.f32 {{}}, {{}}, {{}}, {{}};", ['f32', 'f32', 'f32'], 'f32', 'three')
        for c in ('f16x2', 'bf16x2', 'f16', 'f64'):
            add(f"{op}.{c} {{}}, {{}}, {{}};", [c, c], c)
        add(f"{op}.NaN.f16x2 {{}}, {{}}, {{}};", ['f16x2', 'f16x2'], 'f16x2')
    for cmp in ('eq', 'ne', 'lt', 'le', 'gt', 'ge', 'equ', 'neu', 'ltu', 'leu', 'gtu', 'geu', 'num', 'nan'):
        add(f"setp.{cmp}.f32 {{}}, {{}}, {{}};", ['f32', 'f32'], 'pred')
    for cmp in ('eq', 'lt', 'equ', 'leu'):
        add(f"setp.{cmp}.ftz.f32 {{}}, {{}}, {{}};", ['f32', 'f32'], 'pred')
    add("setp.ne.f16 {}, {}, {};", ['f16', 'f16'], 'pred')
    add("setp.lt.f64 {}, {}, {};", ['f64', 'f64'], 'pred')
    add("set.equ.u32.f32 {}, {}, {};", ['f32', 'f32'], 'u32')
    add("set.lt.f32.f32 {}, {}, {};", ['f32', 'f32'], 'f32')
    for c in ('f16', 'bf16', 'f16x2', 'bf16x2', 'f32x2', 'f64'):
        if c not in ('f32x2', 'f64'):   # those adds come with every mode above
            add(f"add.rn.{c} {{}}, {{}}, {{}};", [c, c], c)
        add(f"mul.rn.{c} {{}}, {{}}, {{}};", [c, c], c)
        add(f"fma.rn.{c} {{}}, {{}}, {{}}, {{}};", [c, c, c], c)
    add("sub.rn.f32x2 {}, {}, {};", ['f32x2', 'f32x2'], 'f32x2')
    add("sub.rn.f16x2 {}, {}, {};", ['f16x2', 'f16x2'], 'f16x2')
    add("sub.rn.bf16x2 {}, {}, {};", ['bf16x2', 'bf16x2'], 'bf16x2')
    add("add.rn.ftz.f32x2 {}, {}, {};", ['f32x2', 'f32x2'], 'f32x2')
    add("add.rn.ftz.f16 {}, {}, {};", ['f16', 'f16'], 'f16')
    add("add.rn.sat.f16x2 {}, {}, {};", ['f16x2', 'f16x2'], 'f16x2')
    add("div.rn.f64 {}, {}, {};", ['f64', 'f64'], 'f64')
    for md in modes:
        add(f"cvt.{md}.f16.f32 {{}}, {{}};", ['f32'], 'f16')
        add(f"cvt.{md}.bf16.f32 {{}}, {{}};", ['f32'], 'bf16')
        add(f"cvt.{md}.f32.f64 {{}}, {{}};", ['f64'], 'f32')
        add(f"cvt.{md}.f32.s32 {{}}, {{}};", ['s32'], 'f32')
        add(f"cvt.{md}.f32.u32 {{}}, {{}};", ['u32'], 'f32')
    for x, c, d in (('cvt.f32.f16', 'f16', 'f32'), ('cvt.f32.bf16', 'bf16', 'f32'), ('cvt.f64.f32', 'f32', 'f64'),
                    ('cvt.rn.f16.s32', 's32', 'f16'), ('cvt.rn.f64.s64', 's64', 'f64'),
                    ('cvt.rn.f32.s64', 's64', 'f32'), ('cvt.rn.f16.s16', 's16', 'f16'),
                    ('cvt.rn.satfinite.f16.f32', 'f32', 'f16'), ('cvt.rn.f16x2.e4m3x2', 'e4m3x2', 'f16x2'),
                    ('cvt.rn.f16x2.e5m2x2', 'e5m2x2', 'f16x2'), ('cvt.rni.s32.f32', 'f32', 's32'),
                    ('cvt.rzi.u32.f32', 'f32', 'u32')):
        add(f"{x} {{}}, {{}};", [c], d)
    for x, d in (('cvt.rn.satfinite.e4m3x2.f32', 'e4m3x2'), ('cvt.rn.satfinite.e5m2x2.f32', 'e5m2x2'),
                 ('cvt.rn.f16x2.f32', 'f16x2'), ('cvt.rn.bf16x2.f32', 'bf16x2'), ('cvt.rz.f16x2.f32', 'f16x2')):
        add(f"{x} {{}}, {{}}, {{}};", ['f32', 'f32'], d)
    return F


def f32_bits(x):
    """The f32 encoding of a number f32 holds exactly (a Python float)."""
    return struct.unpack('<I', struct.pack('<f', x))[0]


def fmt_values(fmt):
    """The positive finite values of a narrow format, ascending (S:3433-3501): e4m3's 0x7f is its NaN, e5m2's top
    exponent infinities and NaNs; the 6- and 4-bit formats have neither."""
    e, m, _ = FMTS[fmt]
    bias = (1 << (e - 1)) - 1
    out = []
    for c in range(1 << (e + m)):
        ex, fr = c >> m, c & ((1 << m) - 1)
        if fmt == 'e4m3' and c == 0x7f or fmt not in FINITE + ('e4m3',) and ex == (1 << e) - 1:
            continue
        out.append(fr * 2.0 ** (1 - bias - m) if ex == 0 else ((1 << m) + fr) * 2.0 ** (ex - bias - m))
    return out


F32_SPECIAL = [0, 1, 0x7fffff, 0x800000, 0x7f7fffff, 0x7f800000, 0x7fc00000, 0x7f800001, 0x7fffffff, 0x7fa00000]


def narrow_inputs(fmt, rng, nrand=300):
    """f32 inputs for a conversion to fmt: every value of the format and its f32 neighbours, each midpoint (a tie) and
    its neighbours, values just past the largest finite (satfinite) and far past it, values below the least
    subnormal, f32's zeros, subnormals, infinities and NaNs, both signs, and random f32s in and around the range."""
    vs = fmt_values(fmt)
    xs = set(F32_SPECIAL)
    for v in vs:
        x = f32_bits(v)
        xs |= {x, x + 1} | ({x - 1} if x else set())
    big = vs[-1]
    ulp_max = big - vs[-2]
    for v, w in list(zip(vs, vs[1:])) + [(big, big + ulp_max), (big + ulp_max, big + 2 * ulp_max)]:
        x = f32_bits((v + w) / 2)
        xs |= {x - 1, x, x + 1}
    for v in (big * 2, big * 4, 2.0 ** 20, 1e30, vs[1] / 4, vs[1] * 0.75, 2.0 ** -126):
        xs.add(f32_bits(v))
    lo, hi = math.frexp(vs[1])[1] - 4, math.frexp(big)[1] + 2
    for _ in range(nrand):
        if rng.r.random() < 0.2:
            xs.add(rng.r.getrandbits(31))
        else:
            xs.add(((rng.r.randint(lo, hi) + 127 - 1) << 23) | rng.r.getrandbits(23))
    xs = sorted(x for x in xs if x < 0x80000000)
    return xs + [x | 0x80000000 for x in xs]


def rs_inputs(fmt, rng, binades, nrand=6):
    """f32 inputs for stochastic rounding to fmt (m fraction bits): in each binade 2^E, the kept bits random and the
    bits below the destination's last place (D of them; more for a subnormal result) zero, one, all ones, the half
    and its neighbours, each rbits field's alignment (a single bit at D-8, D-13, D-16 and the bits below it), the
    fractions 1 - 2^-j (j = 1..16) and just below them (each random bit's weight), and random; both signs; with the
    f32 specials."""
    e, m, _ = FMTS[fmt]
    bias = (1 << (e - 1)) - 1
    emin = 1 - bias
    xs = set(F32_SPECIAL)
    for E in binades:
        if not -149 <= E <= 127:
            continue
        D = 23 - m + max(0, emin - E)
        sub = E < -126
        top = 23 if not sub else 23 - (-126 - E)   # the f32 fraction bits of the binade's leading one
        D -= 23 - top                               # an f32 subnormal input has fewer bits to discard
        ts = {0, 1, (1 << D) - 1, 1 << (D - 1), (1 << (D - 1)) - 1, (1 << (D - 1)) + 1, 3 << (D - 2)}
        for k in (8, 13, 16, 4, 2):
            if D > k:
                ts |= {1 << (D - k), (1 << (D - k)) - 1, (1 << (D - k)) + 1}
        # the discarded fraction 1 - 2^-j and just below it: a random bit of weight 2^-j carries at the first only
        ts |= {(1 << D) - (1 << (D - j)) - z for j in range(1, 17) if j < D for z in (0, 1)}
        ts |= {rng.r.getrandbits(D) for _ in range(nrand)}
        for t in ts:
            if D <= top:
                kept = rng.r.getrandbits(top - D) << D
            else:
                kept = 0
            frac = kept | (t & ((1 << min(D, top)) - 1))
            if sub:
                xs.add((1 << top) | frac)
            else:
                xs.add(((E + 127) << 23) | frac)
    xs = sorted(x for x in xs if x < 0x80000000)
    return xs + [x | 0x80000000 for x in xs]


RBITS = sorted({0, 0xffffffff, 0x55555555, 0xaaaaaaaa, 0x7fff7fff, 0x80008000, 0x1fff1fff, 0x0fff0fff, 0x00ff00ff,
                0xff00ff00, 0x7f7f7f7f, 0x80808080, 0x0f0f0f0f, 0xf0f0f0f0} | {1 << k for k in range(32)} |
               {0xff << (8 * j) for j in range(4)} | {0xffff << (16 * j) for j in range(2)} |
               {0xfff << (16 * j) for j in range(2)} | {0x1fff << (16 * j) for j in range(2)})


def hwforms_forms(rng):
    """TRIHWFORMS1's forms: integer `abs` at each width (its minimum among the edges); `dp4a` and `dp2a` at every
    type pair on packed bytes 0x00, 0x01, 0x7f, 0x80, 0xff and their neighbours with accumulators at the extremes;
    `cvt` to the 6-bit formats from f32 (`.rn`, `.relu`) on every value, neighbour and tie, and from them
    and `ue8m0x2` to `f16x2`/`bf16x2` on all 65,536 inputs; stochastic rounding `cvt.rs` to every destination class
    on structured inputs crossed with structured random bits; and four float spellings the corpus uses."""
    F = []
    for t, k, w in (('s16', 'h', 16), ('s32', 'r', 32), ('s64', 'd', 64)):
        a, d = reg(k, 1), reg(k, 5)
        f = Form(f"abs.{t}", 'abs', [f"abs.{t} {d}, {a};"], [(a, 'val', w)], [(d, k)])
        f.nrand = 512
        F.append(f)
    # dp4a, dp2a: packed bytes
    bs = [0x00, 0x01, 0x02, 0x7e, 0x7f, 0x80, 0x81, 0xfe, 0xff]
    words = {b * 0x01010101 for b in bs} | {b << (8 * i) for b in bs for i in range(4)}
    words |= {sum(rng.r.choice(bs) << (8 * i) for i in range(4)) for _ in range(24)}
    words |= {rng.r.getrandbits(32) for _ in range(24)} | {0x7fff8000, 0x80007fff, 0xffff0001, 0x00017fff}
    words = sorted(words)
    accs = [0, 1, 0xffffffff, 0x7fffffff, 0x80000000, 0x7ffffff0, 0x80000010]
    dprows = []
    for x in words:
        for y in words:
            dprows.append([x, y, rng.r.choice(accs + [rng.r.getrandbits(32)])])
    dprows += [[rng.r.getrandbits(32) for _ in range(3)] for _ in range(1024)]
    for at in ('u32', 's32'):
        for bt in ('u32', 's32'):
            for op in ('dp4a', 'dp2a.lo', 'dp2a.hi'):
                f = Form(f"{op}.{at}.{bt}", op.split('.')[0], [f"{op}.{at}.{bt} %r5, %r1, %r2, %r3;"],
                         [('%r1', 'val', 32), ('%r2', 'val', 32), ('%r3', 'val', 32)], [('%r5', 'r')])
                f.rows = dprows
                F.append(f)
    # f32 to the 6-bit formats, two sources
    for fmt in ('e3m2', 'e2m3'):
        xs = narrow_inputs(fmt, rng)
        n = len(xs)
        rows = [[xs[i], xs[(i + n // 2 + 1) % n]] for i in range(n)]
        rows += [[rng.r.getrandbits(32), rng.r.getrandbits(32)] for _ in range(256)]
        for md in ('rn.satfinite', 'rn.satfinite.relu'):   # `.rz` here needs sm_107f (S:20370-20374)
            f = Form(f"cvt.{md}.{fmt}x2.f32", 'narrow', [f"cvt.{md}.{fmt}x2.f32 %rs5, %r1, %r2;"],
                     [('%r1', 'f32', 32), ('%r2', 'f32', 32)], [('%rs5', 'h')])
            f.rows = rows
            F.append(f)
    # to f16x2 and bf16x2 from the 6-bit formats and ue8m0, every 16-bit input
    every16 = [[v] for v in range(1 << 16)]
    for src in ('e2m3x2', 'e3m2x2', 'ue8m0x2'):
        for dst in (('f16x2', 'bf16x2') if src != 'ue8m0x2' else ('bf16x2',)):
            f = Form(f"cvt.rn.{dst}.{src}", 'narrow', [f"cvt.rn.{dst}.{src} %r5, %rs1;"], [('%rs1', 'val', 16)],
                     [('%r5', 'r')])
            f.rows = every16
            if dst == 'bf16x2' and src != 'ue8m0x2':
                f.version = '9.2'   # S:20191
            F.append(f)
    # stochastic rounding: each destination's inputs in every source position, crossed with structured random bits
    rs = [('bf16x2', 'bf16', 2, list(range(-136, -118)) + list(range(-3, 4)) + list(range(124, 128))),
          ('f16x2', 'f16', 2, range(-28, 17)), ('e4m3x4', 'e4m3', 4, range(-12, 10)),
          ('e5m2x4', 'e5m2', 4, range(-19, 17)), ('e2m3x4', 'e2m3', 4, range(-6, 5)),
          ('e3m2x4', 'e3m2', 4, range(-8, 7)), ('e2m1x4', 'e2m1', 4, range(-4, 5))]
    for dst, fmt, nsrc, binades in rs:
        xs = rs_inputs(fmt, rng, binades)
        n = len(xs)
        offs = [0, n // 4 + 1, n // 2 + 3, 3 * n // 4 + 5][:nsrc]
        rows = []
        for r in RBITS:
            rows += [[xs[(i + o) % n] for o in offs] + [r] for i in range(n)]
        for _ in range(2):
            rows += [[xs[(i + o) % n] for o in offs] + [rng.r.getrandbits(32)] for i in range(n)]
        rows += [[rng.r.getrandbits(32) for _ in range(nsrc + 1)] for _ in range(512)]
        srcs = [(f"%r{i + 1}", 'f32', 32) for i in range(nsrc)] + [('%r6', 'val', 32)]
        ops = '%r1, %r2' if nsrc == 2 else '{%r1, %r2, %r3, %r4}'
        d, dk = ('%rs5', 'h') if dst == 'e2m1x4' else ('%r5', 'r')
        mods = ['', '.relu', '.satfinite', '.relu.satfinite'] if nsrc == 2 else ['.satfinite', '.relu.satfinite']
        for md in mods:
            f = Form(f"cvt.rs{md}.{dst}.f32", 'rs', [f"cvt.rs{md}.{dst}.f32 {d}, {ops}, %r6;"], srcs, [(d, dk)])
            f.rows = rows
            F.append(f)
    # the corpus's float spellings, on the harness's float edges and random rows
    for line, ns, dst, note in (("fma.rm.f32 %r5, %r1, %r2, %r3;", 3, ('%r5', 'r'), ''),
                                ("sub.ftz.f32 %r5, %r1, %r2;", 2, ('%r5', 'r'), ''),
                                ("setp.equ.f32 %p5, %r1, %r2;", 2, ('%p5', 'p'), ''),
                                ("setp.equ.f32 %p5, %r1, 0f7F800000;", 1, ('%p5', 'p'), '.inf'),
                                ("setp.equ.f32 %p5, %r1, 0f00000000;", 1, ('%p5', 'p'), '.zero'),
                                ("min.ftz.f32 %r5, %r1, %r2;", 2, ('%r5', 'r'), '')):
        f = Form(line.split()[0] + note, 'float', [line], [(f"%r{i + 1}", 'f32', 32) for i in range(ns)], [dst])
        f.nrand, f.cap = 2048, 4096
        F.append(f)
    return F



def hwforms2_forms(rng):
    """TRIHWFORMS2's forms: `cvt.pack.sat` to every narrow integer type from `.s32` around each type's range;
    `set` and `setp` comparing `.bf16x2` and `.f16x2` at every comparison and destination type, both halves crossed
    over each format's edges; `cvt` to `.tf32` from `.f32` in every mode and modifier on values whose 13 dropped bits
    sit at, below and above the tie; and `cvt.rn.scaled::n2::ue8m0.bf16x2` from the 8-, 6- and 4-bit pairs with
    `.relu` and `.satfinite`, every source code crossed with edge scale codes, and unscaled."""
    F = []
    r = rng.r
    # cvt.pack.sat: a and b around every type's range, c random
    E = set()
    for v in (0, 1, 2, 3, 7, 8, 15, 16, 126, 127, 128, 129, 254, 255, 256, 32766, 32767, 32768, 65535, 65536,
              0x7fffffff, 0x7ffffffe):
        E |= {v & 0xffffffff, (-v) & 0xffffffff, (-v - 1) & 0xffffffff}
    E = sorted(E)
    cs = [0, 0xffffffff, 0x12345678, 0x80000001]
    prow = [[a, b, cs[(i * 7 + j) % 4] if (i + j) % 3 else r.getrandbits(32)] for i, a in enumerate(E)
            for j, b in enumerate(E)]
    prow += [[rng.val(32), rng.val(32), r.getrandbits(32)] for _ in range(1024)]
    for t in ('s8', 'u8', 's4', 'u4', 's2', 'u2'):
        f = Form(f"cvt.pack.sat.{t}.s32.b32", 'pack', [f"cvt.pack.sat.{t}.s32.b32 %r5, %r1, %r2, %r3;"],
                 [('%r1', 'val', 32), ('%r2', 'val', 32), ('%r3', 'val', 32)], [('%r5', 'r')])
        f.rows = prow
        F.append(f)
    for t in ('s16', 'u16'):
        f = Form(f"cvt.pack.sat.{t}.s32", 'pack', [f"cvt.pack.sat.{t}.s32 %r5, %r1, %r2;"],
                 [('%r1', 'val', 32), ('%r2', 'val', 32)], [('%r5', 'r')])
        f.rows = [x[:2] for x in prow]
        F.append(f)
    # set and setp on packed halves: the edge cross product in the low halves and, shifted, in the high ones
    cmps = ['eq', 'ne', 'lt', 'le', 'gt', 'ge', 'equ', 'neu', 'ltu', 'leu', 'gtu', 'geu', 'num', 'nan']
    for fmt in ('bf16', 'f16'):
        es = fedges(fmt)
        pairs = [(x, y) for x in es for y in es]
        n = len(pairs)
        rows = [[pairs[i][0] | pairs[(i * 5 + 3) % n][0] << 16, pairs[i][1] | pairs[(i * 5 + 3) % n][1] << 16]
                for i in range(n)]
        rows += [[a, a] for a, _ in rows[:200]] + [[a, a ^ 0x80008000] for a, _ in rows[:200]]
        rows += [[rng.fcls(fmt + 'x2'), rng.fcls(fmt + 'x2')] for _ in range(512)]
        x2 = fmt + 'x2'
        ftzs = ['', '.ftz'] if fmt == 'f16' else ['']
        for c in cmps:
            for fz in ftzs:
                for dt in ('u32', 's32', x2):
                    f = Form(f"set.{c}{fz}.{dt}.{x2}", 'setx2', [f"set.{c}{fz}.{dt}.{x2} %r5, %r1, %r2;"],
                             [('%r1', 'val', 32), ('%r2', 'val', 32)], [('%r5', 'r')])
                    f.rows = rows
                    F.append(f)
                f = Form(f"setp.{c}{fz}.{x2}", 'setx2', [f"setp.{c}{fz}.{x2} %p5|%p6, %r1, %r2;"],
                         [('%r1', 'val', 32), ('%r2', 'val', 32)], [('%p5', 'p'), ('%p6', 'p')])
                f.rows = rows
                F.append(f)
        prows = [x + [i % 2] for i, x in enumerate(rows)]
        for line in (f"set.lt.and.s32.{x2} %r5, %r1, %r2, %p1;", f"set.equ.xor.{x2}.{x2} %r5, %r1, %r2, !%p1;",
                     f"set.gt.or.u32.{x2} %r5, %r1, %r2, %p1;"):
            f = Form(line.split()[0], 'setx2', [line], [('%r1', 'val', 32), ('%r2', 'val', 32), ('%p1', 'pred', 1)],
                     [('%r5', 'r')])
            f.rows = prows
            F.append(f)
        f = Form(f"setp.ltu.or.{x2}", 'setx2', [f"setp.ltu.or.{x2} %p5|%p6, %r1, %r2, !%p1;"],
                 [('%r1', 'val', 32), ('%r2', 'val', 32), ('%p1', 'pred', 1)], [('%p5', 'p'), ('%p6', 'p')])
        f.rows = prows
        F.append(f)
    # cvt to tf32: the 13 dropped bits at, below and above the tie, kept bit even and odd, every binade's edge
    lows = [0, 1, 0xfff, 0x1000, 0x1001, 0x1fff, 0x0800, 0x17ff]
    xs = set(fedges('f32'))
    for ex in list(range(0, 4)) + list(range(110, 140)) + list(range(250, 255)):
        for _ in range(3):
            top = r.getrandbits(10)
            for lo in lows:
                for sg in (0, 1):
                    xs.add(sg << 31 | ex << 23 | top << 13 | lo)
    for top in (0, 1, 0x3fe, 0x3ff):
        for lo in lows:
            xs |= {254 << 23 | top << 13 | lo, 1 << 31 | 254 << 23 | top << 13 | lo, top << 13 | lo}
    xs |= {0x7f800000 | v for v in (1, 0xfff, 0x1000, 0x1fff, 0x2000, 0x400000, 0x7fffff)}
    xs |= {0xff800000 | v for v in (1, 0x1000, 0x400000)}
    xs |= {r.getrandbits(32) for _ in range(1024)}
    trows = [[x] for x in sorted(xs)]
    for md in ('rn', 'rz'):
        for q in ('', '.satfinite', '.relu', '.satfinite.relu'):
            f = Form(f"cvt.{md}{q}.tf32.f32", 'tf32', [f"cvt.{md}{q}.tf32.f32 %r5, %r1;"], [('%r1', 'f32', 32)],
                     [('%r5', 'r')])
            f.rows = trows
            F.append(f)
    for q in ('', '.satfinite'):
        f = Form(f"cvt.rna{q}.tf32.f32", 'tf32', [f"cvt.rna{q}.tf32.f32 %r5, %r1;"], [('%r1', 'f32', 32)],
                 [('%r5', 'r')])
        f.rows = trows
        F.append(f)
    # scaled up-conversion to bf16x2: every source code, each half's scale an edge code or random
    sc = [0, 1, 2, 0x3f, 0x70, 0x7e, 0x7f, 0x80, 0x81, 0x8f, 0xc0, 0xf0, 0xfd, 0xfe, 0xff]
    # (`.e2m1x2` takes a `.b8` source, S:19646, which the harness's registers do not hold)
    for src, w in (('e4m3x2', 16), ('e5m2x2', 16), ('e2m3x2', 16), ('e3m2x2', 16)):
        codes = range(1 << w)
        rows = []
        for i, a in enumerate(codes):
            for k in range(1):
                lo = sc[(i * 7 + 3 * k) % len(sc)] if (i + k) % 4 else r.getrandbits(8)
                hi = sc[(i * 11 + 5 * k + 1) % len(sc)] if (i + k) % 5 else r.getrandbits(8)
                rows.append([a, lo | hi << 8])
        for s in range(256):
            for _ in range(8):
                rows.append([r.getrandbits(w), s | r.choice(sc + [r.getrandbits(8)]) << 8])
                rows.append([r.getrandbits(w), s << 8 | r.choice(sc + [r.getrandbits(8)])])
        for q in ('', '.relu', '.satfinite', '.relu.satfinite'):
            line = f"cvt.rn{q}.scaled::n2::ue8m0.bf16x2.{src} %r5, %rs1, %rs2;"
            f = Form(f"cvt.rn{q}.scaled.bf16x2.{src}", 'scaled', [line], [('%rs1', 'val', 16), ('%rs2', 'val', 16)],
                     [('%r5', 'r')])
            f.rows = rows
            f.version = '9.2'
            F.append(f)
        f = Form(f"cvt.rn.bf16x2.{src}", 'scaled', [f"cvt.rn.bf16x2.{src} %r5, %rs1;"], [('%rs1', 'val', 16)],
                 [('%r5', 'r')])
        f.rows = [[a] for a in codes]
        f.version = '9.2'
        F.append(f)
    return F

COMPUTE = ('add', 'sub', 'mul', 'mad', 'div', 'rem', 'min', 'max', 'neg', 'abs', 'and', 'or', 'xor', 'not', 'shl', 'shr',
           'bfe', 'bfi', 'brev', 'bfind', 'lop3', 'setp', 'selp', 'set', 'cvt', 'mov', 'fma', 'rcp')
IMM = re.compile(r'^-?(0[xX][0-9a-fA-F]+|0[fFdD][0-9a-fA-F]+|\d+)$')
PREFIX = {'%p': 'p', '%r': 'r', '%rd': 'd', '%rs': 'h', '%f': 'r', '%fd': 'd'}


def kernel_forms():
    """Every distinct register computation of the 22 central kernels (`kernels/index.json`, `central`) with an
    immediate operand: its opcode and immediates verbatim, each distinct register a test register of its kind (a
    repeated source stays repeated), a float register's values in the opcode's last floating-point type."""
    root = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'kernels', 'in-scope')
    idx = json.load(open(os.path.join(root, 'index.json')))
    pat = re.compile(r'^\s+(?:@!?%p\d+\s+)?([a-z][a-z0-9._:]*)\s+([^;{}|]*);')
    seen, F = {}, []
    for k in idx['kernels']:
        if not k.get('central'):
            continue
        for line in open(os.path.join(root, k['file'])):
            m = pat.match(line)
            if not m or m.group(1).split('.')[0] not in COMPUTE or m.group(1).startswith('cvta'):
                continue
            op, args = m.group(1), [a.strip() for a in m.group(2).split(',')]
            if len(args) < 2 or not any(IMM.match(a) for a in args[1:]):
                continue
            kinds = []
            for a in args:
                if IMM.match(a):
                    kinds.append(None)
                    continue
                r = re.fullmatch(r'(%[a-z]+)\d+', a)
                if not r or r.group(1) not in PREFIX:
                    break
                kinds.append(PREFIX[r.group(1)])
            else:
                types = [t for t in op.split('.') if t in FCLS]
                regs, n, srcs, text = {}, {'h': 0, 'r': 0, 'd': 0, 'p': 0}, [], []
                dk = kinds[0]
                d = '%p5' if dk == 'p' else reg(dk, 5)
                for a, kd in zip(args[1:], kinds[1:]):
                    if kd is None:
                        text.append(a)
                        continue
                    if a not in regs:
                        n[kd] += 1
                        regs[a] = reg(kd, n[kd])
                        w = KINDS[kd][1]
                        cls = 'pred' if kd == 'p' else types[-1] if types and FCLS[types[-1]][2] == kd else 'val'
                        srcs.append((regs[a], cls, w))
                    text.append(regs[a])
                if max(n.values()) > 4:
                    continue
                key = f"{op} {', '.join([d] + text)};"
                if key in seen:
                    seen[key].count += 1
                    continue
                f = Form(f"k{len(F):04d}", 'kernel', [key], srcs, [(d, dk)], f"{k['id']}")
                f.count = 1
                f.nrand, f.cap = 64, 256
                seen[key] = f
                F.append(f)
    return F


# Chains: each step one of these, on registers of its kinds: (template, source kinds, destination kind). The 16-bit
# producers before 16-bit consumers are T923's shape (whether a 16-bit result reaches its consumer narrow).
STEPS = [
    ("add.u32 {d}, {a}, {b};", 'rr', 'r'), ("sub.s32 {d}, {a}, {b};", 'rr', 'r'), ("mul.lo.s32 {d}, {a}, {b};", 'rr', 'r'),
    ("mul.hi.s32 {d}, {a}, {b};", 'rr', 'r'), ("mul.hi.u32 {d}, {a}, {b};", 'rr', 'r'),
    ("mad.lo.s32 {d}, {a}, {b}, {c};", 'rrr', 'r'), ("shl.b32 {d}, {a}, {b};", 'rr', 'r'),
    ("shr.s32 {d}, {a}, {b};", 'rr', 'r'), ("shr.u32 {d}, {a}, {b};", 'rr', 'r'), ("and.b32 {d}, {a}, {b};", 'rr', 'r'),
    ("xor.b32 {d}, {a}, {b};", 'rr', 'r'), ("not.b32 {d}, {a};", 'r', 'r'), ("min.s32 {d}, {a}, {b};", 'rr', 'r'),
    ("max.u32 {d}, {a}, {b};", 'rr', 'r'), ("neg.s32 {d}, {a};", 'r', 'r'), ("bfe.s32 {d}, {a}, {b}, {c};", 'rrr', 'r'),
    ("bfe.u32 {d}, {a}, {b}, {c};", 'rrr', 'r'), ("bfi.b32 {d}, {a}, {b}, {c}, {e};", 'rrrr', 'r'),
    ("brev.b32 {d}, {a};", 'r', 'r'), ("bfind.u32 {d}, {a};", 'r', 'r'), ("bfind.s32 {d}, {a};", 'r', 'r'),
    ("lop3.b32 {d}, {a}, {b}, {c}, 0xe8;", 'rrr', 'r'), ("div.s32 {d}, {a}, {b};", 'rr', 'r'),
    ("rem.u32 {d}, {a}, {b};", 'rr', 'r'), ("selp.b32 {d}, {a}, {b}, {p};", 'rrp', 'r'),
    ("setp.lt.s32 {d}, {a}, {b};", 'rr', 'p'), ("setp.hi.u32 {d}, {a}, {b};", 'rr', 'p'),
    ("setp.ne.u32 {d}, {a}, {b};", 'rr', 'p'), ("and.pred {d}, {a}, {b};", 'pp', 'p'), ("not.pred {d}, {a};", 'p', 'p'),
    ("cvt.u16.u32 {d}, {a};", 'r', 'h'), ("cvt.s32.s16 {d}, {a};", 'h', 'r'), ("cvt.u32.u16 {d}, {a};", 'h', 'r'),
    ("neg.s16 {d}, {a};", 'h', 'h'), ("add.u16 {d}, {a}, {b};", 'hh', 'h'), ("sub.s16 {d}, {a}, {b};", 'hh', 'h'),
    ("mul.lo.s16 {d}, {a}, {b};", 'hh', 'h'), ("not.b16 {d}, {a};", 'h', 'h'), ("shr.s16 {d}, {a}, {b};", 'hr', 'h'),
    ("shl.b16 {d}, {a}, {b};", 'hr', 'h'), ("max.s16 {d}, {a}, {b};", 'hh', 'h'), ("min.u16 {d}, {a}, {b};", 'hh', 'h'),
    ("setp.gt.s16 {d}, {a}, {b};", 'hh', 'p'), ("setp.lt.u16 {d}, {a}, {b};", 'hh', 'p'),
    ("mul.wide.s32 {d}, {a}, {b};", 'rr', 'd'), ("mul.wide.u16 {d}, {a}, {b};", 'hh', 'r'),
    ("cvt.s64.s32 {d}, {a};", 'r', 'd'), ("cvt.u32.u64 {d}, {a};", 'd', 'r'), ("shr.u64 {d}, {a}, {b};", 'dr', 'd'),
    ("shr.s64 {d}, {a}, {b};", 'dr', 'd'), ("add.s64 {d}, {a}, {b};", 'dd', 'd'), ("mul.hi.u64 {d}, {a}, {b};", 'dd', 'd'),
    ("mad.wide.s32 {d}, {a}, {b}, {c};", 'rrd', 'd'), ("setp.lt.s64 {d}, {a}, {b};", 'dd', 'p'),
    ("mov.b64 {{{d}, {d2}}}, {a};", 'd', 'rr'), ("mov.b64 {d}, {{{a}, {b}}};", 'rr', 'd'),
    ("mov.b32 {d}, {{{a}, {b}}};", 'hh', 'r'), ("mov.b32 {{{d}, {d2}}}, {a};", 'r', 'hh'),
]


def chain_forms(rng, k):
    """K random chains of two to four steps over fresh registers: each step's sources are earlier destinations or
    inputs (at most two inputs of each kind, and two predicates); every destination is stored."""
    F = []
    for n in range(k):
        steps = rng.r.randint(2, 4)
        avail = {'h': [], 'r': [], 'd': [], 'p': []}
        inputs = []
        fresh = {'h': 8, 'r': 8, 'd': 8, 'p': 8}
        lines, dsts = [], []

        def src(kind, first):
            pool = avail[kind]
            used_inputs = [i for i in inputs if kind_of(i[0]) == kind]
            if pool and (first or rng.r.random() < 0.6):
                return rng.r.choice(pool)
            if len(used_inputs) < 2:
                i = len(used_inputs) + 1
                rname = reg(kind, i)
                inputs.append((rname, 'pred' if kind == 'p' else 'val', KINDS[kind][1] if kind != 'p' else 1))
                return rname
            return rng.r.choice(used_inputs)[0]

        for s in range(steps):
            # prefer a step that reads the previous destination
            last = dsts[-1][1] if dsts else None
            cands = [t for t in STEPS if last is None or last in t[1]]
            tmpl, sk, dk = rng.r.choice(cands)
            names = {}
            first_used = False
            letters = ['a', 'b', 'c', 'e']
            if sk == 'rrp':
                letters = ['a', 'b', 'p']
            for key, kind in zip(letters, sk):
                use_last = (not first_used) and last is not None and kind == last
                names[key] = (dsts[-1][0] if use_last else src(kind, False))
                first_used = first_used or use_last
            outs = []
            for i, kd in enumerate(dk):
                rname = reg(kd, fresh[kd])
                fresh[kd] += 1
                outs.append((rname, kd))
            names['d'] = outs[0][0]
            if len(outs) > 1:
                names['d2'] = outs[1][0]
            lines.append(tmpl.format(**names))
            for o in outs:
                avail[o[1]].append(o[0])
                dsts.append(o)
        # inputs in a fixed order: by kind then index
        inputs.sort(key=lambda x: ('hrdp'.index(kind_of(x[0])), x[0]))
        F.append(Form(f"chain{n:03d}", 'chain', lines, inputs, dsts))
    return F


def load_lines(f, gpu):
    """The lines moving each source in: `ld.global` from the row's slot (GPU) or `mov` of its value (litmus)."""
    out = []
    npred = 0
    for i, (r, cls, w) in enumerate(f.srcs):
        kind = kind_of(r)
        if kind == 'p':
            stage = f"%r{28 + npred}"   # at most two predicate sources: %r28, %r29
            npred += 1
            out.append((f"ld.global.u32 {stage}, [%ha2+{8 * i}];" if gpu else f"mov.u32 {stage}, {{v{i}}};"))
            out.append(f"setp.ne.u32 {r}, {stage}, 0;")
        else:
            ty = KINDS[kind][2]
            out.append(f"ld.global.{ty} {r}, [%ha2+{8 * i}];" if gpu else f"mov.{ty} {r}, {{v{i}}};")
    return out


def store_lines(f, gpu):
    out = []
    for j, (r, kind) in enumerate(f.dsts):
        if kind == 'p':
            out.append(f"selp.u32 %r27, 1, 0, {r};")
            r, kind = '%r27', 'r'
        ty = KINDS[kind][2]
        out.append(f"st.global.{ty} [%ha3+{8 * j}], {r};" if gpu else f"st.global.{ty} [o{j}], {r};")
    return out


def out_bytes(f):
    return [KINDS[k][3] for (_, k) in f.dsts]


def ptx_module(f, target):
    body = load_lines(f, True) + f.lines + store_lines(f, True)
    return f""".version {f.version}
.target {target}
.address_size 64

// TRIHWALU1 form {f.id}: thread i loads row i's sources, runs the form's lines, stores row i's destinations.
.visible .entry probe(
	.param .u64 probe_in,
	.param .u64 probe_out,
	.param .u32 probe_n
)
{{
	.reg .b16 %rs<16>;
	.reg .b32 %r<32>;
	.reg .b64 %rd<32>;
	.reg .pred %p<16>;
	.reg .b64 %ha<4>;
	.reg .b32 %hr<4>;
	.reg .pred %hp<2>;

	ld.param.u64 %ha0, [probe_in];
	ld.param.u64 %ha1, [probe_out];
	ld.param.u32 %hr0, [probe_n];
	cvta.to.global.u64 %ha0, %ha0;
	cvta.to.global.u64 %ha1, %ha1;
	mov.u32 %hr1, %ctaid.x;
	mov.u32 %hr2, %ntid.x;
	mov.u32 %hr3, %tid.x;
	mad.lo.u32 %hr1, %hr1, %hr2, %hr3;
	setp.ge.u32 %hp0, %hr1, %hr0;
	@%hp0 bra $DONE;
	mul.wide.u32 %ha2, %hr1, {8 * len(f.srcs)};
	add.s64 %ha2, %ha0, %ha2;
	mul.wide.u32 %ha3, %hr1, {8 * len(f.dsts)};
	add.s64 %ha3, %ha1, %ha3;
""" + "".join(f"\t{l}\n" for l in body) + "$DONE:\n\tret;\n}\n"


def litmus_text(f, row, results, tag):
    vals = {f"v{i}": v for i, v in enumerate(row)}
    loads = [l.format(**vals) for l in load_lines(f, False)]
    body = loads + f.lines + store_lines(f, False)
    head = [f"name alu-diff {f.id} {tag}", "expect allowed"]
    if any(kind_of(r) == 'h' for (r, _, _) in f.srcs) or any(k == 'h' for (_, k) in f.dsts) or \
            any('%rs' in l for l in f.lines):
        head.append("local .reg .b16 %rs<16>;")
    for j in range(len(f.dsts)):
        head.append(f"decl .global .align 8 .u64 o{j};")
    fin = [f"final o{j}:{nb} = 0x{v:x}" for j, (nb, v) in enumerate(zip(out_bytes(f), results))]
    return "\n".join(head + ["thread 0 0"] + ["  " + l for l in body] + fin) + "\n"


# Controls (README.md): the GPU runs the form with one instruction's meaning changed (its signedness), and the result is
# judged against the original form's litmus, so a working comparison must disagree on the rows where the meanings do.
CONTROLS = [('shr.s32', 'shr.u32 %r5, %r1, %r4;'), ('mul.hi.s64', 'mul.hi.u64 %rd5, %rd1, %rd2;'),
            ('bfe.s32', 'bfe.u32 %r5, %r1, %r2, %r3;'), ('min.s16', 'min.u16 %rs5, %rs1, %rs2;'),
            ('setp.lt.s32', 'setp.lo.u32 %p5, %r1, %r2;'), ('cvt.s32.s16', 'cvt.u32.u16 %r5, %rs1;'),
            ('add.rn.f32', 'add.rz.f32 %r5, %r1, %r2;'), ('shf.l.clamp.b32', 'shf.l.wrap.b32 %r5, %r1, %r2, %r4;')]


def all_forms(seed, chains, family='all'):
    """`all`: every family but `kernel` and `bits`; `kernel`: the central kernels' forms; `every`: `all` and `kernel`;
    `bits`: `bit_forms` (r2 and r4 ran before it). Each run carries the first seven controls with their originals, and
    every other control whose original it holds."""
    rng = Rng(seed * 7919 + 1)
    F = single_forms() + chain_forms(rng, chains) + extra_forms() + float_forms()
    by = {f.id: f for f in F + bit_forms()}
    if family == 'kernel':
        F = kernel_forms() + [by[orig] for orig, _ in CONTROLS[:7]]
    elif family == 'every':
        F = F + kernel_forms()
    elif family == 'bits':
        F = bit_forms() + [by[orig] for orig, _ in CONTROLS[:7]]
    elif family == 'hwforms':
        F = hwforms_forms(Rng(seed * 7919 + 5)) + [by[orig] for orig, _ in CONTROLS[:7]]
    elif family == 'hwforms2':
        F = hwforms2_forms(Rng(seed * 7919 + 7)) + [by[orig] for orig, _ in CONTROLS[:7]]
    ids = {f.id for f in F}
    for orig, line in CONTROLS:
        if orig not in ids:
            continue
        o = by[orig]
        c = Form(f"ctl.{orig}", 'control', [line], o.srcs, o.dsts, f"control of {orig}")
        c.control_of = orig
        F.append(c)
    return F


def cmd_forms(out, seed, nrand, chains, target, family):
    forms = all_forms(seed, chains, family)
    os.makedirs(f"{out}/ptx", exist_ok=True)
    os.makedirs(f"{out}/in", exist_ok=True)
    meta, man = [], []
    rows_of = {}
    for idx, f in enumerate(forms):
        rng = Rng(seed * 1000003 + idx)
        if getattr(f, 'control_of', None):
            rows = rows_of[f.control_of]
        elif f.rows is not None:
            rows = f.rows
        else:
            n = f.nrand if f.nrand is not None else nrand if f.family != 'chain' else max(64, nrand // 2)
            rows = rows_for(f.srcs, rng, n, f.cap or 900)
        rows_of[f.id] = rows
        with open(f"{out}/in/{f.id}.bin", 'wb') as fh:
            for r in rows:
                fh.write(b''.join(struct.pack('<Q', v) for v in r))
        with open(f"{out}/ptx/{f.id}.ptx", 'w') as fh:
            fh.write(ptx_module(f, target))
        meta.append({'id': f.id, 'family': f.family, 'lines': f.lines, 'srcs': f.srcs, 'dsts': f.dsts,
                     'note': f.note, 'rows': len(rows), 'control_of': getattr(f, 'control_of', None),
                     'sites': getattr(f, 'count', None)})
        man.append(f"{f.id}\t{len(rows)}\t{len(f.srcs)}\t{len(f.dsts)}")
    with open(f"{out}/forms.json", 'w') as fh:
        json.dump({'seed': seed, 'rand': nrand, 'chains': chains, 'forms': meta}, fh, indent=0)
    with open(f"{out}/manifest.tsv", 'w') as fh:
        fh.write("\n".join(man) + "\n")
    print(f"forms={len(forms)} rows={sum(m['rows'] for m in meta)} seed={seed}")


def read_rows(path, slots, n=None):
    """The rows of 8-byte slots in `path`; a form without sources has an empty input file and `n` rows."""
    data = open(path, 'rb').read()
    if slots == 0:
        return [[] for _ in range(n or 0)]
    return [list(struct.unpack_from(f'<{slots}Q', data, 8 * slots * i)) for i in range(len(data) // (8 * slots))]


def form_of(m):
    return Form(m['id'], m['family'], m['lines'], [tuple(s) for s in m['srcs']], [tuple(d) for d in m['dsts']],
                m.get('note', ''))


def cmd_litmus(out, results_dirs, litdir):
    """One litmus file per distinct (form, row, result) over the result directories given."""
    meta = json.load(open(f"{out}/forms.json"))
    os.makedirs(litdir, exist_ok=True)
    index = []
    nfiles = 0
    by = {m['id']: m for m in meta['forms']}
    for m in meta['forms']:
        f = form_of(m)
        # a control's results are judged by its original's lines
        lf = form_of(by[m['control_of']]) if m.get('control_of') else f
        ins = read_rows(f"{out}/in/{f.id}.bin", len(f.srcs), m["rows"])
        nb = out_bytes(f)
        seen = {}
        for rd in results_dirs:
            p = f"{rd}/{f.id}.out"
            if not os.path.exists(p):
                continue
            outs = read_rows(p, len(f.dsts))
            for i, (row, o) in enumerate(zip(ins, outs)):
                res = tuple(v & ((1 << (8 * b)) - 1) for v, b in zip(o, nb))
                key = (i, res)
                if key in seen:
                    continue
                name = f"{f.id}.{i}.{len(seen)}.litmus"
                seen[key] = name
                tag = f"row {i}" + (f" (control {f.id})" if lf is not f else "")
                with open(f"{litdir}/{name}", 'w') as fh:
                    fh.write(litmus_text(lf, row, res, tag))
                with open(f"{litdir}/{name[:-7]}.x.litmus", 'w') as fh:
                    fh.write(litmus_text(lf, row, tuple(v ^ 1 for v in res), tag + " flipped"))
                index.append(f"{name}\t{f.id}\t{i}\t{' '.join('0x%x' % v for v in res)}")
                nfiles += 1
    with open(f"{litdir}/index.tsv", 'w') as fh:
        fh.write("\n".join(index) + "\n")
    print(f"litmus files={nfiles}")


if __name__ == '__main__':
    a = sys.argv[1:]
    opts = {'--seed': '1', '--rand': '256', '--chains': '160', '--target': 'sm_103a', '--family': 'all'}
    pos = []
    while a:
        x = a.pop(0)
        if x in opts:
            opts[x] = a.pop(0)
        else:
            pos.append(x)
    if pos[0] == 'forms':
        cmd_forms(pos[1], int(opts['--seed']), int(opts['--rand']), int(opts['--chains']), opts['--target'],
                  opts['--family'])
    elif pos[0] == 'litmus':
        cmd_litmus(pos[1], pos[2:-1], pos[-1])
    else:
        sys.exit(__doc__)
