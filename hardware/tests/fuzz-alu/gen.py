#!/usr/bin/env python3
"""TRIFUZZ1's single-thread fuzzer (README.md): random straight-line PTX over register computations, literals and
initialized variables, run on the GPU through alu-diff's harness and decided by `evtchk` as single-thread litmus files.

    gen.py pool OUT
        every spelling of `grammar()` (PTX's syntax blocks, wider than the front end's table), each with all-register
        sources and with each source in turn an immediate: OUT/pool/stmts.tsv (id, spelling, immediates, statement)
        and one module per variant, OUT/pool/ptx/<id>.ptx, for `pool.sh` (ptxas 13.3, 12.9 and the front end).
    gen.py progs OUT --seed S --count N [--rows R] [--len A-B]
        N programs over the variants every assembler and the front end accept (OUT/pool/accept.tsv): OUT/forms.json,
        OUT/ptx/<id>.ptx (entry `probe`, as alu-diff's harness takes), OUT/in/<id>.bin, OUT/manifest.tsv.
    gen.py litmus OUT LITDIR TWINS RESULTS... [--maxrows K]
        one single-thread litmus file per distinct (program, row, result) over the result directories (alu-diff's
        `run.sh` OUT/<tag>/res; the first K rows only with --maxrows), and for a TWINS share of them (0 to 1) a twin with every result's bit 0 flipped;
        LITDIR/index.tsv (file, program, row, tags, values).
    gen.py feeds OUT [--seed S]
        every accepted variant with each integer register source written just before by a float instruction of its
        width, the shape of the ptxas shift-count conversion (T1690): forms as `progs` writes them.
    gen.py slice OUT PROG ROW RESULTDIR LITDIR
        a FAIL's localization: for each statement of PROG, a litmus file running it alone on the values the machine
        gave its sources in row ROW, its result the machine's (README.md, Minimizing).

A program's lines are one text for both sides: the GPU entry loads each input from its row's slot, the litmus thread
moves the same value in, both run the lines verbatim and store each destination register. Every statement writes
fresh registers (a guarded one first copies its old value by `mov`), so each register's stored value is the one its
statement computed.
"""
import importlib.util
import json
import os
import random
import struct
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location('aludiff', os.path.join(HERE, '..', 'alu-diff', 'gen.py'))
alu = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(alu)

VERSION = '8.8'
TARGET = 'sm_103a'
# register kinds: prefix, bits, the mov/ld/st type of a whole register, bytes stored
KIND = {'h': ('%hh', 16, 'b16', 2), 'r': ('%ww', 32, 'b32', 4), 'd': ('%dd', 64, 'b64', 8), 'p': ('%pp', 1, None, 4)}
KW = {'h': 16, 'r': 32, 'd': 64}
STAGE, SELP = '%ww63', '%ww62'          # a predicate input's staging word; a predicate output's word
NREG = 64

# ---------------------------------------------------------------------------------------------------------- grammar
# A spelling: (template, destinations, sources). A destination is a kind; a source (kind, class, mode): class names its
# values (`i16`, `i32`, `i64`, `amt`, `lut`, `pred`, or a float class of alu-diff's FCLS), mode `r` a register or an
# immediate, `R` a register only, `I` an immediate only, `N` a predicate register that may be negated. The template
# has `{d0}`… and `{s0}`….

INT = [('u16', 'h'), ('s16', 'h'), ('u32', 'r'), ('s32', 'r'), ('u64', 'd'), ('s64', 'd')]
BIT = [('b16', 'h'), ('b32', 'r'), ('b64', 'd')]
WIDER = {'h': 'r', 'r': 'd'}
RND = ['.rn', '.rz', '.rm', '.rp']
IRND = ['.rni', '.rzi', '.rmi', '.rpi']
ICMP = ['eq', 'ne', 'lt', 'le', 'gt', 'ge']
UCMP = ['lo', 'ls', 'hi', 'hs']
FCMP = ['eq', 'ne', 'lt', 'le', 'gt', 'ge', 'equ', 'neu', 'ltu', 'leu', 'gtu', 'geu', 'num', 'nan']
HALF = [('f16', 'h'), ('bf16', 'h'), ('f16x2', 'r'), ('bf16x2', 'r')]
CVT = [('u8', 'h', 8), ('s8', 'h', 8), ('u16', 'h', 16), ('s16', 'h', 16), ('u32', 'r', 32), ('s32', 'r', 32),
       ('u64', 'd', 64), ('s64', 'd', 64), ('f16', 'h', 16), ('bf16', 'h', 16), ('f32', 'r', 32), ('f64', 'd', 64)]


def ic(k):
    return f"i{KW[k]}"


def tmpl(op, nd, ns, sep=', '):
    return f"{op} " + sep.join([f"{{d{i}}}" for i in range(nd)] + [f"{{s{i}}}" for i in range(ns)]) + ';'


def grammar():
    G = []

    def add(op, dsts, srcs, t=None):
        G.append((t or tmpl(op, len(dsts), len(srcs)), list(dsts), list(srcs)))

    def r(k, c=None, m='r'):
        return (k, c or ic(k), m)

    # integer arithmetic (S:9400-10400)
    for t, k in INT:
        sg = t[0] == 's'
        for op in ('add', 'sub', 'mul.lo', 'mul.hi', 'div', 'rem', 'min', 'max'):
            add(f"{op}.{t}", [k], [r(k), r(k)])
        for op in ('mad.lo', 'mad.hi'):
            add(f"{op}.{t}", [k], [r(k), r(k), r(k)])
        add(f"sad.{t}", [k], [r(k), r(k), r(k)])
        if k in WIDER:
            w = WIDER[k]
            add(f"mul.wide.{t}", [w], [r(k), r(k)])
            add(f"mad.wide.{t}", [w], [r(k), r(k), r(w)])
        if sg:
            add(f"abs.{t}", [k], [r(k)])
            add(f"neg.{t}", [k], [r(k)])
    for op in ('add.sat.s32', 'sub.sat.s32', 'min.relu.s32', 'max.relu.s32'):
        add(op, ['r'], [r('r'), r('r')])
    add('mad.hi.sat.s32', ['r'], [r('r')] * 3)
    for t in ('u16x2', 's16x2'):
        for op in ('min', 'max'):
            add(f"{op}.{t}", ['r'], [r('r'), r('r')])
    for op in ('min.relu.s16x2', 'max.relu.s16x2'):
        add(op, ['r'], [r('r'), r('r')])
    for t in ('u32', 's32'):
        for m in ('lo', 'hi'):
            add(f"mul24.{m}.{t}", ['r'], [r('r'), r('r')])
            add(f"mad24.{m}.{t}", ['r'], [r('r')] * 3)
    add('mad24.hi.sat.s32', ['r'], [r('r')] * 3)
    for t, k in (('b32', 'r'), ('b64', 'd')):
        add(f"popc.{t}", ['r'], [r(k)])
        add(f"clz.{t}", ['r'], [r(k)])
        add(f"brev.{t}", [k], [r(k)])
    for t, k in (('u32', 'r'), ('s32', 'r'), ('u64', 'd'), ('s64', 'd')):
        add(f"bfind.{t}", ['r'], [r(k)])
        add(f"bfind.shiftamt.{t}", ['r'], [r(k)])
        add(f"bfe.{t}", [k], [r(k), r('r', 'amt'), r('r', 'amt')])
    add('bfi.b32', ['r'], [r('r'), r('r'), r('r', 'amt'), r('r', 'amt')])
    add('bfi.b64', ['d'], [r('d'), r('d'), r('r', 'amt'), r('r', 'amt')])
    add('fns.b32', ['r'], [r('r'), r('r', 'amt'), r('r', 'i32')])
    for m in ('clamp', 'wrap'):
        for t in ('u32', 's32'):
            add(f"szext.{m}.{t}", ['r'], [r('r'), r('r', 'amt')])
        add(f"bmsk.{m}.b32", ['r'], [r('r', 'amt'), r('r', 'amt')])
    for a in ('u32', 's32'):
        for b in ('u32', 's32'):
            add(f"dp4a.{a}.{b}", ['r'], [r('r')] * 3)
            for m in ('lo', 'hi'):
                add(f"dp2a.{m}.{a}.{b}", ['r'], [r('r')] * 3)
    # logic and shifts (S:16100-16500, S:17400)
    for t, k in BIT:
        for op in ('and', 'or', 'xor'):
            add(f"{op}.{t}", [k], [r(k), r(k)])
        add(f"not.{t}", [k], [r(k)])
        add(f"cnot.{t}", [k], [r(k)])
        add(f"shl.{t}", [k], [r(k), r('r', 'amt')])
        for s in ('b', 'u', 's'):
            add(f"shr.{s}{t[1:]}", [k], [r(k), r('r', 'amt')])
    for op in ('and', 'or', 'xor'):
        add(f"{op}.pred", ['p'], [('p', 'pred', 'R'), ('p', 'pred', 'R')])
    add('not.pred', ['p'], [('p', 'pred', 'R')])
    add('lop3.b32', ['r'], [r('r'), r('r'), r('r'), ('r', 'lut', 'I')])
    for b in ('and', 'or'):
        add(f"lop3.{b}.b32", ['r', 'p'], [r('r'), r('r'), r('r'), ('r', 'lut', 'I'), ('p', 'pred', 'N')],
            t=f"lop3.{b}.b32 {{d0}}|{{d1}}, {{s0}}, {{s1}}, {{s2}}, {{s3}}, {{s4}};")
    for d in ('l', 'r'):
        for m in ('clamp', 'wrap'):
            add(f"shf.{d}.{m}.b32", ['r'], [r('r'), r('r'), r('r', 'amt')])
    for m in ('', '.f4e', '.b4e', '.rc8', '.ecl', '.ecr', '.rc16'):
        add(f"prmt.b32{m}", ['r'], [r('r'), r('r'), r('r', 'i32')])
    # floating point, f32 and f64 (S:11600-13500); unmarked add/sub/mul are left out (D-UNF, README.md)
    for rn in RND:
        for ftz in ('', '.ftz'):
            for sat in ('', '.sat'):
                for op in ('add', 'sub', 'mul', 'fma', 'mad'):
                    n = 3 if op in ('fma', 'mad') else 2
                    add(f"{op}{rn}{ftz}{sat}.f32", ['r'], [r('r', 'f32')] * n)
            for op in ('add', 'sub', 'mul', 'fma'):
                n = 3 if op == 'fma' else 2
                add(f"{op}{rn}{ftz}.f32x2", ['d'], [r('d', 'f32x2')] * n)
            add(f"div{rn}{ftz}.f32", ['r'], [r('r', 'f32')] * 2)
            add(f"rcp{rn}{ftz}.f32", ['r'], [r('r', 'f32')])
            add(f"sqrt{rn}{ftz}.f32", ['r'], [r('r', 'f32')])
        for op in ('add', 'sub', 'mul', 'fma', 'div'):
            n = 3 if op == 'fma' else 2
            add(f"{op}{rn}.f64", ['d'], [r('d', 'f64')] * n)
        add(f"rcp{rn}.f64", ['d'], [r('d', 'f64')])
        add(f"sqrt{rn}.f64", ['d'], [r('d', 'f64')])
    for ftz in ('', '.ftz'):
        for op in ('div.approx', 'div.full'):
            add(f"{op}{ftz}.f32", ['r'], [r('r', 'f32')] * 2)
        for op in ('rcp', 'sqrt', 'rsqrt', 'sin', 'cos', 'lg2', 'ex2'):
            add(f"{op}.approx{ftz}.f32", ['r'], [r('r', 'f32')])
        add(f"rsqrt.approx{ftz}.f64", ['d'], [r('d', 'f64')])
        add(f"abs{ftz}.f32", ['r'], [r('r', 'f32')])
        add(f"neg{ftz}.f32", ['r'], [r('r', 'f32')])
        for nan in ('', '.NaN'):
            for xs in ('', '.xorsign.abs'):
                for op in ('min', 'max'):
                    add(f"{op}{ftz}{nan}{xs}.f32", ['r'], [r('r', 'f32')] * 2)
            for op in ('min', 'max'):
                add(f"{op}{ftz}{nan}.f32", ['r'], [r('r', 'f32')] * 3)
        add(f"testp.finite{ftz}.f32", ['p'], [r('r', 'f32')])
    add('rcp.approx.ftz.f64', ['d'], [r('d', 'f64')])
    for op in ('abs', 'neg', 'min', 'max', 'copysign'):
        n = 1 if op in ('abs', 'neg') else 2
        add(f"{op}.f64", ['d'], [r('d', 'f64')] * n)
    add('copysign.f32', ['r'], [r('r', 'f32')] * 2)
    for op in ('finite', 'infinite', 'number', 'notanumber', 'normal', 'subnormal'):
        add(f"testp.{op}.f32", ['p'], [r('r', 'f32')])
        add(f"testp.{op}.f64", ['p'], [r('d', 'f64')])
    add('tanh.approx.f32', ['r'], [r('r', 'f32')])
    # half precision (S:13600-14600)
    for t, k in HALF:
        bf = t.startswith('bf')
        for ftz in ([''] if bf else ['', '.ftz']):
            for sat in ([''] if bf else ['', '.sat']):
                for op in ('add', 'sub', 'mul'):
                    add(f"{op}.rn{ftz}{sat}.{t}", [k], [r(k, t)] * 2)
                add(f"fma.rn{ftz}{sat}.{t}", [k], [r(k, t)] * 3)
            add(f"fma.rn{ftz}.relu.{t}", [k], [r(k, t)] * 3)
            add(f"neg{ftz}.{t}", [k], [r(k, t)])
            add(f"abs{ftz}.{t}", [k], [r(k, t)])
            for nan in ('', '.NaN'):
                for xs in ('', '.xorsign.abs'):
                    for op in ('min', 'max'):
                        add(f"{op}{ftz}{nan}{xs}.{t}", [k], [r(k, t)] * 2)
        add(f"tanh.approx.{t}", [k], [r(k, t)])
        add(f"ex2.approx{'.ftz' if bf else ''}.{t}", [k], [r(k, t)])
        for op in ('add', 'sub', 'mul'):
            add(f"{op}.{t}", [k], [r(k, t)] * 2)
    # comparisons and selection (S:15550-15900)
    for t, k in INT + BIT:
        cmps = ICMP + (UCMP if t[0] in 'ub' else []) if t[0] != 'b' else ['eq', 'ne'] + UCMP
        for c in cmps:
            add(f"setp.{c}.{t}", ['p'], [r(k), r(k)])
            add(f"setp.{c}.{t}", ['p', 'p'], [r(k), r(k)], t=f"setp.{c}.{t} {{d0}}|{{d1}}, {{s0}}, {{s1}};")
            for b in ('and', 'or', 'xor'):
                add(f"setp.{c}.{b}.{t}", ['p'], [r(k), r(k), ('p', 'pred', 'N')])
            for dt in ('u32', 's32', 'f32'):
                add(f"set.{c}.{dt}.{t}", ['r'], [r(k), r(k)])
        add(f"selp.{t}", [k], [r(k), r(k), ('p', 'pred', 'R')])
    for t, k in (('f32', 'r'), ('f64', 'd'), ('f16', 'h'), ('bf16', 'h')):
        for c in FCMP:
            for ftz in ([''] if t in ('f64', 'bf16') else ['', '.ftz']):
                add(f"setp.{c}{ftz}.{t}", ['p'], [r(k, t), r(k, t)])
                add(f"setp.{c}.and{ftz}.{t}", ['p'], [r(k, t), r(k, t), ('p', 'pred', 'N')])
                for dt in ('u32', 's32', 'f32'):
                    add(f"set.{c}{ftz}.{dt}.{t}", ['r'], [r(k, t), r(k, t)])
    for t, k in (('f16x2', 'r'), ('bf16x2', 'r')):
        for c in FCMP:
            add(f"setp.{c}.{t}", ['p', 'p'], [r(k, t), r(k, t)], t=f"setp.{c}.{t} {{d0}}|{{d1}}, {{s0}}, {{s1}};")
            add(f"set.{c}.{t}.{t}", ['r'], [r(k, t), r(k, t)])
    for t in ('f32', 'f64'):
        add(f"selp.{t}", ['r' if t == 'f32' else 'd'], [r('r' if t == 'f32' else 'd', t)] * 2 + [('p', 'pred', 'R')])
    for dt, k in (('u32', 'r'), ('s32', 'r'), ('f32', 'r'), ('u64', 'd'), ('s64', 'd'), ('f64', 'd')):
        add(f"slct.{dt}.s32", [k], [r(k), r(k), r('r')])
        add(f"slct.{dt}.f32", [k], [r(k), r(k), r('r', 'f32')])
        add(f"slct.ftz.{dt}.f32", [k], [r(k), r(k), r('r', 'f32')])
    # conversions (S:19620-19700): every pair, each rounding the syntax admits, `.ftz`, `.sat`, and wider registers
    for dt, dk, dw in CVT:
        for at, ak, aw in CVT:
            df, af = dt[0] in 'fb', at[0] in 'fb'
            ac = at if af else f"i{aw if aw > 8 else 16}"
            if df and af:
                rnds = IRND if dt == at else [''] if dw > aw else RND
            elif df:
                rnds = RND
            elif af:
                rnds = IRND
            else:
                rnds = ['']
            for rn in rnds:
                for ftz in ([''] if not (af or df) else ['', '.ftz']):
                    for sat in ('', '.sat'):
                        add(f"cvt{rn}{ftz}{sat}.{dt}.{at}", [dk], [(ak, ac, 'r')])
            if not df and dw <= 16:
                add(f"cvt{rnds[0]}.{dt}.{at}", ['r'], [(ak, ac, 'r')])
            if not af and aw <= 16:
                add(f"cvt{rnds[0]}.{dt}.{at}", [dk], [('r', 'i32', 'r')])
    for rn in ('.rn', '.rz'):
        for relu in ('', '.relu'):
            for sf in ('', '.satfinite'):
                add(f"cvt{rn}{relu}{sf}.f16x2.f32", ['r'], [r('r', 'f32')] * 2)
                add(f"cvt{rn}{relu}{sf}.bf16x2.f32", ['r'], [r('r', 'f32')] * 2)
                add(f"cvt{rn}{relu}{sf}.f16.f32", ['h'], [r('r', 'f32')])
                add(f"cvt{rn}{relu}{sf}.bf16.f32", ['h'], [r('r', 'f32')])
                add(f"cvt{rn}{sf}{relu}.tf32.f32", ['r'], [r('r', 'f32')])
    add('cvt.rna.tf32.f32', ['r'], [r('r', 'f32')])
    add('cvt.rna.satfinite.tf32.f32', ['r'], [r('r', 'f32')])
    for f8 in ('e4m3x2', 'e5m2x2'):
        for relu in ('', '.relu'):
            add(f"cvt.rn.satfinite{relu}.{f8}.f32", ['h'], [r('r', 'f32')] * 2)
            add(f"cvt.rn.satfinite{relu}.{f8}.f16x2", ['h'], [r('r', 'f16x2')])
            add(f"cvt.rn{relu}.f16x2.{f8}", ['r'], [r('h', f8)])
    for c in ('u8', 's8', 'u16', 's16'):
        add(f"cvt.pack.sat.{c}.s32.b32", ['r'], [r('r'), r('r'), r('r')])
        if c in ('u16', 's16'):
            add(f"cvt.pack.sat.{c}.s32", ['r'], [r('r'), r('r')])
    # moves, packing and unpacking
    for t, k in INT + BIT + [('f32', 'r'), ('f64', 'd')]:
        add(f"mov.{t}", [k], [r(k, t if t[0] == 'f' else None)])
    add('mov.pred', ['p'], [('p', 'pred', 'R')])
    add('mov.b32', ['r'], [r('h', 'i16', 'R')] * 2, t="mov.b32 {d0}, {{{s0}, {s1}}};")
    add('mov.b64', ['d'], [r('r', 'i32', 'R')] * 2, t="mov.b64 {d0}, {{{s0}, {s1}}};")
    add('mov.b64', ['d'], [r('h', 'i16', 'R')] * 4, t="mov.b64 {d0}, {{{s0}, {s1}, {s2}, {s3}}};")
    add('mov.b32', ['h', 'h'], [r('r', 'i32', 'R')], t="mov.b32 {{{d0}, {d1}}}, {s0};")
    add('mov.b64', ['r', 'r'], [r('d', 'i64', 'R')], t="mov.b64 {{{d0}, {d1}}}, {s0};")
    add('mov.b64', ['h'] * 4, [r('d', 'i64', 'R')], t="mov.b64 {{{d0}, {d1}, {d2}, {d3}}}, {s0};")
    return G


# ---------------------------------------------------------------------------------------------------------- literals
def int_lit(rng, w, v=None, signed_ok=True):
    """An integer literal of a w-bit value: decimal, negative decimal, hex (either case), octal or binary, sometimes
    with the unsigned suffix (S:2385-2412)."""
    r = rng.r
    if v is None:
        v = r.choice(alu.edges(w)) if r.random() < 0.4 else rng.val(w)
    k = r.random()
    sv = v - (1 << w) if v >> (w - 1) else v
    if k < 0.3:
        s = str(v)
    elif k < 0.45 and signed_ok and sv < 0:
        s = str(sv)
    elif k < 0.75:
        s = '0x%x' % v if r.random() < 0.6 else '0X%X' % v
    elif k < 0.85:
        s = '0%o' % v if v else '0'
    else:
        s = '0b' + bin(v)[2:]
    if r.random() < 0.1 and not s.startswith('-'):
        s += 'U'
    return s


def float_lit(rng, cls):
    """A float literal of a value of class cls: `0f` (single, f32 only), `0d` (double; at `.f32` a value it holds
    exactly) or an exact decimal number (S:2414-2442). The front end refuses by name a literal its type does not hold
    exactly and a `0f` literal at `.f64`, so neither is drawn."""
    r = rng.r
    k = r.random()
    if cls == 'f64':
        if k < 0.8:
            return '0d%016X' % rng.fcls('f64')
    elif k < 0.6:
        return '0f%08X' % rng.fcls('f32')
    elif k < 0.85:
        x = struct.unpack('<f', struct.pack('<I', rng.fcls('f32')))[0]
        if x == x:
            return '0d%016X' % struct.unpack('<Q', struct.pack('<d', x))[0]
        return '0f7FC00000'
    return r.choice(['1.5', '-2.75', '3.0e5', '-0.0', '65504.0', '0.5', '6.103515625e-05', '-1.0', '2.0', '0.0',
                     '1e2', '0.25', '1048576.0', '-0.125'])


def literal(rng, cls):
    if cls == 'lut':
        v = rng.r.randrange(256)
        return int_lit(rng, 8, v, False)
    if cls == 'amt':
        return int_lit(rng, 32, rng.amt() & 0xffffffff, False)
    if cls.startswith('i'):
        return int_lit(rng, int(cls[1:]))
    return float_lit(rng, cls)


def pool_literal(cls):
    return {'lut': '0x96', 'amt': '3', 'f64': '0d3FF8000000000000'}.get(cls, '0f3FC00000' if cls[0] in 'fbe' else '3')


def alu_class(cls, kind):
    """alu-diff's input class and width for a source register first read at class cls."""
    if cls in alu.FCLS:
        return cls, KW[kind]
    if cls == 'amt':
        return 'amt', 32
    if cls == 'pred':
        return 'pred', 1
    return 'val', KW[kind]


# ---------------------------------------------------------------------------------------------------------- pool
def variants(G):
    """Each spelling with all-register sources, and with each `r` source in turn an immediate."""
    for gi, (t, dk, sk) in enumerate(G):
        yield gi, ()
        for i, (_, _, m) in enumerate(sk):
            if m == 'r':
                yield gi, (i,)


def stmt_text(G, gi, imms, regs=None):
    """The statement of variant (gi, imms) on test registers (the pool's) or the given names."""
    t, dk, sk = G[gi]
    vals, n = {}, {k: 1 for k in KIND}
    for i, k in enumerate(dk):
        vals[f'd{i}'] = f"{KIND[k][0]}{n[k]}"
        n[k] += 1
    for i, (k, c, m) in enumerate(sk):
        if m == 'I' or i in imms:
            vals[f's{i}'] = pool_literal(c)
        else:
            vals[f's{i}'] = f"{KIND[k][0]}{n[k]}"
            n[k] += 1
    return t.format(**vals)


def reg_decls():
    return "".join(f"\t.reg .{'pred' if k == 'p' else KIND[k][2]} {KIND[k][0]}<{NREG}>;\n" for k in KIND)


def cmd_pool(out):
    G = grammar()
    os.makedirs(f"{out}/pool/ptx", exist_ok=True)
    rows = []
    for n, (gi, imms) in enumerate(variants(G)):
        vid = f"v{n:05d}"
        s = stmt_text(G, gi, imms)
        rows.append(f"{vid}\t{gi}\t{','.join(map(str, imms))}\t{s}")
        with open(f"{out}/pool/ptx/{vid}.ptx", 'w') as fh:
            fh.write(f".version {VERSION}\n.target {TARGET}\n.address_size 64\n\n.visible .entry probe()\n{{\n"
                     f"{reg_decls()}\t{s}\n\tret;\n}}\n")
    with open(f"{out}/pool/stmts.tsv", 'w') as fh:
        fh.write("\n".join(rows) + "\n")
    print(f"spellings={len(G)} variants={len(rows)}")


def read_accept(out):
    """The variants pool.sh accepted: (gi, imms) of each line `vid gi imms ...` of accept.tsv."""
    acc = []
    for line in open(f"{out}/pool/accept.tsv"):
        p = line.rstrip('\n').split('\t')
        acc.append((int(p[1]), tuple(int(x) for x in p[2].split(',') if x)))
    return acc


# ---------------------------------------------------------------------------------------------------------- programs
LD_TYPES = {1: ['u8', 's8', 'b8'], 2: ['u16', 's16', 'b16'], 4: ['u32', 's32', 'b32', 'f32'],
            8: ['u64', 's64', 'b64', 'f64']}
LD_KINDS = {1: 'hhrd', 2: 'hhrd', 4: 'rrrd', 8: 'd'}
VAR_TYPES = ['u8', 's8', 'b8', 'u16', 's16', 'b16', 'u32', 's32', 'b32', 'f32', 'u64', 's64', 'b64', 'f64']


def type_size(t):
    return int(t[1:]) // 8


def make_var(rng, name):
    """A module-scope variable with an initializer (or none): its declaration and (name, space, type, count)."""
    r = rng.r
    space = '.global'   # the front end refuses `ld.const` by name (S:3009-3010)
    t = r.choice(VAR_TYPES)
    n = r.choice([1, 1, 2, 4, 4, 8])
    sz = type_size(t)

    def lit():
        if t[0] == 'f':
            return float_lit(rng, t)
        return int_lit(rng, 8 * sz)
    k = r.random()
    if n == 1 and r.random() < 0.5:
        decl = f"{space} .{t} {name}" + ('' if k < 0.1 else f" = {lit()}") + ';'
    else:
        m = n if k < 0.6 else r.randint(1, n) if k < 0.9 else 0
        init = '' if m == 0 else ' = {' + ', '.join(lit() for _ in range(m)) + '}'
        decl = f"{space} .align 16 .{t} {name}[{n}]{init};"
        if n == 1 and r.random() < 0.5:
            decl = decl.replace('[1]', '[]') if m else decl
    return decl, (name, space[1:], t, n)


def is_havoc(t):
    """A spelling whose result the model leaves as any value of the width (`Instr.havoc`, D-FL): a float-to-integer
    `cvt`, `sin`, `cos`, and the half-precision and `.f64` approximations. Comparing such a result says nothing, and the
    checker tries it over every written word, so programs leave these out (the pool's decode covers their reading)."""
    parts = t.split()[0].split('.')
    if parts[0] in ('sin', 'cos'):
        return True
    if 'approx' in parts and parts[-1] != 'f32':
        return True
    return parts[0] == 'cvt' and parts[-1] in ('f16', 'bf16', 'f32', 'f64') and parts[-2] in [t for t, _, _ in CVT[:8]]


def is_open(t):
    """An approximate `.f32` result (`Instr.approx`): a value within PTX's bound, which the checker tries over nearby
    and written words; their combinations grow with each one, so a program holds at most one (README.md)."""
    parts = t.split()[0].split('.')
    return parts[0] in ('lg2', 'ex2', 'tanh', 'rsqrt') or 'approx' in parts or 'full' in parts


class Prog:
    def __init__(self, pid, rng, G, pool, length):
        r = rng.r
        self.id, self.lines, self.stmts, self.decls, self.srcs, self.dsts = pid, [], [], [], [], []
        self.avail = {k: [] for k in KIND}
        self.next = {k: 1 for k in KIND}
        self.rng = rng
        vars_ = []
        for j in range(r.choice([0, 0, 1, 1, 2])):
            d, v = make_var(rng, f"g{j}")
            self.decls.append(d)
            vars_.append(v)
        fams = {}
        for gi, imms in pool:
            if is_havoc(G[gi][0]):
                continue
            fams.setdefault(G[gi][0].split()[0].split('.')[0], []).append((gi, imms))
        names = sorted(fams)
        nopen = 0
        for _ in range(length):
            if vars_ and r.random() < 0.2:
                self.load(r.choice(vars_))
                continue
            while True:
                gi, imms = r.choice(fams[r.choice(names)])
                if not is_open(G[gi][0]) or nopen == 0:
                    break
            nopen += is_open(G[gi][0])
            if r.random() < 0.6:
                imms = ()                    # immediates in a fifth of statements or so
            self.emit(G, gi, imms)

    def fresh(self, k):
        n = self.next[k]
        self.next[k] += 1
        assert n < NREG - 2, 'registers'
        return f"{KIND[k][0]}{n}"

    def src(self, k, cls):
        r = self.rng.r
        pool = self.avail[k]
        if pool and r.random() < 0.75:
            return pool[-1] if r.random() < 0.35 else r.choice(pool)
        reg = self.fresh(k)
        c, w = alu_class(cls, k)
        self.srcs.append((reg, c, w))
        pool.append(reg)
        return reg

    def guard(self, kinds):
        r = self.rng.r
        if not self.avail['p'] or r.random() > 0.12 or any(not self.avail[k] for k in kinds):
            return None
        return ('!' if r.random() < 0.3 else '') + r.choice(self.avail['p'])

    def finish(self, line, reads, outs, g):
        pre = []
        if g:
            for d, k in outs:
                pre.append(f"mov.{'pred' if k == 'p' else KIND[k][2]} {d}, {self.rng.r.choice(self.avail[k])};")
            line = f"@{g} {line}"
            reads = reads + [g.lstrip('!')]
        self.lines += pre + [line]
        self.stmts.append({'pre': pre, 'line': line, 'reads': sorted(set(reads)), 'writes': [d for d, _ in outs]})
        for d, k in outs:
            self.avail[k].append(d)
            self.dsts.append((d, k))

    def emit(self, G, gi, imms):
        t, dk, sk = G[gi]
        r = self.rng.r
        vals, reads = {}, []
        for i, (k, c, m) in enumerate(sk):
            if m == 'I' or i in imms:
                vals[f's{i}'] = literal(self.rng, c)
            elif m == 'N':
                p = self.src('p', 'pred')
                reads.append(p)
                vals[f's{i}'] = ('!' if r.random() < 0.3 else '') + p
            else:
                vals[f's{i}'] = self.src(k, c)
                reads.append(vals[f's{i}'])
        g = self.guard(dk)
        outs = []
        for i, k in enumerate(dk):
            d = self.fresh(k)
            vals[f'd{i}'] = d
            outs.append((d, k))
        self.finish(t.format(**vals), reads, outs, g)

    def load(self, v):
        name, space, t, n = v
        r = self.rng.r
        sz = type_size(t)
        i = r.randrange(n)
        vec = ''
        if sz >= 2 and n >= 2 and r.random() < 0.3:
            m = 4 if sz <= 4 and n >= 4 and r.random() < 0.5 else 2
            i = r.randrange(n // m) * m
            vec = f"v{m}."
        lt = r.choice(LD_TYPES[sz])
        k = r.choice(LD_KINDS[sz])
        if lt[0] == 'f':
            k = 'r' if sz == 4 else 'd'
        m = int(vec[1]) if vec else 1
        g = self.guard([k])
        outs = [(self.fresh(k), k) for _ in range(m)]
        regs = ', '.join(d for d, _ in outs)
        dst = f"{{{regs}}}" if vec else regs
        addr = f"[{name}+{i * sz}]" if i else f"[{name}]"
        self.finish(f"ld.{space}.{vec}{lt} {dst}, {addr};", [], outs, g)


def load_lines(p, gpu):
    out = []
    for i, (reg, cls, w) in enumerate(p['srcs']):
        k = reg_kind(reg)
        if k == 'p':
            out.append(f"ld.global.u32 {STAGE}, [%ha2+{8 * i}];" if gpu else f"mov.u32 {STAGE}, {{v{i}}};")
            out.append(f"setp.ne.u32 {reg}, {STAGE}, 0;")
        else:
            ty = {'h': 'u16', 'r': 'u32', 'd': 'u64'}[k]
            out.append(f"ld.global.{ty} {reg}, [%ha2+{8 * i}];" if gpu else f"mov.{ty} {reg}, {{v{i}}};")
    return out


def store_lines(p, gpu):
    out = []
    for j, (reg, k) in enumerate(p['dsts']):
        if k == 'p':
            out.append(f"selp.u32 {SELP}, 1, 0, {reg};")
            reg, k = SELP, 'r'
        ty = {'h': 'u16', 'r': 'u32', 'd': 'u64'}[k]
        out.append(f"st.global.{ty} [%ha3+{8 * j}], {reg};" if gpu else f"st.global.{ty} [o{j}], {reg};")
    return out


def reg_kind(reg):
    for k, (pre, _, _, _) in KIND.items():
        if reg.startswith(pre):
            return k
    raise ValueError(reg)


def out_bytes(p):
    return [KIND[k][3] for (_, k) in p['dsts']]


def ptx_module(p):
    body = load_lines(p, True) + p['lines'] + store_lines(p, True)
    decls = "".join(d + "\n" for d in p['decls'])
    return f""".version {VERSION}
.target {TARGET}
.address_size 64

// TRIFUZZ1 program {p['id']}: thread i loads row i's inputs, runs the program, stores every destination.
{decls}
.visible .entry probe(
	.param .u64 probe_in,
	.param .u64 probe_out,
	.param .u32 probe_n
)
{{
{reg_decls()}	.reg .b64 %ha<4>;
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
	mul.wide.u32 %ha2, %hr1, {8 * max(1, len(p['srcs']))};
	add.s64 %ha2, %ha0, %ha2;
	mul.wide.u32 %ha3, %hr1, {8 * len(p['dsts'])};
	add.s64 %ha3, %ha1, %ha3;
""" + "".join(f"\t{l}\n" for l in body) + "$DONE:\n\tret;\n}\n"


def litmus_text(p, row, results, tag):
    vals = {f"v{i}": v for i, v in enumerate(row)}
    body = [l.format(**vals) for l in load_lines(p, False)] + p['lines'] + store_lines(p, False)
    head = [f"name fuzz-alu {p['id']} {tag}", "expect allowed"]
    head += [f"local .reg .{'pred' if k == 'p' else KIND[k][2]} {KIND[k][0]}<{NREG}>;" for k in KIND]
    head += [f"decl {d}" for d in p['decls']]
    head += [f"decl .global .align 8 .u64 o{j};" for j in range(len(p['dsts']))]
    fin = [f"final o{j}:{nb} = 0x{v:x}" for j, (nb, v) in enumerate(zip(out_bytes(p), results))]
    return "\n".join(head + ["thread 0 0"] + ["  " + l for l in body] + fin) + "\n"


def input_rows(srcs, rng, n):
    """n distinct rows (fewer if they repeat): each input independently one of its class's edge values (alu-diff's
    `src_values`) or, as often, a random value of its class (`rand_of`)."""
    edges = [alu.src_values(c, rng, w) for (_, c, w) in srcs]
    seen, rows = set(), []
    for _ in range(n):
        row = tuple(rng.r.choice(e) if rng.r.random() < 0.5 else alu.rand_of(c, rng, w)
                    for e, (_, c, w) in zip(edges, srcs))
        if row not in seen:
            seen.add(row)
            rows.append(list(row))
    return rows


def cmd_progs(out, seed, count, nrows, lo, hi):
    G = grammar()
    pool = read_accept(out)
    os.makedirs(f"{out}/ptx", exist_ok=True)
    os.makedirs(f"{out}/in", exist_ok=True)
    meta, man = [], []
    for n in range(count):
        rng = alu.Rng(seed * 1000003 + n)
        pid = f"s{seed}p{n:05d}"
        pr = Prog(pid, rng, G, pool, rng.r.randint(lo, hi))
        if not pr.dsts:
            continue
        p = {'id': pid, 'lines': pr.lines, 'stmts': pr.stmts, 'decls': pr.decls, 'srcs': pr.srcs, 'dsts': pr.dsts}
        rows = input_rows(pr.srcs, rng, nrows) if pr.srcs else [[]]
        p['rows'] = len(rows)
        with open(f"{out}/in/{pid}.bin", 'wb') as fh:
            for row in rows:
                fh.write(b''.join(struct.pack('<Q', v) for v in row) if row else struct.pack('<Q', 0))
        with open(f"{out}/ptx/{pid}.ptx", 'w') as fh:
            fh.write(ptx_module(p))
        meta.append(p)
        man.append(f"{pid}\t{len(rows)}\t{max(1, len(pr.srcs))}\t{len(pr.dsts)}")
    with open(f"{out}/forms.json", 'w') as fh:
        json.dump({'seed': seed, 'rows': nrows, 'forms': meta}, fh, indent=0)
    with open(f"{out}/manifest.tsv", 'w') as fh:
        fh.write("\n".join(man) + "\n")
    print(f"programs={len(meta)} rows={sum(m['rows'] for m in meta)} seed={seed}")


def read_rows(path, slots):
    data = open(path, 'rb').read()
    return [list(struct.unpack_from(f'<{slots}Q', data, 8 * slots * i)) for i in range(len(data) // (8 * slots))]


def cmd_litmus(out, litdir, twins, results_dirs, maxrows=None):
    """results_dirs: OUT/<tag>/res directories; a file is written once per distinct (program, row, result)."""
    meta = json.load(open(f"{out}/forms.json"))
    os.makedirs(litdir, exist_ok=True)
    index, nfiles, ntw = [], 0, 0
    for p in meta['forms']:
        ins = read_rows(f"{out}/in/{p['id']}.bin", max(1, len(p['srcs'])))
        nb = out_bytes(p)
        seen = {}
        for rd in results_dirs:
            tag = os.path.basename(os.path.dirname(rd.rstrip('/')))
            path = f"{rd}/{p['id']}.out"
            if not os.path.exists(path):
                continue
            for i, (row, o) in enumerate(zip(ins, read_rows(path, len(p['dsts'])))):
                if maxrows is not None and i >= maxrows:
                    break
                res = tuple(v & ((1 << (8 * b)) - 1) for v, b in zip(o, nb))
                key = (i, res)
                if key in seen:
                    seen[key][1].append(tag)
                    continue
                name = f"{p['id']}.{i}.{len(seen)}.litmus"
                seen[key] = (name, [tag])
                row = row if p['srcs'] else []
                with open(f"{litdir}/{name}", 'w') as fh:
                    fh.write(litmus_text(p, row, res, f"row {i}"))
                if random.Random(f"{name}").random() < twins:
                    with open(f"{litdir}/{name[:-7]}.x.litmus", 'w') as fh:
                        fh.write(litmus_text(p, row, tuple(v ^ 1 for v in res), f"row {i} flipped"))
                    ntw += 1
                nfiles += 1
        for (i, res), (name, tags) in seen.items():
            index.append(f"{name}\t{p['id']}\t{i}\t{','.join(tags)}\t{' '.join('0x%x' % v for v in res)}")
    with open(f"{litdir}/index.tsv", 'w') as fh:
        fh.write("\n".join(index) + "\n")
    print(f"litmus files={nfiles} twins={ntw}")


def cmd_slice(out, pid, row, resdir, litdir):
    """Each statement of the program alone, its sources moved in at the values the machine gave them in this row (an
    input's row value, or the stored result of the statement that wrote it), its destinations' finals the machine's;
    also OUT2 = litdir/gen, a program table with one single-statement form per statement for the GPU (README.md)."""
    meta = json.load(open(f"{out}/forms.json"))
    p = next(m for m in meta['forms'] if m['id'] == pid)
    ins = read_rows(f"{out}/in/{pid}.bin", max(1, len(p['srcs'])))[row]
    res = read_rows(f"{resdir}/{pid}.out", len(p['dsts']))[row]
    val = {s[0]: v for s, v in zip(p['srcs'], ins)}
    nb = dict((d, b) for (d, _), b in zip(p['dsts'], out_bytes(p)))
    for (d, k), v in zip(p['dsts'], res):
        val[d] = v & ((1 << (8 * nb[d])) - 1)
    os.makedirs(litdir, exist_ok=True)
    gen = f"{litdir}/gen"
    os.makedirs(f"{gen}/ptx", exist_ok=True)
    os.makedirs(f"{gen}/in", exist_ok=True)
    forms, man = [], []
    for j, s in enumerate(p['stmts']):
        reads = [x for x in s['reads'] if x not in s['writes']]
        srcs = [(x, 'pred' if reg_kind(x) == 'p' else 'val', 1 if reg_kind(x) == 'p' else KW[reg_kind(x)]) for x in reads]
        # a guarded statement's destinations were copied first: their old values are sources too
        pre_srcs = []
        for l in s['pre']:
            old = l.rstrip(';').split(',')[1].strip()
            if old not in reads:
                pre_srcs.append((old, 'pred' if reg_kind(old) == 'p' else 'val', 1 if reg_kind(old) == 'p' else KW[reg_kind(old)]))
        srcs += pre_srcs
        q = {'id': f"{pid}.r{row}.st{j}", 'lines': s['pre'] + [s['line']], 'stmts': [s], 'decls': p['decls'],
             'srcs': srcs, 'dsts': [(d, reg_kind(d)) for d in s['writes']], 'rows': 1}
        rowv = [val[x[0]] if reg_kind(x[0]) != 'p' else int(val[x[0]] != 0) for x in srcs]
        resv = tuple(val[d] for d, _ in q['dsts'])
        with open(f"{litdir}/{q['id']}.litmus", 'w') as fh:
            fh.write(litmus_text(q, rowv, resv, f"slice of row {row}"))
        with open(f"{gen}/in/{q['id']}.bin", 'wb') as fh:
            fh.write(b''.join(struct.pack('<Q', v) for v in rowv) if rowv else struct.pack('<Q', 0))
        with open(f"{gen}/ptx/{q['id']}.ptx", 'w') as fh:
            fh.write(ptx_module(q))
        forms.append(q)
        man.append(f"{q['id']}\t1\t{max(1, len(srcs))}\t{len(q['dsts'])}")
    with open(f"{gen}/forms.json", 'w') as fh:
        json.dump({'seed': 0, 'rows': 1, 'forms': forms}, fh, indent=0)
    with open(f"{gen}/manifest.tsv", 'w') as fh:
        fh.write("\n".join(man) + "\n")
    print(f"slices={len(forms)}")


def cmd_feeds(out, seed):
    """Every accepted variant with an integer source in a register, that source written just before by a floating-point
    instruction of its width (`add.rn.f32`, `add.rn.f64`; `add.rn.f16` at 16 bits) on loaded values: the shape in which
    ptxas converted a shift's count (T1690). One form per (variant, source), 8 rows."""
    G = grammar()
    pool = read_accept(out)
    prod = {'r': ('add.rn.f32', 'r'), 'd': ('add.rn.f64', 'd'), 'h': ('add.rn.f16', 'h')}
    os.makedirs(f"{out}/ptx", exist_ok=True)
    os.makedirs(f"{out}/in", exist_ok=True)
    rng = alu.Rng(seed)
    meta, man = [], []
    for gi, imms in pool:
        if imms or is_havoc(G[gi][0]) or is_open(G[gi][0]):
            continue
        t, dk, sk = G[gi]
        for j, (k, c, m) in enumerate(sk):
            if k == 'p' or c in alu.FCLS or m != 'r':
                continue
            vals, srcs, n = {}, [], {kk: 1 for kk in KIND}
            for i, (kk, cc, mm) in enumerate(sk):
                if mm == 'I':
                    vals[f's{i}'] = literal(rng, cc)
                    continue
                r = f"{KIND[kk][0]}{n[kk]}"
                n[kk] += 1
                vals[f's{i}'] = r
                if i != j:
                    srcs.append((r, *alu_class(cc, kk)))
            x = f"{KIND[k][0]}{n[k]}"
            n[k] += 1
            srcs.append((x, {'r': 'f32', 'd': 'f64', 'h': 'f16'}[k], KW[k]))
            dsts = [(vals[f's{j}'], k)]
            for i, kk in enumerate(dk):
                vals[f'd{i}'] = f"{KIND[kk][0]}{n[kk]}"
                n[kk] += 1
                dsts.append((vals[f'd{i}'], kk))
            lines = [f"{prod[k][0]} {vals[f's{j}']}, {x}, {x};", t.format(**vals)]
            pid = f"f{len(meta):05d}"
            rows = input_rows(srcs, rng, 8)
            q = {'id': pid, 'lines': lines, 'stmts': [], 'decls': [], 'srcs': srcs, 'dsts': dsts, 'rows': len(rows)}
            with open(f"{out}/in/{pid}.bin", 'wb') as fh:
                for row in rows:
                    fh.write(b''.join(struct.pack('<Q', v) for v in row))
            with open(f"{out}/ptx/{pid}.ptx", 'w') as fh:
                fh.write(ptx_module(q))
            meta.append(q)
            man.append(f"{pid}\t{len(rows)}\t{len(srcs)}\t{len(dsts)}")
    with open(f"{out}/forms.json", 'w') as fh:
        json.dump({'seed': seed, 'rows': 8, 'forms': meta}, fh, indent=0)
    with open(f"{out}/manifest.tsv", 'w') as fh:
        fh.write("\n".join(man) + "\n")
    print(f"forms={len(meta)}")


if __name__ == '__main__':
    a = sys.argv[1:]
    opts = {'--seed': '1', '--count': '100', '--rows': '32', '--len': '3-12', '--maxrows': ''}
    pos = []
    while a:
        x = a.pop(0)
        if x in opts:
            opts[x] = a.pop(0)
        else:
            pos.append(x)
    cmd = pos[0]
    if cmd == 'pool':
        cmd_pool(pos[1])
    elif cmd == 'progs':
        lo, hi = map(int, opts['--len'].split('-'))
        cmd_progs(pos[1], int(opts['--seed']), int(opts['--count']), int(opts['--rows']), lo, hi)
    elif cmd == 'litmus':
        cmd_litmus(pos[1], pos[2], float(pos[3]), pos[4:], int(opts['--maxrows']) if opts['--maxrows'] else None)
    elif cmd == 'feeds':
        cmd_feeds(pos[1], int(opts['--seed']))
    elif cmd == 'slice':
        cmd_slice(pos[1], pos[2], int(pos[3]), pos[4], pos[5])
    else:
        sys.exit(__doc__)
