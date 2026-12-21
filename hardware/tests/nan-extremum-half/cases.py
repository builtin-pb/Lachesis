#!/usr/bin/env python3
"""Instruction table, case generator and PTX generator of the NaN-extremum half-format probe.

`cases.py inputs FILE` writes the input file, `cases.py ptx FILE` the kernels. Both are deterministic.

inputs.bin layout (little endian): magic b"NANX0001", u32 instruction count; then per instruction
a 32-byte NUL-padded name, u32 case count n, and n pairs (a, b) of u32 words. Scalar half cases keep
the operand in the low 16 bits; packed cases keep lane 0 in the low half. The output file holds,
per instruction in order, n u32 words: the stored result bits (a scalar half result zero-extended).
"""

from __future__ import annotations

from pathlib import Path
import struct
import sys

MAGIC = b"NANX0001"

# name, PTX opcode, format (f16, bf16, f32), packed, extremum (min or max), NaN modifier
INSTRUCTIONS = [
    ("min_nan_f16", "min.NaN.f16", "f16", False, "min", True),
    ("max_nan_f16", "max.NaN.f16", "f16", False, "max", True),
    ("min_nan_bf16", "min.NaN.bf16", "bf16", False, "min", True),
    ("max_nan_bf16", "max.NaN.bf16", "bf16", False, "max", True),
    ("min_nan_f16x2", "min.NaN.f16x2", "f16", True, "min", True),
    ("max_nan_f16x2", "max.NaN.f16x2", "f16", True, "max", True),
    ("min_nan_bf16x2", "min.NaN.bf16x2", "bf16", True, "min", True),
    ("max_nan_bf16x2", "max.NaN.bf16x2", "bf16", True, "max", True),
    ("min_ftz_nan_f16", "min.ftz.NaN.f16", "f16", False, "min", True),
    ("min_ftz_nan_f16x2", "min.ftz.NaN.f16x2", "f16", True, "min", True),
    # controls
    ("ctl_min_nan_f32", "min.NaN.f32", "f32", False, "min", True),
    ("ctl_max_nan_f32", "max.NaN.f32", "f32", False, "max", True),
    ("ctl_min_f16", "min.f16", "f16", False, "min", False),
    ("ctl_max_bf16x2", "max.bf16x2", "bf16", True, "max", False),
]
# constant-folding variants: every NaN-modifier instruction, operands as immediates
FOLDED = [("fold_" + i[0],) + i[1:] for i in INSTRUCTIONS if i[5]]
ALL = INSTRUCTIONS + FOLDED
NAMES = [i[0] for i in ALL]

# per format: (width, exponent mask, quiet bit, fraction mask)
LAYOUT = {"f16": (16, 0x7C00, 0x0200, 0x03FF), "bf16": (16, 0x7F80, 0x0040, 0x007F),
          "f32": (32, 0x7F800000, 0x00400000, 0x007FFFFF)}
# NaN fractions: signaling then quiet; smallest, middle, largest of each
PAYLOADS = {"f16": [0x0001, 0x00AA, 0x01FF, 0x0200, 0x02AA, 0x03FF],
            "bf16": [0x01, 0x15, 0x3F, 0x40, 0x55, 0x7F],
            "f32": [0x000001, 0x155555, 0x3FFFFF, 0x400000, 0x555555, 0x7FFFFF]}
# finite others: 1.0, -2.5, smallest and largest subnormal, +0, -0, +inf, -inf, largest finite
FINITE = {"f16": [0x3C00, 0xC100, 0x0001, 0x03FF, 0x0000, 0x8000, 0x7C00, 0xFC00, 0x7BFF],
          "bf16": [0x3F80, 0xC020, 0x0001, 0x007F, 0x0000, 0x8000, 0x7F80, 0xFF80, 0x7F7F],
          "f32": [0x3F800000, 0xC0200000, 0x00000001, 0x007FFFFF, 0, 0x80000000, 0x7F800000,
                  0xFF800000, 0x7F7FFFFF]}


def nans(fmt):
    width, exp, _, _ = LAYOUT[fmt]
    sign = 1 << (width - 1)
    return [s | exp | p for s in (0, sign) for p in PAYLOADS[fmt]]


def is_nan(fmt, w):
    _, exp, _, frac = LAYOUT[fmt]
    return w & exp == exp and w & frac != 0


def scalar_cases(fmt, finite=None):
    """(label, a, b): a NaN beside each finite (`FINITE[fmt]` unless given) in both positions, every NaN pair,
    every finite pair."""
    n, f = nans(fmt), finite or FINITE[fmt]
    out = [(f"nan-a/{x:x}/fin-b/{y:x}", x, y) for x in n for y in f]
    out += [(f"fin-a/{y:x}/nan-b/{x:x}", y, x) for x in n for y in f]
    out += [(f"nan-a/{x:x}/nan-b/{y:x}", x, y) for x in n for y in n]
    out += [(f"fin-a/{x:x}/fin-b/{y:x}", x, y) for x in f for y in f]
    return out


def other_lanes(fmt):
    """(label, a, b) pairs held by the lane that is not under test."""
    f, n = FINITE[fmt], nans(fmt)
    return [("oth-fin", f[0], f[1]), ("oth-fin-zinf", f[4], f[6]),
            ("oth-nan", n[0 + 3], n[6 + 0])]  # quiet positive min payload; signaling negative min


def packed_cases(fmt, finite=None):
    out = []
    for label, a, b in scalar_cases(fmt, finite):
        for olabel, oa, ob in other_lanes(fmt):
            out.append((f"lane0/{label}/{olabel}", a | oa << 16, b | ob << 16))
            out.append((f"lane1/{label}/{olabel}", oa | a << 16, ob | b << 16))
    return out


def fold_scalar_cases(fmt):
    """Eight NaNs (signaling and quiet, both signs, two payloads each) beside 1.0, in either position."""
    p = PAYLOADS[fmt]
    sign = 1 << (LAYOUT[fmt][0] - 1)
    n = [s | LAYOUT[fmt][1] | p[k] for s in (0, sign) for k in (0, 2, 3, 5)]
    one = FINITE[fmt][0]
    return [(f"nan-a/{x:x}/fin-b", x, one) for x in n] + [(f"fin-a/nan-b/{x:x}", one, x) for x in n]


def fold_packed_cases(fmt):
    one = FINITE[fmt][0]
    out = []
    for label, a, b in fold_scalar_cases(fmt):
        out.append((f"lane0/{label}", a | one << 16, b | one << 16))
        out.append((f"lane1/{label}", one | a << 16, one | b << 16))
    return out


def cases_for(instr):
    _, _, fmt, packed, _, _ = instr
    if instr[0].startswith("fold_"):
        return fold_packed_cases(fmt) if packed else fold_scalar_cases(fmt)
    return packed_cases(fmt) if packed else scalar_cases(fmt)


def inputs_bytes(table=None, gen=None):
    """The input file of the instructions `table` (ALL unless given), their cases from `gen` (cases_for unless given)."""
    table, gen = table or ALL, gen or cases_for
    out = bytearray(MAGIC + struct.pack("<I", len(table)))
    for instr in table:
        cs = gen(instr)
        out += instr[0].encode().ljust(32, b"\0") + struct.pack("<I", len(cs))
        for _, a, b in cs:
            out += struct.pack("<II", a, b)
    return bytes(out)


def parse_inputs(data):
    """[(name, [(a, b), ...])] from an input file."""
    assert data[:8] == MAGIC, "bad magic"
    (count,) = struct.unpack_from("<I", data, 8)
    pos, out = 12, []
    for _ in range(count):
        name = data[pos:pos + 32].rstrip(b"\0").decode()
        (n,) = struct.unpack_from("<I", data, pos + 32)
        pos += 36
        out.append((name, [struct.unpack_from("<II", data, pos + 8 * i) for i in range(n)]))
        pos += 8 * n
    assert pos == len(data), "trailing bytes"
    return out


def kernel(instr):
    name, op, fmt, packed, _, _ = instr
    if fmt == "f32":
        regs, ld, post = ".f32", "ld.global.f32", "mov.b32 %o, %z;"
    elif packed:
        regs, ld, post = ".b32", "ld.global.b32", "mov.b32 %o, %z;"
    else:
        regs, ld, post = ".b16", "ld.global.b16", "cvt.u32.u16 %o, %z;"
    return f"""
.visible .entry k_{name}(.param .u64 pa, .param .u64 pb, .param .u64 po, .param .u32 pn)
{{
    .reg .pred %p;
    .reg .b32 %n, %t, %c, %d, %o;
    .reg .b64 %a, %b, %r, %off;
    .reg {regs} %x, %y, %z;
    ld.param.u64 %a, [pa];
    ld.param.u64 %b, [pb];
    ld.param.u64 %r, [po];
    ld.param.u32 %n, [pn];
    cvta.to.global.u64 %a, %a;
    cvta.to.global.u64 %b, %b;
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
    add.u64 %r, %r, %off;
    {ld} %x, [%a];
    {ld} %y, [%b];
    {op} %z, %x, %y;
    {post}
    st.global.u32 [%r], %o;
    ret;
}}
"""


def imm(fmt, packed, w):
    return f"0f{w:08X}" if fmt == "f32" else f"0x{w:08X}" if packed else f"0x{w:04X}"


def fold_kernel(instr):
    """One thread runs every case in straight line with the operands as constants."""
    name, op, fmt, packed, _, _ = instr
    cs = cases_for(instr)
    body = ""
    for k, (_, a, b) in enumerate(cs):
        if fmt == "f32":
            body += f"    {op} %z, {imm(fmt, packed, a)}, {imm(fmt, packed, b)};\n    mov.b32 %o, %z;\n"
        else:
            mv = "mov.b32" if packed else "mov.b16"
            body += (f"    {mv} %x, {imm(fmt, packed, a)};\n    {mv} %y, {imm(fmt, packed, b)};\n"
                     f"    {op} %z, %x, %y;\n    " + ("mov.b32 %o, %z;" if packed else "cvt.u32.u16 %o, %z;") + "\n")
        body += f"    st.global.u32 [%r+{4 * k}], %o;\n"
    regs = ".f32" if fmt == "f32" else ".b32" if packed else ".b16"
    return f"""
.visible .entry k_{name}(.param .u64 pa, .param .u64 pb, .param .u64 po, .param .u32 pn)
{{
    .reg .pred %p;
    .reg .b32 %t, %o;
    .reg .b64 %r;
    .reg {regs} %x, %y, %z;
    ld.param.u64 %r, [po];
    cvta.to.global.u64 %r, %r;
    mov.u32 %t, %tid.x;
    mov.u32 %o, %ctaid.x;
    or.b32 %t, %t, %o;
    setp.ne.u32 %p, %t, 0;
    @%p ret;
{body}    ret;
}}
"""


PTX_HEADER = ".version 8.8\n.target sm_103a\n.address_size 64\n"


def ptx_text():
    return PTX_HEADER + "".join((fold_kernel if i[0].startswith("fold_") else kernel)(i) for i in ALL)


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] not in ("inputs", "ptx"):
        sys.exit("usage: cases.py inputs|ptx FILE")
    path = Path(sys.argv[2])
    if sys.argv[1] == "inputs":
        path.write_bytes(inputs_bytes())
    else:
        path.write_text(ptx_text())
