#!/usr/bin/env python3
"""Stage the witness and Lean expectations, then grade every returned half word."""

from contextlib import ExitStack
from hashlib import sha256
from pathlib import Path
import argparse
import gzip
import json
import lzma
import math
import re
import struct
import sys

from cases import AB, A_WORDS, C, C_WORDS, K, N, cases

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SOURCES = (
    "kernels/in-scope/gluon-blocked-matmul.ptx",
    "Lachesis/lake-manifest.json",
    "Lachesis/lean-toolchain",
    "Lachesis/Model/Numerics.lean",
    "Lachesis/Proofs/Spec.lean",
    "Lachesis/Proofs/Kernels/GluonBlockedMatmul/Spec.lean",
    "hardware/tests/gluon-chain/Expect.lean",
)
SENTINEL = 0x7e00

# Binary16 -> binary64 and the following power-of-two rescaling are exact.
UNITS = tuple(int(x * (1 << 24)) if math.isfinite(x) else None for (x,) in
              struct.iter_unpack("<e", struct.pack("<65536H", *range(65536))))


def digest(data):
    return sha256(data).hexdigest()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def witness_header():
    source = ROOT / "hardware/tests/minitwins/twin-specs.json"
    spec = next(s for s in json.loads(source.read_text())["specs"]
                if s["id"] == "gluon-blocked-matmul")
    launch, entry = spec["launch"], spec["entry"]
    require(entry == "blocked_matmul_kernel" and
            (launch["grid"], launch["block"], launch["cluster"], launch["dyn_shared_bytes"]) ==
            ([1, 1, 1], [128, 1, 1], [1, 1, 1], 16408), "witness launch changed")
    buffers = spec["buffers"]
    require([b["name"] for b in buffers] == ["a_buf", "b_buf", "c_buf", "scr0", "scr1"],
            "witness buffers changed")
    maps, params = launch["tensor_maps"], launch["params"]
    prefix = entry + "_param_"
    require(len(maps) == 3, "witness needs three maps")
    require(params[prefix + "2"] == K and
            [params[prefix + str(i)] for i in (15, 16)] ==
            [{"addr_of": "scr0"}, {"addr_of": "scr1"}], "witness argument layout changed")

    def braces(values):
        return "{" + ", ".join(map(str, values)) + "}"

    map_rows = []
    for descriptor, offset, buffer, dims in zip(
            maps, (0, 5, 10), buffers, ([128, 64], [64, 128], [64, 64])):
        require(descriptor["location"] == {"space": "param", "symbol": prefix + str(offset), "offset": 0}
                and descriptor["global_symbol"] == buffer["name"]
                and descriptor["elem_bits"] == 16 and descriptor["dims"] == dims
                and descriptor["strides_bytes"] == [2 * dims[0]]
                and descriptor["box"] == [64, 64] and descriptor["elem_strides"] == [1, 1]
                and (descriptor["swizzle"], descriptor["interleave"], descriptor["oob_fill"]) ==
                ("128B", "none", "zero"), f"witness map changed for {buffer['name']}")
        map_rows.append("    {" + ", ".join((
            braces(descriptor["dims"]), str(descriptor["strides_bytes"][0]),
            braces(descriptor["box"]), braces(descriptor["elem_strides"]))) + "},")
    narrow = braces(params[prefix + str(i)] for i in (1, 2, 6, 7, 11, 12))
    wide = braces(params[prefix + str(i)] for i in (3, 4, 8, 9, 13, 14))
    return f"""// Generated from the gluon-blocked-matmul entry of minitwins/twin-specs.json.
#pragma once
#include <array>
#include <cstdint>

namespace witness {{
struct Map {{
    std::uint64_t dims[2], stride;
    std::uint32_t box[2], elementStrides[2];
}};
inline constexpr Map maps[] = {{
{chr(10).join(map_rows)}
}};
inline constexpr char entry[] = "{entry}";
inline constexpr unsigned grid[] = {braces(launch["grid"])};
inline constexpr unsigned block[] = {braces(launch["block"])};
inline constexpr unsigned cluster[] = {braces(launch["cluster"])};
inline constexpr unsigned shared = {launch["dyn_shared_bytes"]};
inline constexpr unsigned sizes[] = {braces(b["size_bytes"] for b in buffers)};
inline constexpr unsigned alignments[] = {braces(b["align"] for b in buffers)};
inline constexpr std::array<std::uint32_t, 6> narrow = {narrow};
inline constexpr std::array<std::uint64_t, 6> wide = {wide};
}}
"""


def inputs_and_index():
    ab = bytearray()
    index = ["record\tcase\ti\tj\tcontrol"]
    for number, row in enumerate(cases()):
        ab.extend(row.inputs)
        i, j = row.cell if row.cell is not None else ("-", "-")
        control = f"{row.control:04x}" if row.control is not None else "-"
        index.append(f"{number}\t{row.name}\t{i}\t{j}\t{control}")
    return bytes(ab), ("\n".join(index) + "\n").encode()


def validate_model(rows, model):
    require(len(model) == C.size * len(rows), f"Lean model size {len(model)} disagrees with the case count")
    for (name, i, j, control), tile in zip(rows, C.iter_unpack(model)):
        require(SENTINEL not in tile, f"{name}: model contains C's unwritten sentinel")
        if i is not None:
            active = i * N + j
            require(not any(word for c, word in enumerate(tile) if c != active),
                    f"{name}: model has a nonzero word outside the directed cell")
            if control is not None:
                require(tile[active] == control,
                        f"{name}: control expected {control:04x}, Lean gave {tile[active]:04x}")
            require((UNITS[tile[active]] is None) == name.startswith("overflow-control-"),
                    f"{name}: unexpected model overflow classification")


def records(index):
    for expected, line in enumerate(index.decode().splitlines()[1:]):
        number, name, i, j, control = line.split("\t")
        require(int(number) == expected, "row index is out of order")
        yield (name, int(i) if i != "-" else None, int(j) if j != "-" else None,
               int(control, 16) if control != "-" else None)


def seal(model_path):
    ab, index = inputs_and_index()
    model = model_path.read_bytes()
    validate_model(list(records(index)), model)
    sources = {source: digest((ROOT / source).read_bytes()) for source in SOURCES}
    files = {name: digest(data) for name, data in
             (("inputs.bin", ab), ("rows.tsv", index), ("model.bin", model))}
    (HERE / "model.bin.xz").write_bytes(lzma.compress(model, preset=6))
    (HERE / "reference.json").write_text(json.dumps({"sources": sources, "files": files},
                                                   indent=2) + "\n")


def reference():
    return json.loads((HERE / "reference.json").read_text())


def check_hashes(spec, files):
    for name, contents in files.items():
        require(digest(contents) == spec[name], f"{name}: SHA-256 differs from reference")


def prepare(out):
    spec = reference()
    check_hashes(spec["sources"], {name: (ROOT / name).read_bytes() for name in SOURCES})
    ab, index = inputs_and_index()
    model = lzma.decompress((HERE / "model.bin.xz").read_bytes())
    files = {"inputs.bin": ab, "rows.tsv": index, "model.bin": model}
    check_hashes(spec["files"], files)
    rows = list(records(index))
    validate_model(rows, model)
    for name, data in files.items():
        (out / name).write_bytes(data)
    with (out / "directed.tsv").open("w") as directed:
        directed.write("record\tcase\ti\tj\tmodel\ta_bits_by_mma\tb_bits_by_mma\n")
        for number, (row, inputs, tile) in enumerate(zip(rows, AB.iter_unpack(ab), C.iter_unpack(model))):
            name, i, j, _ = row
            if i is not None:
                a, b = half_vectors(inputs)
                directed.write(f"{number}\t{name}\t{i}\t{j}\t{tile[i * N + j]:04x}\t{stages(a[i])}\t{stages(b[j])}\n")
    (out / "launch.hpp").write_text(witness_header())
    (out / "kernel.ptx").write_bytes((ROOT / SOURCES[0]).read_bytes())
    print(f"reference_check=PASS launches={len(rows)} cells={C_WORDS * len(rows)}")


def stages(words):
    return "|".join("".join(f"{w:04x}" for w in words[k:k + 16]) for k in range(0, K, 16))


def half_vectors(ab):
    a = [ab[k:k + K] for k in range(0, A_WORDS, K)]
    b = [ab[A_WORDS + j::N] for j in range(N)]
    return a, b


def span(words):
    exact = [UNITS[w] for w in words]
    require(None not in exact, "unexpected nonfinite input")
    scale = [max(abs(x), 1024) if x else 0 for x in exact]
    return exact, scale, any(exact)


def metrics(a, b):
    av, asc, has_a = a
    bv, bsc, has_b = b
    if not (has_a and has_b):
        return 0, 1 << 57
    products = [x * y for x, y in zip(av, bv)]
    dot = sum(products)
    abs_sum = sum(map(abs, products))
    scaled_sum = sum(x * y for x, y in zip(asc, bsc))
    # dot is in 2^-48 units. The exact bound is numerator*2^-82 + 40*2049*2^-160.
    # The final positive term is smaller than one unit of the rescaled error.
    numerator = (40 * abs_sum + 4 * scaled_sum) * 2049 + (abs(dot) << 23) + (1 << 57)
    return dot, numerator


SUMMARY = ("record\tcase\tmodel_active\tobserved_active\tinput_ok\tmodel_nonfinite\tbit_differences\toutside_bound\t"
           "guarded_violations\tobserved_nonfinite\tunwritten\tfailed_control\n")
DIFFS = ("record\tcase\ti\tj\tinput_ok\tmodel\tobserved\tbit_difference\toutside_bound\t"
         "guarded_violation\tobserved_nonfinite\tunwritten\tdot_units\tbound_numerator\t"
         "a_bits_by_mma\tb_bits_by_mma\n")


def compare(out, tags):
    spec = reference()["files"]
    files = {name: (out / name).read_bytes() for name in ("inputs.bin", "rows.tsv", "model.bin")}
    check_hashes(spec, files)
    rows = list(records(files["rows.tsv"]))
    model = files["model.bin"]
    observations = []
    for tag in tags:
        require(re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9._-]*", tag), f"invalid result tag {tag}")
        data = (out / f"{tag}.actual.bin").read_bytes()
        require(len(data) == len(model), f"{tag}: incomplete C file ({len(data)} of {len(model)} bytes)")
        observations.append(C.iter_unpack(data))
    totals = [[0] * 7 for _ in tags]

    with ExitStack() as stack:
        summaries = [stack.enter_context((out / f"{tag}.summary.tsv").open("w")) for tag in tags]
        differences = [stack.enter_context(gzip.open(out / f"{tag}.differences.tsv.gz", "wt",
                                                   compresslevel=1)) for tag in tags]
        metric_file = stack.enter_context(gzip.open(out / "metrics.tsv.gz", "wt", compresslevel=1))
        metric_file.write("record\ti\tj\tdot_units\tbound_numerator\n")
        for f in summaries:
            f.write(SUMMARY)
        for f in differences:
            f.write(DIFFS)

        for number, (row, ab, expected) in enumerate(zip(rows, AB.iter_unpack(files["inputs.bin"]),
                                                        C.iter_unpack(model))):
            name, active_i, active_j, control = row
            active = active_i * N + active_j if active_i is not None else None
            a, b = half_vectors(ab)
            va, vb = list(map(span, a)), list(map(span, b))
            model_nonfinite = sum(UNITS[w] is None for w in expected)
            input_ok = int(model_nonfinite == 0)
            actual = [next(image) for image in observations]
            counts = [[0] * 5 for _ in tags]
            metric_lines = []
            for i, ai in enumerate(va):
                for j, bj in enumerate(vb):
                    cell = i * N + j
                    want = expected[cell]
                    dot, bound = metrics(ai, bj)
                    metric_lines.append(f"{number}\t{i}\t{j}\t{dot}\t{bound}\n")
                    for image, flags, diff in zip(actual, counts, differences):
                        got = image[cell]
                        value = UNITS[got]
                        nonfinite = int(value is None)
                        unwritten = int(got == SENTINEL)
                        different = int(want != got)
                        outside = int(value is not None and abs((value << 24) - dot) << 34 > bound)
                        guarded = input_ok * int(outside or nonfinite)
                        if different or outside or nonfinite:
                            fields = [number, name, i, j, input_ok, f"{want:04x}", f"{got:04x}",
                                      different, outside, guarded, nonfinite, unwritten, dot, bound,
                                      stages(a[i]), stages(b[j])]
                            diff.write("\t".join(map(str, fields)) + "\n")
                            for idx, flag in enumerate((different, outside, guarded, nonfinite, unwritten)):
                                flags[idx] += flag
            metric_file.writelines(metric_lines)
            for total, count, summary, image in zip(totals, counts, summaries, actual):
                failed_control = int(control is not None and count[0] != 0)
                words = ("-", "-") if active is None else (f"{expected[active]:04x}", f"{image[active]:04x}")
                fields = [number, name, *words, input_ok, model_nonfinite, *count, failed_control]
                summary.write("\t".join(map(str, fields)) + "\n")
                for idx, flag in enumerate((input_ok, *count, failed_control)):
                    total[idx] += flag

    for tag, (guarded_rows, bits, outside, guarded, nonfinite, unwritten, controls) in zip(tags, totals):
        if unwritten or controls:
            result = "INVALID"
        elif bits or guarded:
            result = "DIFFERS"
        else:
            result = "MATCH"
        print(f"{tag} result={result} input_ok={guarded_rows}/{len(rows)} bit_differences={bits} "
              f"outside_bound={outside} guarded_violations={guarded} observed_nonfinite={nonfinite} "
              f"unwritten={unwritten} failed_controls={controls}")
    return totals


def dry_check(out):
    model = (out / "model.bin").read_bytes()
    index = list(records((out / "rows.tsv").read_bytes()))
    changed = bytearray(model)
    record_by_name = {row[0]: k for k, row in enumerate(index)}
    for name, cell, expected, changed_to in (
        ("minsub-a-pos-k16-i0-j0", 0, 0x0001, 0x0000),
        ("minsub-a-pos-k16-i0-j0", 1, 0x0000, 0x8000),
        ("many-small-terms-i0-j0", 0, 0x71e4, 0x0000),
        ("overflow-midpoint-i0-j0", 0, 0x7bff, 0x7c00),
    ):
        offset = record_by_name[name] * C.size + 2 * cell
        require(struct.unpack_from("<H", changed, offset)[0] == expected,
                f"{name}: reference word failed fixture check")
        struct.pack_into("<H", changed, offset, changed_to)
    (out / "cpu-model.actual.bin").write_bytes(model)
    (out / "cpu-injected.actual.bin").write_bytes(changed)
    clean, injected = compare(out, ["cpu-model", "cpu-injected"])
    require(clean[1:4] == [0, 0, 0] and clean[-2:] == [0, 0],
            "the Lean outputs fail the bound or controls")
    require(injected[1:4] == [4, 2, 3] and injected[4] == clean[4] + 1 and injected[-2:] == [0, 0],
            "failed to distinguish signed zero, finite bound violations and guarded infinity")
    print("cpu_compare=PASS")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("seal", "prepare", "compare", "dry-check"))
    parser.add_argument("path", type=Path)
    parser.add_argument("tags", nargs="*")
    args = parser.parse_args()
    require(bool(args.tags) == (args.mode == "compare"), "only compare takes result tags")
    if args.mode == "seal":
        seal(args.path)
    elif args.mode == "prepare":
        prepare(args.path)
    elif args.mode == "dry-check":
        dry_check(args.path)
    else:
        return int(any(t[1] or t[3] for t in compare(args.path, args.tags)))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError) as exc:
        sys.exit(f"gluon-chain: {exc}")
