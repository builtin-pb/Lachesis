import csv
import hashlib
import json
import math
import re
import statistics
import sys
from collections import Counter
from datetime import datetime
from pathlib import Path


KERNELS = {
    "stock": ("kernels/in-scope/c70-blackwell-gemm.ptx",
              "D5000/Lachesis/Corpus/specs/inscope-witnesses.json", 16, 48),
    "twin": ("hardware/tests/minitwins/edited/c70-blackwell-gemm.ptx",
             "hardware/tests/minitwins/twin-specs.json", 2, 16),
}
WAIT = "mbarrier.try_wait.parity.acquire.cta.shared::cta.b64"
OLD = re.compile(
    rf"^([ \t]*)\{{ \.reg \.pred %rq; (RQ_C70_\d+): {re.escape(WAIT)} %rq, "
    r"\[(%r\d+)\], %r\d+; @!%rq bra \2; } (mbarrier\.expect_tx\.shared::cta\.b64 \[\3\], %r\d+;)"
)
ARRIVE = re.compile(r"^([ \t]*)mbarrier\.arrive\.expect_tx\.shared::cta\.b64 _, \[(%r\d+)\], %r\d+;")


def variants(source, old_count, distance):
    baseline, edited, sites = [], [], []
    old_sites = []
    for number, line in enumerate(source.splitlines(keepends=True), 1):
        old = OLD.match(line)
        if old:
            old_sites.append(number)
            line = old[1] + old[4] + line[old.end():]
        arrive = ARRIVE.match(line)
        if arrive:
            indent, full = arrive.groups()
            window = "".join(baseline[-16:])
            offset = re.search(rf"add\.s32\s+{full}, (%r\d+), -{distance};", window)
            waits = re.findall(
                rf"mbarrier\.try_wait\.parity\.shared::cta\.b64 P1, "
                rf"\[{re.escape(offset[1]) if offset else 'INVALID'}\], (%r\d+), %r\d+;", window
            )
            if len(waits) != 1 or not re.search(r"@%p5 bra\s+\$L__BB0_\d+;", window):
                raise ValueError(f"line {number}: missing the elected producer's EMPTY-to-FULL path")
            label = f"RQ_AB_{len(sites) + 1}"
            site = {"line": number, "empty": offset[1], "full": full, "parity": waits[0]}
            sites.append(site)
            edited.append(f"{indent}{{ .reg .pred %rq; {label}: {WAIT} %rq, "
                          f"[{full}], {waits[0]}; @!%rq bra {label}; }} " + line[len(indent):])
        else:
            edited.append(line)
        baseline.append(line)
    baseline, edited = "".join(baseline), "".join(edited)
    if (len(sites) != 2 or len(old_sites) != old_count or "RQ_C70_" in baseline
            or WAIT in baseline or "RQ_AB_" in source
            or baseline.count("mbarrier.expect_tx.shared::cta.b64") != old_count):
        raise ValueError("unexpected A/B or C-load site census; check the input PTX")
    return baseline, edited, sites, old_sites


def witness(ptx, path, name, out):
    entry, = re.findall(r"^\.entry (\w+)\(", ptx, re.M)
    symbol, = re.findall(r"^\s*\.param \.align 128 \.b8 (\w+)\[2048\]", ptx, re.M)
    spec, = [item for item in json.loads(path.read_text())["specs"] if item["id"] == "c70-blackwell-gemm"]
    launch = spec["launch"]
    fields = launch["params"][symbol]["fields"]
    if (set(launch["params"]) != {symbol} or launch["cluster"] != [1, 1, 1]
            or launch["device"] != {"arch": "sm_103a", "sm_count": 148}):
        raise ValueError(f"{name}: unsupported witness launch")
    parameters = bytearray(2048)
    occupied = set()

    def reserve(offset, size):
        area = set(range(offset, offset + size))
        if offset < 0 or size <= 0 or offset + size > len(parameters) or occupied & area:
            raise ValueError(f"{name}: invalid or overlapping parameter bytes {offset}+{size}")
        occupied.update(area)

    for field in fields:
        offset, size = field["offset"], field["bytes"]
        reserve(offset, size)
        parameters[offset:offset + size] = field["value"].to_bytes(size, "little")
    if parameters[1280:1284] != bytes.fromhex("0000803f") or any(parameters[1312:1316]):
        raise ValueError(f"{name}: D=C output check needs recorded alpha=0, beta=1")
    (out / f"{name}.params").write_bytes(parameters)
    maps = {descriptor["global_symbol"]: descriptor for descriptor in launch["tensor_maps"]}
    buffers = {buffer["name"]: buffer for buffer in spec["buffers"]}
    if set(maps) != set(buffers) or set(maps) != {"a_buf", "b_buf", "c_buf", "d_buf"}:
        raise ValueError(f"{name}: unexpected witness buffers or descriptors")

    def array(values):
        return "{" + ", ".join(str(value) for value in values) + "}"

    rows = []
    for key in sorted(maps):
        descriptor = maps[key]
        offset = descriptor["location"]["offset"]
        reserve(offset, 128)
        size = buffers[key]["size_bytes"]
        elem_bits = descriptor["elem_bits"]
        if (descriptor["location"] != {"space": "param", "symbol": symbol, "offset": offset}
                or descriptor["interleave"] != "none" or descriptor["oob_fill"] != "zero"
                or len(descriptor["dims"]) != 3 or size % 4 or buffers[key]["align"] != 128
                or elem_bits != (16 if key in {"a_buf", "b_buf"} else 32)):
            raise ValueError(f"{name}: cannot encode {key}")
        data_type, pattern = {16: ("FLOAT16", "0x3c003c00"), 32: ("FLOAT32", "0x3f800000")}[elem_bits]
        swizzle = {"128B": "128B", "128B_atom32B": "128B_ATOM_32B"}[descriptor["swizzle"]]
        rows.append("    " + array([size, offset, pattern, f"CU_TENSOR_MAP_DATA_TYPE_{data_type}",
                                     f"CU_TENSOR_MAP_SWIZZLE_{swizzle}",
                                     *(array(descriptor[field]) for field in
                                       ("dims", "strides_bytes", "box", "elem_strides"))]))
    return (f"inline constexpr Witness {name}{{\n"
            f"    {json.dumps(entry)}, {json.dumps(spec['name'])},\n"
            f"    {array(launch['grid'])}, {array(launch['block'])}, {launch['dyn_shared_bytes']},\n"
            "    {\n" + ",\n".join(rows) + "\n    }\n};\n")


def prepare(repo, out):
    header, manifest = [], {}
    for name, (ptx_path, spec_path, count, distance) in KERNELS.items():
        source = (repo / ptx_path).read_text()
        baseline, edited, sites, old_sites = variants(source, count, distance)
        (out / f"{name}-baseline.ptx").write_text(baseline)
        (out / f"{name}-edited.ptx").write_text(edited)
        header.append(witness(source, repo / spec_path, name, out))
        manifest[name] = {"ptx": ptx_path, "witness": spec_path, "a_b_sites": sites,
                          "c_sites_removed_from_both_arms": old_sites,
                          "input_sha256": {path: hashlib.sha256((repo / path).read_bytes()).hexdigest()
                                           for path in (ptx_path, spec_path)}}
    (out / "witness.hpp").write_text("\n".join(header))
    (out / "inputs.json").write_text(json.dumps(manifest, indent=2) + "\n")


SASS = re.compile(r"^\s*/\*[\da-f]+\*/\s+(.*?)\s*;\s*/\* (0x[\da-f]+) \*/\s*\n"
                  r"\s*/\* (0x[\da-f]+) \*/\s*$", re.M | re.I)


def sass_metrics(path, log):
    listing = path.read_text()
    rows = SASS.findall(listing)
    if not rows or len(rows) != len(re.findall(r"^\s*/\*[\da-f]+\*/\s", listing, re.M | re.I)):
        raise ValueError(f"{path}: incomplete cuobjdump instruction decoding")
    opcodes = Counter(code.lstrip().split()[int(code.lstrip().startswith("@"))] for code, _, _ in rows)
    stalls = Counter((int(high, 16) >> 41) & 15 for _, _, high in rows)
    reg = re.findall(r"Used (\d+) registers", log.read_text())
    return {"instructions": len(rows), "encoded_stall_sum": sum(code * count for code, count in stalls.items()),
            "stall_histogram": dict(sorted(stalls.items())), "opcodes": dict(sorted(opcodes.items())),
            "registers": int(reg[-1]) if reg else None,
            "encoding_sha256": hashlib.sha256("\n".join(f"{low} {high}" for _, low, high in rows).encode()).hexdigest()}


def median_interval(values):
    ordered = sorted(values)
    count = len(ordered)
    tail = 0
    rank = 0
    for index in range(count // 2):
        tail += math.comb(count, index)
        if tail * 40 > 2**count:
            break
        rank = index
    return [ordered[rank], ordered[-1 - rank]]


def timing(path, rounds):
    with path.open(newline="") as stream:
        rows = list(csv.DictReader(stream))
    if len(rows) != rounds or [int(row["round"]) for row in rows] != list(range(rounds)):
        raise ValueError(f"{path}: incomplete timing rounds")
    samples = {key: [float(row[key]) for row in rows] for key in ("baseline_us", "edited_us", "aa_baseline_us", "aa_reload_us")}
    if not all(math.isfinite(value) and value > 0 for column in samples.values() for value in column):
        raise ValueError(f"{path}: invalid event times")
    ratios = [edited / baseline for baseline, edited in zip(samples["baseline_us"], samples["edited_us"])]
    control = [reload / baseline for baseline, reload in zip(samples["aa_baseline_us"], samples["aa_reload_us"])]
    interval, noise = median_interval(ratios), median_interval(control)
    deciles = statistics.quantiles(control, n=10, method="inclusive")
    spread = [deciles[0], deciles[-1]]
    return {"rounds": rounds, "median_us": {key: statistics.median(column) for key, column in samples.items()},
            "edited_over_baseline": statistics.median(ratios), "ratio_median_ci95": interval,
            "aa_ratio_median_ci95": noise, "aa_ratio_p10_p90": spread,
            "within_one_percent": interval[1] <= 1.01 and min(noise[0], spread[0]) >= 0.99
            and max(noise[1], spread[1]) <= 1.01}


def clocks(pair):
    """The SM clock's range and the nonzero clock-event reasons in the GPU samples covering the timed rounds: the last
    sample at or before their start and every later one up to their end (samples are 500 ms apart)."""
    marks = dict(re.findall(r"^(timed_from|timed_to)=([\d.]+)$", (pair / "timing.log").read_text(), re.M))
    start, end = float(marks["timed_from"]), float(marks["timed_to"])
    samples = []
    with (pair / "gpu-samples.csv").open(newline="") as stream:
        for row in csv.reader(stream, skipinitialspace=True):
            try:  # timestamp (local time), SM clock, memory clock, temperature, power, clock-event reasons
                samples.append((datetime.strptime(row[0], "%Y/%m/%d %H:%M:%S.%f").timestamp(), float(row[1]), row[5]))
            except (ValueError, IndexError):
                continue  # the header, or a line that is not a sample
    covering = [sample for sample in samples if sample[0] <= start][-1:]
    covering += [sample for sample in samples if start < sample[0] <= end]
    if not covering:
        raise ValueError("no GPU sample at or before the timed rounds")
    sm = [sample[1] for sample in covering]
    return {"samples": len(covering), "sm_clock_mhz": [min(sm), max(sm)],
            "nonzero_event_reasons": sorted({sample[2] for sample in covering if not re.fullmatch(r"0x0+", sample[2])})}


def summarize(out, rounds, launches):
    rows = []
    valid = True
    lines = ["# E-reacquire price", "", "Deltas are edited minus baseline; encoded stalls are static, not elapsed cycles.", ""]
    for tool in sorted(out.glob("tool-*")):
        release = next(line for line in (tool / "version.txt").read_text().splitlines() if "release " in line)
        lines += [f"## {tool.name}: {release}", ""]
        for pair in sorted(tool.glob("ptx*/*")):
            row = {"tool": tool.name, "version": release, "ptx": pair.parent.name[3:], "kernel": pair.name}
            rows.append(row)
            lines.append(f"- {pair.name}, PTX {row['ptx']}:")
            states = {arm: (pair / f"{arm}.status").read_text().strip() for arm in ("baseline", "edited")}
            row["build_status"] = states
            for arm, status in states.items():
                if status == "ok":
                    try:
                        row[arm] = sass_metrics(pair / f"{arm}.sass", pair / f"{arm}.ptxas.log")
                    except (OSError, ValueError) as error:
                        states[arm] = str(error)
                        valid = False
            if "baseline" not in row or "edited" not in row:
                lines[-1] += " " + ", ".join(f"{arm}: {status}" for arm, status in states.items())
                continue
            base, edit = row["baseline"], row["edited"]
            delta = {key: edit[key] - base[key] for key in ("instructions", "encoded_stall_sum")}
            delta["opcodes"] = {op: edit["opcodes"].get(op, 0) - base["opcodes"].get(op, 0)
                                for op in sorted(base["opcodes"].keys() | edit["opcodes"].keys())
                                if edit["opcodes"].get(op, 0) != base["opcodes"].get(op, 0)}
            row["delta"] = delta
            row["identical_encodings"] = base["encoding_sha256"] == edit["encoding_sha256"]
            lines[-1] += (f" instructions {base['instructions']} -> {edit['instructions']} ({delta['instructions']:+d});"
                          f" encoded stalls {base['encoded_stall_sum']} -> {edit['encoded_stall_sum']}"
                          f" ({delta['encoded_stall_sum']:+d}); registers {base['registers']} -> {edit['registers']};"
                          f" opcode changes {delta['opcodes'] or 'none'}.")
            status = (pair / "timing.status").read_text().strip()
            row["timing_status"] = status
            if status == "ok":
                try:
                    result = timing(pair / "timing.csv", rounds)
                except (OSError, ValueError, KeyError, TypeError) as error:
                    row["timing_status"] = str(error)
                    lines[-1] += f" Timing rejected: {error}."
                    valid = False
                    continue
                try:
                    gpu = clocks(pair)
                except (OSError, ValueError, KeyError) as error:
                    gpu = {"unavailable": str(error)}
                row["timing"] = result | {"launches_per_batch": launches, "gpu": gpu}
                median, interval, control = (result[key] for key in (
                    "edited_over_baseline", "ratio_median_ci95", "aa_ratio_median_ci95"))
                elapsed = result["median_us"]
                spread = result["aa_ratio_p10_p90"]
                lines[-1] += (f" Median {elapsed['baseline_us']:.4f} -> {elapsed['edited_us']:.4f} us;"
                              f" paired E/B {median:.5f}, 95% interval [{interval[0]:.5f}, {interval[1]:.5f}];"
                              f" A/A median interval [{control[0]:.5f}, {control[1]:.5f}],"
                              f" p10–p90 [{spread[0]:.5f}, {spread[1]:.5f}];"
                              f" passes 1% run screen: {result['within_one_percent']}.")
                if "unavailable" in gpu:
                    lines[-1] += f" GPU samples unavailable: {gpu['unavailable']}."
                else:
                    lines[-1] += (f" SM clock {gpu['sm_clock_mhz'][0]:g}–{gpu['sm_clock_mhz'][1]:g} MHz in the"
                                  f" {gpu['samples']} GPU samples covering the timed rounds; nonzero clock-event reasons:"
                                  f" {', '.join(gpu['nonzero_event_reasons']) or 'none'}.")
            else:
                lines[-1] += f" Timing: {status}."
        lines.append("")
    (out / "result.json").write_text(json.dumps(rows, indent=2) + "\n")
    (out / "summary.md").write_text("\n".join(lines))
    return valid


if __name__ == "__main__":
    action, first, second, *rest = sys.argv[1:]
    if action == "prepare":
        prepare(Path(first), Path(second))
    elif action == "summarize":
        sys.exit(0 if summarize(Path(first), int(second), int(rest[0])) else 1)
    else:
        raise SystemExit(f"unknown action: {action}")
