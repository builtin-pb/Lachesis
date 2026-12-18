"""Rebuild both code objects, match their symbols and compare HIP with amdchk."""

import ctypes as C
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
CHECKER = ROOT / ".lake/build/bin/amdchk"
ROCM = Path(os.environ.get("ROCM_PATH", "/opt/rocm"))
LLVM = ROCM / "llvm"
if not (LLVM / "bin/llvm-mc").is_file():
    LLVM = ROCM / "lib/llvm"
BITCODE = LLVM / "amdgcn/bitcode"
if not (BITCODE / "ocml.bc").is_file():
    BITCODE = ROCM / "amdgcn/bitcode"
SIZES = (1, 2, 31, 32, 33, 63, 64, 65, 127, 128, 257, 1023, 1024)
VALUES = (0, 0x12345678, 0xFFFFFFFF)
U32 = C.c_uint32
PTR = C.c_void_p


def output(*cmd):
    return subprocess.check_output(cmd, text=True, cwd=ROOT)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def extract(obj, name):
    """Check continuous coverage of the ELF function, excluding section padding."""
    symbols = output(LLVM / "bin/llvm-readelf", "--dyn-syms", obj)
    symbol, = (row.split() for row in symbols.splitlines() if row.endswith(" " + name))
    if symbol[3] != "FUNC":
        raise ValueError(f"{name} is not a function")
    pc = int(symbol[1], 16)
    end = pc + int(symbol[2])
    asm = output(LLVM / "bin/llvm-objdump", "-d", "--mcpu=gfx1201",
                 "--disassemble-symbols=" + name, obj)
    lines = []
    for row in asm.splitlines():
        if pc == end:
            break
        if "//" not in row:
            continue
        address, encoded = row.split("//", 1)[1].split(":", 1)
        if int(address, 16) != pc:
            raise ValueError(f"{name}: gap in disassembly at {pc:x}")
        words = encoded.split("<", 1)[0].strip()
        if not re.fullmatch(r"[0-9A-F]{8}( [0-9A-F]{8})*", words):
            raise ValueError(f"{name}: unrecognized disassembly {row}")
        lines.append(words)
        pc += 4 * len(words.split())
    if not lines or pc != end:
        raise ValueError(f"{name}: disassembly does not cover the ELF symbol")
    return lines


def build(tmp, name):
    src = Path("kernels") / (name + ".hip")
    fixture = ROOT / src.with_suffix(".hex")
    assembly = tmp / (name + ".s")
    reloc = tmp / (name + ".o")
    obj = tmp / (name + ".hsaco")
    output("hipcc", f"--rocm-device-lib-path={BITCODE}",
           "--offload-arch=gfx1201", "--cuda-device-only", "-O2", "-S", src, "-o", assembly)
    text = assembly.read_text()
    for field, value in {"wavefront_size32": 1, "kernarg_size": 16,
                         "user_sgpr_count": 2, "user_sgpr_kernarg_segment_ptr": 1,
                         "system_sgpr_workgroup_id_x": 1, "system_vgpr_workitem_id": 0}.items():
        if not re.search(rf"^\s*\.amdhsa_{field}\s+{value}\s*$", text, re.M):
            raise ValueError(f"{name}: unexpected ABI field {field}")
    output(LLVM / "bin/llvm-mc", "-triple=amdgcn-amd-amdhsa", "-mcpu=gfx1201",
           "-filetype=obj", assembly, "-o", reloc)
    output(LLVM / "bin/ld.lld", "-shared", reloc, "-o", obj)
    if extract(obj, name) != fixture.read_text().splitlines():
        raise ValueError(f"{obj}: code differs from {fixture}. Review the new ISA before running.")
    return obj, fixture


class HIP:
    def __init__(self):
        self.lib = C.CDLL("libamdhip64.so.7")
        self.lib.hipGetErrorString.restype = C.c_char_p
        version = C.c_int()
        self.call("hipRuntimeGetVersion", C.byref(version))
        self.version = version.value
        if self.version // 100000 != 716:
            raise RuntimeError("the recorded toolchain uses HIP 7.16 from ROCm 10.1")
        self.call("hipInit", 0)
        count = C.c_int()
        self.call("hipGetDeviceCount", C.byref(count))
        if count.value != 1:
            raise RuntimeError("select one gfx1201 GPU with HIP_VISIBLE_DEVICES")
        self.call("hipSetDevice", 0)
        name = C.create_string_buffer(256)
        self.call("hipDeviceGetName", name, len(name), 0)
        self.name = name.value.decode()

    def call(self, name, *args):
        err = getattr(self.lib, name)(*args)
        if err:
            raise RuntimeError(f"{name}: {self.lib.hipGetErrorString(err).decode()}")

    def compare(self, name, obj, fixture):
        module, function, device = PTR(), PTR(), PTR()
        self.call("hipModuleLoad", C.byref(module), bytes(obj))
        try:
            self.call("hipModuleGetFunction", C.byref(function), module, name.encode())
            capacity = max(SIZES) + 2
            size = C.c_size_t(4 * capacity)
            self.call("hipMalloc", C.byref(device), size)
            try:
                base = PTR(device.value + 4)
                launches = stores = 0
                for groups in ((1, 3) if name == "guarded" else (1,)):
                    for threads in SIZES:
                        for x in VALUES:
                            count = 1 if name == "guarded" else threads
                            # The sentinel differs from x even for the all-ones input.
                            expected = [x ^ 0xFFFFFFFF] * capacity
                            host = (U32 * capacity)(*expected)
                            events = output(CHECKER, fixture, str(groups), str(threads),
                                            str(x), str(count * 4), str(base.value)).splitlines()
                            if events[0] != f"ok {count} stores" or len(events) != count + 1:
                                raise ValueError(f"{name}: unexpected Lean trace length")
                            for j, row in enumerate(events[1:]):
                                address, payload, group, thread = map(int, row.split())
                                if (address, payload, group, thread) != (base.value + 4*j, x, 0, j):
                                    raise ValueError(f"{name}: unexpected Lean write {row}")
                                expected[(address - device.value) // 4] = payload
                            self.call("hipMemcpy", device, host, size, 1)  # host to device
                            value = U32(x)
                            params = (PTR * 2)(C.addressof(value), C.addressof(base))
                            self.call("hipModuleLaunchKernel", function, groups, 1, 1,
                                      threads, 1, 1, 0, PTR(), params, PTR())
                            self.call("hipDeviceSynchronize")
                            self.call("hipMemcpy", host, device, size, 2)
                            if list(host) != expected:
                                bad = next(i for i in range(capacity) if host[i] != expected[i])
                                raise ValueError(f"{name} {groups=} {threads=} {x=}: "
                                                 f"word {bad} is {host[bad]}, expected {expected[bad]}")
                            launches += 1
                            stores += count
            finally:
                self.call("hipFree", device)
        finally:
            self.call("hipModuleUnload", module)
        return {"launches": launches, "predicted_stores": stores,
                "words_checked_per_launch": capacity, "hex_sha256": digest(fixture),
                "hsaco_sha256": digest(obj), "hip_sha256": digest(fixture.with_suffix(".hip"))}


def main():
    hip = HIP()
    result = {"observed_utc": datetime.now(timezone.utc).isoformat(),
              "target": "gfx1201", "device": hip.name, "hip_runtime": hip.version,
              "compiler": output("hipcc", "--version").splitlines()[:2]}
    result.update(threads=SIZES, values=VALUES, groups={"guarded": [1, 3], "fill": [1]})
    result["lean_toolchain"] = (ROOT / "lean-toolchain").read_text().strip()
    result["sources"] = {p.name: digest(p) for p in sorted((ROOT / "LachesisAMD").glob("*.lean"))}
    result["sources"]["Main.lean"] = digest(ROOT / "Main.lean")
    result["sources"]["verify.py"] = digest(Path(__file__))
    with tempfile.TemporaryDirectory() as work:
        for name in ("guarded", "fill"):
            obj, fixture = build(Path(work), name)
            result[name] = hip.compare(name, obj, fixture)
    report = json.dumps(result, indent=2)
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(report + "\n")
    print(report)


if __name__ == "__main__":
    main()
