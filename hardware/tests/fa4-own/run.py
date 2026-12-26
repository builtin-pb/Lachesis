#!/usr/bin/env python3
"""ours fa4-own: one row of the test (README.md). Run with the Python that has flash-attn-4 4.0.0b41.

usage: run.py --row NAME --edit {none,cal_P,cal_R,cal_E} [--spin CYCLES] --ptxas {emb,/path/to/ptxas} --out DIR
              --t118 LIB [--seconds S] [--t118-every S] [--shapes L,K,R]

The process compiles FlashAttention-4's forward (installed package, unedited source) for the shapes --shapes names
(L, K and R below, each FA4's 2-CTA kernel by default): first unedited ("ref", assembled by the row's ptxas through
ptxas-wrap.sh, whose cubin this script's hook on the DSL's TVM-FFI export swaps into the module's fatbinary global, or
by the DSL's embedded ptxas for --ptxas emb, no hook), then, for an edit, again with the edit applied ("test"), keeping
both compiled kernels. It checks each shape's first ref output against fp32 SDPA, then for --seconds alternates ref and
test launches over the shapes, comparing every output bitwise with that shape's first ref output; the first 200 bad
launches go to badlog.jsonl with the 128-row query blocks they touch. Every --t118-every seconds it launches T118's
kernel (LIB) once as variant 1 (the general form: default .release.cta remote arrive, store flood, skew 256) and once as
variant 2 (.release.cluster control). Lines starting "total" are the row's counts.
"""
import argparse
import ctypes
import json
import os
import sys
import time

ap = argparse.ArgumentParser()
ap.add_argument("--row", required=True)
ap.add_argument("--edit", required=True, choices=["none", "cal_P", "cal_R", "cal_E"])
ap.add_argument("--spin", type=int, default=0)
ap.add_argument("--ptxas", required=True)
ap.add_argument("--out", required=True)
ap.add_argument("--t118", required=True)
ap.add_argument("--seconds", type=float, default=60.0)
ap.add_argument("--t118-every", type=float, default=6.0)
ap.add_argument("--shapes", default="L,K,R")
a = ap.parse_args()
here = os.path.dirname(os.path.abspath(__file__))
os.makedirs(a.out, exist_ok=True)
dump = os.path.join(a.out, "dump")
os.makedirs(dump, exist_ok=True)
os.environ["CUTE_DSL_DUMP_DIR"] = dump
os.environ["CUTE_DSL_NO_CACHE"] = "1"  # every compile fresh: no in-memory or file cache can return another kernel
os.environ["CUTE_DSL_DISABLE_FILE_CACHING"] = "1"
os.environ["FA4_SPIN"] = str(a.spin)
if a.ptxas == "emb":
    if a.edit != "none":
        sys.exit("an edit needs a wrapper ptxas")
    os.environ["CUTE_DSL_KEEP"] = "ptx,cubin"
else:
    os.environ["CUTE_DSL_KEEP"] = "ptx"
    os.environ["FA4_PTXAS"] = a.ptxas
    os.environ["FA4_ARCHIVE"] = os.path.join(a.out, "archive")
os.environ.pop("CUTE_DSL_PTXAS_PATH", None)  # FA4's own hook (cute_dsl_ptxas.py) is replaced below
os.environ["FA4_EDIT"] = "none"

import torch  # noqa: E402
from flash_attn.cute import interface as I  # noqa: E402
from flash_attn.cute.interface import flash_attn_func  # noqa: E402



def install_hook():
    """FlashAttention-4 compiles with --enable-tvm-ffi: by the time TVMFFIJitCompiledFunctionBase._create_tvm_ffi_function
    exports the host object, the IR module is already LLVM dialect and the kernel's cubin sits, inside a fatbinary, in
    one llvm.mlir.global; FA4's own ptxas hook (flash_attn/cute/cute_dsl_ptxas.py, which replaces _load_cuda_library)
    is never reached on that path. This hook runs just before that export: it takes the PTX the DSL dumped for this
    compile (exactly one file, renamed after use), runs ptxas-wrap.sh on it (the row's edit and ptxas; archive and
    marker), wraps that cubin in a fatbinary (CUDA's fatbinary tool), replaces the global's bytes and type with it,
    checks the read-back bytes against the wrapper's archived sha256, keeps the DSL's own cubin it replaced and the
    module lines naming the global, and only then lets the DSL build the function. Any failure raises: no fallback to
    the embedded ptxas."""
    import glob
    import hashlib
    import re
    import struct
    import subprocess
    from cutlass._mlir import ir
    from cutlass.cutlass_dsl import tvm_ffi_provider as P

    FATBIN_MAGIC = b"\x50\xed\x55\xba"

    def fatbin_elf(blob):
        """The one ELF image of a fatbinary (header: magic, version, header size, body size; one entry: kind, version,
        header size, payload size), returned with the payload's padding."""
        hsize, body = struct.unpack_from("<HQ", blob, 6)
        kind, _, ehsize, payload = struct.unpack_from("<HHIQ", blob, hsize)
        if hsize + body != len(blob) or hsize + ehsize + payload != len(blob) or kind != 2:
            raise RuntimeError(f"hook: fatbinary layout not understood (entries, kind {kind})")
        elf = blob[hsize + ehsize:]
        if elf[:4] != b"\x7fELF":
            raise RuntimeError("hook: fatbinary entry is not an uncompressed ELF")
        return elf

    base = P.TVMFFIJitCompiledFunctionBase
    orig = base._create_tvm_ffi_function

    def swap(self):
        name = self.function_name
        hits = [p for p in glob.glob(os.path.join(dump, f"*{name}*.ptx"))
                if open(p).read().rstrip("\x00").rstrip().endswith("}")]
        if len(hits) != 1:
            raise RuntimeError(f"hook: {len(hits)} dumped PTX files for {name}")
        tmp = hits[0] + ".cubin.tmp"
        r = subprocess.run([os.path.join(here, "ptxas-wrap.sh"), "-arch=sm_103a", "-O3", "-o", tmp, hits[0]],
                           capture_output=True, text=True)
        if r.returncode:
            raise RuntimeError(f"hook: ptxas-wrap failed: {r.stderr}")
        cubin = open(tmp, "rb").read()
        os.unlink(tmp)
        os.rename(hits[0], hits[0] + f".{os.environ['FA4_KIND']}.done")
        h = hashlib.sha256(cubin).hexdigest()
        last = open(os.path.join(os.environ["FA4_ARCHIVE"], "marker")).read().split("\n")[-2].split()
        if last[0] != os.environ["FA4_KIND"] or last[1] != os.environ["FA4_EDIT"] or last[2] != h:
            raise RuntimeError(f"hook: wrapper cubin {h} is not the archived one {last}")
        with self.ir_module.context:
            fat = []
            for o in self.ir_module.body.operations:
                o = o.operation
                if o.name == "llvm.mlir.global" and "value" in o.attributes:
                    try:
                        v = ir.StringAttr(o.attributes["value"]).value_bytes
                    except ValueError:
                        continue
                    if v[:4] == FATBIN_MAGIC:
                        fat.append((o, v))
            if len(fat) != 1:
                raise RuntimeError(f"hook: {len(fat)} fatbinary globals in the IR module")
            o, old = fat[0]
            sym = ir.StringAttr(o.attributes["sym_name"]).value
            oldelf = fatbin_elf(old)
            kind = os.environ["FA4_KIND"]
            arch = os.path.join(os.environ["FA4_ARCHIVE"], f"{kind}-{os.environ['FA4_EDIT']}")
            open(arch + ".dsl-embedded.cubin", "wb").write(oldelf)  # the DSL's embedded-ptxas cubin it replaced
            fb = arch + ".fatbin"
            r = subprocess.run([os.path.join(os.environ.get("CUDA_HOME", "/usr/local/cuda-13.3"), "bin", "fatbinary"),
                                "-64", f"--create={fb}", f"--image3=kind=elf,sm=103a,file={arch}.cubin"],
                               capture_output=True, text=True)
            if r.returncode:
                raise RuntimeError(f"hook: fatbinary failed: {r.stderr}")
            blob = open(fb, "rb").read()
            if hashlib.sha256(fatbin_elf(blob)[:len(cubin)]).hexdigest() != h:
                raise RuntimeError("hook: the new fatbinary does not hold the archived cubin")
            o.attributes["value"] = ir.StringAttr.get(blob)
            o.attributes["global_type"] = ir.TypeAttr.get(ir.Type.parse(f"!llvm.array<{len(blob)} x i8>"))
            if not o.verify():
                raise RuntimeError("hook: the replaced global does not verify")
            back = ir.StringAttr(o.attributes["value"]).value_bytes
            if hashlib.sha256(fatbin_elf(back)[:len(cubin)]).hexdigest() != h:
                raise RuntimeError("hook: the global's read-back bytes differ from the archived cubin")
            # How the module loads the binary, for the record (the binary's bytes elided).
            txt = str(self.ir_module)
            txt = re.sub(r'"(?:[^"\\]|\\.){100000,}"', '"<fatbinary elided>"', txt)
            uses = [ln for ln in txt.split("\n") if sym in ln or f" {len(old)} " in ln or f"({len(old)} " in ln]
            with open(arch + ".irmodule-uses.txt", "w") as f:
                f.write("\n".join(uses) + "\n")
            if any(f"{len(old)} :" in ln for ln in uses):
                raise RuntimeError(f"hook: the module names the old binary's length {len(old)}")
        print(f"hook: {kind} {os.environ['FA4_EDIT']} cubin {h[:16]} ({len(cubin)} B) embedded as @{sym} "
              f"({len(old)} -> {len(blob)} B fatbinary; DSL's own cubin {hashlib.sha256(oldelf).hexdigest()[:16]})",
              flush=True)

    def create(self):
        if self.engine is not None:
            swap(self)
        return orig(self)

    base._create_tvm_ffi_function = create


if a.ptxas != "emb":
    install_hook()
dev = torch.cuda.current_device()
print(f"row {a.row} edit {a.edit} ptxas {a.ptxas} device {torch.cuda.get_device_name(dev)} "
      f"CUDA_VISIBLE_DEVICES={os.environ.get('CUDA_VISIBLE_DEVICES')} torch {torch.__version__}", flush=True)

lib = ctypes.CDLL(a.t118)
lib.t118_run.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_uint, ctypes.POINTER(ctypes.c_ulonglong)]
rc = lib.t118_init()
if rc:
    sys.exit(f"t118_init failed {rc}")
clusters = lib.t118_clusters()

# batch, seqlen_q, seqlen_k; 16 heads, head dim 128, bf16. R is L with the keys of KV block j (128 keys) scaled by
# 1 + 3j, so a row's max grows past FA4's rescale threshold (8 log2 units, flash_fwd_sm100.py) at most blocks and the
# correction warps' rescale (H-R) runs; with L's and K's normal inputs a row's max almost never grows that much after
# its first block, so the rescale is skipped.
ALL = {"L": (2, 4096, 4096), "K": (8, 4096, 256), "R": (2, 4096, 4096)}
SHAPES = {s: ALL[s] for s in a.shapes.split(",")}
H, D = 16, 128
inp = {}
for s, (b, sq, sk) in SHAPES.items():
    g = torch.Generator(device="cuda").manual_seed(1000 + sq + sk + b + (1 if s == "R" else 0))
    q, k, v = (torch.randn(b, n, H, D, device="cuda", dtype=torch.bfloat16, generator=g) for n in (sq, sk, sk))
    if s == "R":
        ramp = 1 + 3 * (torch.arange(sk, device="cuda") // 128).float()
        k = (k.float() * ramp[None, :, None, None]).to(torch.bfloat16)
    inp[s] = (q, k, v)


def call(s):
    q, k, v = inp[s]
    o = flash_attn_func(q, k, v, causal=False, num_splits=1)
    return o[0] if isinstance(o, tuple) else o


cache = I._flash_attn_fwd.compile_cache
ref, kern = {}, {}
os.environ["FA4_EDIT"] = "none"
for s in SHAPES:
    os.environ["FA4_KIND"] = f"ref-{s}"
    ref[s] = call(s).clone()
torch.cuda.synchronize()
kern["ref"] = dict(cache.cache)
for s, (b, sq, sk) in SHAPES.items():
    q, k, v = (t.transpose(1, 2).float() for t in inp[s])
    r = torch.nn.functional.scaled_dot_product_attention(q, k, v).transpose(1, 2)
    err = (ref[s].float() - r).abs().max().item()
    print(f"check shape {s} {SHAPES[s]} ref vs fp32 SDPA: max abs err {err:.3e}", flush=True)
    if not err < 0.05:
        sys.exit("reference output wrong")
    del q, k, v, r
if a.edit != "none":
    cache.cache.clear()
    os.environ["FA4_EDIT"] = a.edit
    first_test = {}
    for s in SHAPES:
        os.environ["FA4_KIND"] = f"test-{s}"
        first_test[s] = call(s).clone()
    torch.cuda.synchronize()
    kern["test"] = dict(cache.cache)
    if set(kern["test"]) != set(kern["ref"]) or any(kern["test"][x] is kern["ref"][x] for x in kern["ref"]):
        sys.exit("test kernels not distinct from ref kernels")
print(f"compiled kernels per kind: {len(kern['ref'])}", flush=True)
if a.ptxas != "emb":
    marks = [ln.split() for ln in open(os.path.join(os.environ["FA4_ARCHIVE"], "marker"))]
    print("marker:", "; ".join(" ".join(m) for m in marks), flush=True)
    kinds = {m[0]: m for m in marks}
    need = [k for k in kinds if k.startswith("ref-")]
    if not need:
        sys.exit("no ref compile went through the wrapper (the hook fell back to the embedded ptxas)")
    if a.edit != "none":
        tests = [m for m in marks if m[0].startswith("test-")]
        if not tests or any(m[1] != a.edit for m in tests):
            sys.exit("no test compile with the edit went through the wrapper")
        if any(t[2] == kinds[r][2] for t in tests for r in need):
            sys.exit("edited cubin identical to the unedited one")

stats = {k: {s: {"launches": 0, "bad": 0, "elems": 0} for s in SHAPES} for k in kern}
t118 = {v: [0] * 9 for v in (1, 2)}
t118n = {1: 0, 2: 0}
log = open(os.path.join(a.out, "badlog.jsonl"), "w")
nlog = 0
buf = (ctypes.c_ulonglong * 9)()


def run_t118():
    for v in (1, 2):
        rc = lib.t118_run(v, 1, 256, buf)
        if rc:
            sys.exit(f"t118_run variant {v} failed {rc}")
        for q in range(8):
            t118[v][q] += buf[q]
        t118[v][8] = max(t118[v][8], buf[8])
        t118n[v] += 1


def report(tag):
    for k in kern:
        for s in SHAPES:
            st = stats[k][s]
            print(f"{tag} kernel {k} edit {a.edit if k == 'test' else 'none'} shape {s} launches {st['launches']} "
                  f"bad_launches {st['bad']} bad_elements {st['elems']}", flush=True)
    for v in (1, 2):
        c = t118[v]
        n = c[0] + c[1]
        print(f"{tag} t118 variant {v} launches {t118n[v]} trials {n} old {c[0]} new {c[1]} writer_timeouts {c[4]} "
              f"load_left_mean {c[5] / n if n else 0:.0f}", flush=True)


t0 = time.time()
next118 = t0
nextrep = t0 + 10
if a.edit != "none":  # the first test launches, made at compile time, are counted too
    for s in SHAPES:
        st = stats["test"][s]
        st["launches"] += 1
        if not torch.equal(first_test[s], ref[s]):
            st["bad"] += 1
            st["elems"] += int((first_test[s] != ref[s]).sum().item())
    del first_test
while time.time() - t0 < a.seconds:
    for s in SHAPES:
        for k, d in kern.items():
            cache.cache = d
            o = call(s)
            st = stats[k][s]
            st["launches"] += 1
            if not torch.equal(o, ref[s]):
                diff = o != ref[s]
                n = int(diff.sum().item())
                st["bad"] += 1
                st["elems"] += n
                if nlog < 200:
                    rows = diff.any(dim=3).any(dim=2)  # batch x seqlen_q
                    blk = torch.nonzero(rows.any(dim=0)).flatten() // 128
                    ub = torch.unique(blk).tolist()
                    log.write(json.dumps({"t": round(time.time() - t0, 3), "kernel": k, "shape": s, "elements": n,
                                          "rowblocks128": ub[:64], "nrowblocks": len(ub),
                                          "maxabs": float((o.float() - ref[s].float()).abs().max().item())}) + "\n")
                    nlog += 1
    now = time.time()
    if now >= next118:
        run_t118()
        next118 = now + a.t118_every
    if now >= nextrep:
        report("running")
        nextrep = now + 10
cache.cache = kern["ref"]
run_t118()
log.close()
report("total")
print(f"t118 clusters {clusters} iters 4096; elapsed {time.time() - t0:.1f} s", flush=True)
