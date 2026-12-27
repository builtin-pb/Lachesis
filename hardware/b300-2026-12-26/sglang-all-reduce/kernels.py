"""Assemble the JIT specializations for two GPUs, and check the eight-rank reference.

Usage: python3 kernels.py SGLANG TVM_FFI OUT
SGLang 6d3b39e41e, TVM FFI v0.1.11 with dlpack, nvcc and ptxas 13.3 on PATH.
OUT is scratch. Neither source tree is modified.
"""
import difflib
from pathlib import Path
import subprocess
import shutil
import sys

sgl, ffi, out = (Path(p).resolve() for p in sys.argv[1:])
draft = Path(__file__).resolve().parents[3] / "Lachesis/Kernels/AllReduceSgl"
chosen = draft.with_name("AllReduceSglOneFence")
jit = sgl / "python/sglang/kernels/jit"
source = jit / "csrc/distributed/custom_all_reduce.cuh"
include = out / "distributed"
include.mkdir(parents=True, exist_ok=True)
unit = (draft / "tu.cu").read_text()
orig = source.read_text()
src, pull = orig.split("ALL_REDUCE_KERNEL void all_reduce_2shot_pull_kernel(")
src += "ALL_REDUCE_KERNEL void all_reduce_2shot_pull_kernel("
publish = "barrier.arrive_rel_acq();"
ready = 'if (threadIdx.x == params.rank) asm volatile("fence.proxy.alias;" ::: "memory");'
trigger = "PDLTriggerSecondary<kUsePDL>();"
late = """if (threadIdx.x == params.rank) {
    asm volatile("fence.release.gpu;" ::: "memory");
    PDLTriggerSecondary<kUsePDL>();
  }"""

def change(first, last):
    body = pull.replace(trigger, "" if last == late else trigger, 1)
    body = body.replace(publish, publish + ("\n  " + last if last else ""), 1)
    body = body.replace("barrier.arrive_relaxed();", first, 1)
    return src + body.replace("const void* __restrict__ src,", "const void* src,", 1)

def ordinary(text):
    # Disable PDL only on this multicast path, including both invocations of cuda_memcpy.
    return text.replace(".enable_pdl(kUsePDL)(copy_kernel,", ".enable_pdl(kUsePDL && !use_multicast)(copy_kernel,", 1).replace(
        "kMulticastNumThreads, stream)  //\n            .enable_pdl(kUsePDL)",
        "kMulticastNumThreads, stream)  //\n            .enable_pdl(false)", 1)

both = publish + "\n  " + ready
cases = dict(shipped=orig, ra=ordinary(change(publish, "")), first=change(both, ""),
             late=change("barrier.arrive_relaxed();", late), today=change(both, late),
             sumNormal=change(publish, late), extra=change(both, ready))
patch = "".join(difflib.unified_diff(
    orig.splitlines(True), cases["ra"].splitlines(True),
    "a/" + str(source.relative_to(sgl)), "b/" + str(source.relative_to(sgl)))).replace("\n \n", "\n\n")
# Apply the proved source diff to a private copy of the two headers.
for header in (source, jit / "include/sgl_kernel/distributed/communicator.cuh"):
    dest = out / header.relative_to(jit)
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(header, dest)
subprocess.run(["patch", "--batch", "--fuzz=0", "-p5", "-i", chosen / "edits.patch"],
               cwd=out, check=True, timeout=180)
cases["source"] = (out / source.relative_to(jit)).read_text()
(out / "ordinary.patch").write_text(patch)

def run(*args):
    subprocess.run(args, check=True, timeout=180)

def clean(text):
    return "".join(line + "\n" for line in text.splitlines()
                   if line.strip() and not line.lstrip().startswith("//"))

for tag, body in cases.items():
    (include / source.name).write_text(body)
    for ranks in ([8, 2] if tag in ("shipped", "today", "ra", "source") else [2]):
        print(tag, ranks, flush=True)
        tu = unit if ranks == 8 else unit.replace(", 8,", ", 2,").replace("Params<8>", "Params<2>")
        if tag == "shipped":
            tu = tu.replace("const void*, uint32_t", "const void* __restrict__, uint32_t")
        file = out / (tag + str(ranks) + ".cu")
        file.write_text(tu)
        ptx = file.with_suffix(".ptx")
        run("nvcc", "-ptx", "-Xcompiler", "-fPIC", "-gencode=arch=compute_103a,code=sm_103a",
            "-DSGL_CUDA_ARCH=1030", "-std=c++20", "-O3", "--expt-relaxed-constexpr",
            "-I" + str(ffi / "include"), "-I" + str(ffi / "3rdparty/dlpack/include"),
            *(["-I" + str(out / "include")] if tag == "source" else []),
            "-I" + str(jit / "include"), "-I" + str(jit / "csrc"), file, "-o", ptx)
        header, *entries = clean(ptx.read_text()).split(".visible .entry ")
        assert len(entries) == 2
        kernels = {}
        for entry in entries:
            name = entry.split("(")[0]
            key = "kernel" if "all_reduce_2shot" in name else "copy"
            kernels[key] = header + ".visible .entry " + entry
            if key == "kernel":
                assert ("[" + str(40 + 16 * ranks) + "]") in entry
            else:
                assert ("ld.global.nc." in entry) == (tag == "shipped")
            if ranks == 8:
                (out / (tag + "-" + key + ".ptx")).write_text(kernels[key])
                if tag in ("source", "today"):
                    ref = chosen if tag == "source" else draft
                    assert kernels[key] == (ref / (key + ".ptx")).read_text(), (tag, key)
        if ranks == 2:
            # Use fixed entry names for driver launches. Preserve the compiler's parameter layout.
            blob = clean(ptx.read_text())
            for k in kernels.values():
                blob = blob.replace(k.split(".visible .entry ")[1].split("(")[0], "pull" if "all_reduce_2shot" in k else "copy32")
            ptx.write_text(blob)
        run("ptxas", "-arch=sm_103a", ptx, "-o", file.with_suffix(".cubin"))

# Diagnostic PTX substitutions on the same two-rank binary's input.
# Keep the same m_release word (+4) and the whole second wait intact.
def probes():
    text = (out / "ra2.ptx").read_text()
    pre, rest = text.split("$L__BB0_4:\n", 1)
    no_acq = pre.replace(".acquire.sys.", ".relaxed.sys.")
    no_rel = pre.replace(".release.sys.", ".relaxed.sys.")
    for tag, part in [("weak", no_acq.replace(".release.sys.", ".relaxed.sys.")),
                      ("rel", no_acq), ("acq", no_rel)]:
        yield tag, part + "$L__BB0_4:\n" + rest

    # Only the taker executes the fence, both on a successful atom and
    # after a successful poll. The two bypass branches still skip it.
    def once(part, branch, label):
        return part.replace(branch, branch.replace(label, label + "_done")) + (
            label + "_done:\n\tfence.acquire.sys;\n" + label + ":\n")
    first = once(no_acq, "@%p4 bra \t$L__BB0_4;", "$L__BB0_4")
    assert first.count("$L__BB0_4_done") == 2
    yield "once", first + rest
    pre2, end = rest.split("$L__BB0_11:\n", 1)
    second = once(pre2.replace(".acquire.sys.", ".relaxed.sys."), "@%p10 bra \t$L__BB0_11;", "$L__BB0_11")
    assert second.count("$L__BB0_11_done") == 2
    yield "twice", first + second + end

for tag, text in probes():
    path = out / (tag + "2.ptx")
    path.write_text(text)
    run("ptxas", "-arch=sm_103a", path, "-o", path.with_suffix(".cubin"))

# The ordinary kernel with just its first arrival replaced. In serial and
# warp each destination CTA still has its own word, also used for the exit.
# In gate each destination has one entry word (+0), separate exits at +4.
def publisher(text, ranks, kind):
    prefix, after = text.split("\t@%p2 bra", 1)
    resume = "$L__BB0_4:\n" if kind == "gate" else "\tmov.b32 \t%r16,"
    suffix = after[after.index(resume):]
    assert "$L__BB0_4:\n" in suffix and "red.release.sys" in suffix
    code = ["{", ".reg .pred skip;", ".reg .b64 dst, off;"]
    if kind == "warp":
        code.extend(["setp.ge.u32 skip, %r4, 32;", "mul.wide.u32 off, %r4, 128;"])
    else:
        code.append("setp.ne.u32 skip, %r4, 0;")
    code.extend(["setp.ne.or.u32 skip, %r3, 0, skip;", "@skip bra TAKE;", "fence.release.sys;"])
    for dest in range(ranks):
        code.append(f"ld.param.b64 dst, [%rd3+{24+dest*8}];")
        if kind == "warp":
            code.append("add.s64 dst, dst, off;")
        for i in range(32 if kind == "serial" else 1):
            addr = 0 if kind == "gate" else 128*i + 4
            code.append(f"red.relaxed.sys.global.add.u32 [dst+{addr}], 1;")
    code.extend(["TAKE:", "setp.ne.u32 skip, %r4, %r2;", "@skip bra $L__BB0_4;",
                 "ld.param.b64 %rd8, [%rd2+24];"])
    if kind == "gate":
        # For j ordinary readers through (0..31), the unsigned value is
        # ranks+j before CTA 0 and j-31 after it. Only the last returns 0.
        code.extend(["READ:", "ld.acquire.sys.global.u32 %r18, [%rd8];",
                     f"setp.lt.u32 skip, %r18, {ranks};", "@skip bra READ;",
                     "setp.eq.u32 skip, %r3, 0;", f"selp.b32 %r14, -{31+ranks}, 1, skip;",
                     "red.relaxed.sys.global.add.u32 [%rd8], %r14;"])
    else:
        code.extend(["mul.wide.u32 %rd9, %r3, 128;", "add.s64 %rd10, %rd8, %rd9;",
                     "add.s64 %rd11, %rd10, 4;"])
    return prefix + "\n".join(code) + "\n}\n" + suffix


for ranks in (2, 8):
    text = clean((out / f"ra{ranks}.ptx").read_text())
    for kind in ("serial", "warp", "gate"):
        path = out / f"{kind}{ranks}.ptx"
        path.write_text(publisher(text, ranks, kind))
        run("ptxas", "-arch=sm_103a", path, "-o", path.with_suffix(".cubin"))
