#!/usr/bin/env python3
"""fiexchange.py OUT: FlashInfer's persistent softmax exchange (374948af83f90497.ptx, lines 1790-1860), unrolled for three
iterations in a cluster of two CTAs of two warps, as gentc.py programs (litmus file and sidecar) with calibration twins.
Each CTA's warp 0, every iteration it (parity p = it % 2), st.asyncs a v4 into the peer's table slot t<p>, completing on
the peer's barrier b<p>, and arms its own b<p> for 16 bytes; both warps wait on b<p> (parity it / 2) with the kernel's
.relaxed.cluster loop and fence.acquire.sync_restrict::shared::cluster.cluster, load t<p> with ld.shared.v2, and meet at
bar.sync before the next iteration. The question: does an iteration-0 load of t0 ever read the peer's iteration-2 value?"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gentc
from gentc import Prog

def val(c, it):
    return 0x0A0A0000 + 16 * c + it

def build():
    P = Prog("stasync", placement="cluster", nctas=2)
    for c in (0, 1):
        P.role(f"W{c}0", c, 0)
        P.role(f"W{c}1", c, 1)
    for s in ("t0", "t1"):
        P.shared[s] = f".shared .align 16 .b8 {s}[16];"
    for c in (0, 1):
        k = f"W{c}0"
        P.emit(k, gentc.mbar(P, "b0"), gentc.mbar(P, "b1"), "mov.u32 %r10, 0;",
               "@%p15 st.shared.v4.u32 [t0], {%r10, %r10, %r10, %r10};", "@%p15 st.shared.v4.u32 [t1], {%r10, %r10, %r10, %r10};",
               "@%p15 fence.mbarrier_init.release.cluster;")
    for k in list(P.order):
        P.emit(k, "barrier.cluster.arrive;", "barrier.cluster.wait;")
    for c in (0, 1):
        d = 1 - c
        P.emit(f"W{c}0", "mov.u32 %r5, t0;", f"mapa.shared::cluster.u32 %r20, %r5, {d};", "mov.u32 %r5, t1;",
               f"mapa.shared::cluster.u32 %r21, %r5, {d};", "mov.u32 %r5, b0;", f"mapa.shared::cluster.u32 %r22, %r5, {d};",
               "mov.u32 %r5, b1;", f"mapa.shared::cluster.u32 %r23, %r5, {d};")
    bar_eid = None
    for it in range(3):
        p = it % 2
        for c in (0, 1):
            P.emit(f"W{c}0", f"mov.u32 %r12, {val(c, it):#x};",
                   f"@%p15 st.async.weak.shared::cluster.mbarrier::complete_tx::bytes.v4.b32 [%r2{p}], {{%r12, %r12, %r12, %r12}}, [%r2{2 + p}];",
                   f"@%p15 mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [b{p}], 16;")
            for w in (0, 1):
                k = f"W{c}{w}"
                L = P.label("W")
                P.emit(k, "{", ".reg .pred P1;", f"{L}:",
                       f"mbarrier.try_wait.parity.relaxed.cluster.shared::cta.b64 P1, [b{p}], {it // 2}, 10000000;",
                       f"@P1 bra.uni {L}D;", f"bra.uni {L};", f"{L}D:", "}",
                       "fence.acquire.sync_restrict::shared::cluster.cluster;",
                       f"ld.shared.v2.b32 {{%r26, %r27}}, [t{p}];")
                if it != 1:
                    want = val(d, it)
                    vals = [0] + [val(d, j) for j in range(3)]
                    P.out(k, "%r26", want, vals)
                    P.out(k, "%r27", want, vals)
                if it < 2:
                    if it == 0:
                        if bar_eid is None:
                            bar_eid = P.edge(k, "bar", "the bar.sync after iteration 0's loads", ["bar.sync 1, 64;"])
                        else:
                            P.edge(k, "bar", "", ["bar.sync 1, 64;"], eid=bar_eid)
                    else:
                        P.emit(k, "bar.sync 1, 64;")
    for k in P.order:
        P.emit(k, "barrier.cluster.arrive;", "barrier.cluster.wait;")
    P.desc.append("FlashInfer's persistent softmax exchange unrolled: three iterations, two CTAs of two warps, v4 st.async into the peer's parity slot, the kernel's relaxed cluster wait and restricted acquire, bar.sync between iterations")
    return P

def main():
    out = sys.argv[1]
    os.makedirs(os.path.join(out, "progs"), exist_ok=True)
    P = build()
    name = "fi3"
    progs = [(name, None, None)] + [(f"{name}t{j}", e[0], e) for j, e in enumerate(P.edges)]
    for nm, v, e in progs:
        with open(os.path.join(out, "progs", nm + ".litmus"), "w") as f:
            f.write(gentc.litmus_text(P, nm, v, e))
        with open(os.path.join(out, "progs", nm + ".json"), "w") as f:
            json.dump(gentc.sidecar(P, nm, v), f, indent=1)
    with open(os.path.join(out, "runnable.txt"), "w") as f:
        f.write("".join(nm + "\n" for nm, _, _ in progs))

if __name__ == "__main__":
    main()
