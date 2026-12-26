# plan.py SCALE: the record's plan (harness.cpp's lines). plan.py arms: the kernels it uses, for probe.cu.
import sys
# A kernel's name: what is copied (l load, s store; t 4 rows, T 64), what precedes the edit, the fences around it, who edits, how, which fields.
ORDERS = {"issued": "ISSUED", "done": "DONE", "read": "READ", "group": "GROUP"}
FENCES = {"none": "NONE", "rel": "RELEASE", "acq": "ACQUIRE", "both": "BOTH"}
COPY = {"lt": "LOAD, 4", "lT": "LOAD, 64", "st": "STORE, 4", "sT": "STORE, 64"}
MAIN = [(c, o, "both", w, "inplace", "all") for c in COPY for o in ORDERS for w in ("self", "warp", "peer")]
FORMS = [(c, o, "both", "self", f, x) for c in COPY for o in ORDERS for f, x in (("inplace", "addr"), ("inplace", "dim"), ("fused", "all"))]
FENCED = [(c, "done", f, w, "inplace", "all") for c in COPY for f in FENCES for w in ("self", "warp", "peer")]
def keep(arms): return [a for a in dict.fromkeys(arms) if a[0][0] == "l" or a[1] != "group" and a[5] != "dim"]   # a store's `done` is wait_group 0; its address must change to tell steps apart
if sys.argv[1] == "arms":
    for c, o, f, w, form, x in keep(MAIN + FORMS + FENCED):
        print(f'K({"_".join((c, o, f, w, form, x))}, {COPY[c]}, {ORDERS[o]}, {FENCES[f]}, {w.upper()}, {form.upper()}, {dict(all="ALL", addr="ADDRESS", dim="DIM")[x]})')
    sys.exit()
scale = float(sys.argv[1])
def group(arms, small, maps, ahead, how, launches, gaps=(0,)):
    for a in keep(arms):
        for gap in gaps: print("_".join(a), small if a[0][1] == "t" else min(small, 4), maps, ahead, gap, how, 32, max(1, round(launches * scale)))
    print()
# how: 1 another warp acquires the maps again and again; 2 loads and stores all over; 4 prefetch.tensormap after each acquire
for small, maps, ahead, how in ((8, 1, 0, 4), (16, 4, 4, 6), (16, 4, 0, 5), (64, 1, 4, 7), (16, 4, 4, 7)): group(MAIN + FORMS, small, maps, ahead, how, 40)
for small, maps, ahead, how in ((8, 1, 0, 0), (1, 1, 0, 0), (16, 4, 4, 2), (4, 4, 4, 2)): group(FENCED, small, maps, ahead, how, 40)
# how long after the issue the edit is still too early: a spin of GAP cycles before it, beside the waits
one = lambda order: [(c, order, "both", "self", "inplace", "all") for c in COPY]
group(one("issued"), 16, 4, 4, 5, 40, (0, 250, 1000, 4000, 16000))
group(one("read") + one("done"), 16, 4, 4, 5, 40)
# the edit right after a bare prefetch.tensormap of the map: no copies in odd steps
for small, maps, ahead, how in ((8, 1, 0, 12), (8, 1, 0, 8), (16, 4, 4, 14), (4, 4, 4, 14), (4, 4, 4, 10)): group([(c, "done", f, w, "inplace", x) for c in ("lt", "lT", "sT") for f, x in (("both", "all"), ("both", "addr"), ("rel", "all")) for w in (("self", "warp", "peer") if x == "all" else ("self",))], small, maps, ahead, how, 40)
