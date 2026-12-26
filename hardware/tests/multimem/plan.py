# plan.py LAUNCHES [async [more]]: the record's rows (T1850-T1858), for harness.cpp. Rows named q* ask, c* calibrate, x* show what happens.
import sys
L = int(sys.argv[1]); asy = len(sys.argv) > 2
def group(rows, lever, order=1):
    for name, kernel, reader, prime in rows: print(f"{name}@{lever}{'o0' if order == 0 else ''} {kernel} {reader} {prime} {lever} 255 {order} {L}")
    print()
MP = [("T1850.q.st-then-red-release-sys", "w_MST_MREL_SYS", "r_ACQ_SYS_OWN"), ("T1850.q.red-then-red-release-sys", "w_MRED_MREL_SYS", "r_ACQ_SYS_OWN"),
      ("T1850.q.st-then-each-red-release-sys", "w_MST_UREL_SYS", "r_ACQ_SYS_OWN"), ("T1850.q.each-st-then-red-release-sys", "w_UST_MREL_SYS", "r_ACQ_SYS_OWN"),
      ("T1850.q.st-then-st-release-sys", "w_MST_SREL_SYS", "r_ACQ_SYS_OWN"), ("T1850.q.st-fence-release-red-relaxed", "w_MST_FREL_SYS", "r_ACQ_SYS_OWN"),
      ("T1850.q.read-at-next", "w_MST_MREL_SYS", "r_ACQ_SYS_NEXT"), ("T1850.q.read-sum", "w_MST_MREL_SYS", "r_ACQ_SYS_SUM"),
      ("T1850.c.red-relaxed", "w_MST_MRLX_SYS", "r_ACQ_SYS_OWN"), ("T1850.c.red-red-relaxed", "w_MRED_MRLX_SYS", "r_ACQ_SYS_OWN"), ("T1850.c.each-red-relaxed", "w_MST_URLX_SYS", "r_ACQ_SYS_OWN"),
      ("T1850.c.each-st-red-relaxed", "w_UST_MRLX_SYS", "r_ACQ_SYS_OWN"), ("T1850.c.st-relaxed", "w_MST_SRLX_SYS", "r_ACQ_SYS_OWN"), ("T1850.c.flag-first", "w_MST_EARLY_SYS", "r_ACQ_SYS_OWN"),
      ("T1850.c.relaxed-read-at-next", "w_MST_MRLX_SYS", "r_ACQ_SYS_NEXT"), ("T1850.c.relaxed-read-sum", "w_MST_MRLX_SYS", "r_ACQ_SYS_SUM"),
      ("T1851.x.red-release-gpu", "w_MST_MREL_GPU", "r_ACQ_SYS_OWN"), ("T1851.x.red-red-release-gpu", "w_MRED_MREL_GPU", "r_ACQ_SYS_OWN"), ("T1851.x.each-red-release-gpu", "w_MST_UREL_GPU", "r_ACQ_SYS_OWN"),
      ("T1851.x.release-gpu-read-sum", "w_MST_MREL_GPU", "r_ACQ_SYS_SUM"),
      ("T1851.q.own-st-red-release-gpu", "w_LST_MREL_GPU", "r_ACQ_SYS_FIRST"), ("T1851.c.own-st-red-relaxed", "w_LST_MRLX_SYS", "r_ACQ_SYS_FIRST"),
      ("T1855.x.poll-relaxed-weak-load", "w_MST_MREL_SYS", "r_RLX_SYS_OWN"), ("T1855.q.poll-relaxed-sys-load", "w_MST_MREL_SYS", "r_RLX_SYS_OWNS"), ("T1855.q.poll-relaxed-sum", "w_MST_MREL_SYS", "r_RLX_SYS_SUM")]
if asy: MP += [("T1850.q.st-then-red-async-sys", "w_MST_ASYNC_SYS", "r_ACQ_SYS_OWN"), ("T1851.x.red-async-gpu", "w_MST_ASYNC_GPU", "r_ACQ_SYS_OWN")]
ONE = [("T1852.x.st-seen-at-next-then-own", "w_NONE_SREL_SYS", "r_FAR_SYS_FOWN", 0), ("T1852.x.red-seen-at-next-then-own", "w_NONE_MREL_SYS", "r_FAR_SYS_FOWN", 0),
       ("T1852.x.the-same-alias-fence", "w_NONE_SREL_SYS", "r_FARF_SYS_FOWN", 0), ("T1852.c.each-red-alias-fence", "w_NONE_UREL_SYS", "r_FARF_SYS_FOWN", 0),
       ("T1852.x.seen-at-own-then-next", "w_NONE_SREL_SYS", "r_ACQ_SYS_FNEXT", 0), ("T1852.x.seen-at-own-then-sum", "w_NONE_SREL_SYS", "r_ACQ_SYS_FSUM", 0), ("T1852.q.seen-in-sum-then-own", "w_NONE_SREL_SYS", "r_SUMACQ_SYS_FOWN", 0),
       ("T1853.x.sum-two-writes-in-order", "w_steps_fenced", "r_watch_sum", 0), ("T1853.x.sum-two-writes-relaxed", "w_steps_bare", "r_watch_sum", 0), ("T1853.x.two-loads-relaxed", "w_steps_bare", "r_watch_two", 0)]
ALL = [("T1853.q.reduce-release-gpu-poll-relaxed", "s_TREL_GPU_RLX", 0), ("T1853.q.reduce-release-sys-poll-acquire", "s_TREL_SYS_ACQ", 0), ("T1853.c.reduce-relaxed", "s_TRLX_SYS_RLX", 0), ("T1853.c.reduce-flag-first", "s_TEARLY_SYS_RLX", 0),
       ("T1857.q.leave", "s_leave_TREL", 1), ("T1857.c.leave-relaxed", "s_leave_TRLX", 1), ("T1857.c.leave-flag-first", "s_leave_TEARLY", 1),
       ("T1854.x.group-st-own-ld", "l_AO_ST", 1), ("T1854.x.group-red-own-ld", "l_AO_RED", 1), ("T1854.x.own-st-group-sum", "l_OA_ST", 0), ("T1854.q.group-st-alias-own-ld", "l_AO_STF", 1), ("T1854.q.own-st-alias-group-sum", "l_OA_STF", 0),
       ("T1854.q.group-st-group-sum", "l_AA_ST", 0), ("T1854.q.group-red-group-sum", "l_AA_RED", 0),
       ("T1856.x.two-group-st", "f_race_multi", 0), ("T1856.c.two-each-st", "f_race_each", 0), ("T1856.x.group-st-each-st", "f_race_mixed", 0), ("T1856.x.group-red-f32", "f_race_float", 0)]
if len(sys.argv) > 3:                                    # a second run: one GPU's own .gpu flag (its reader is GPU 0's), and ld_reduce as the acquire
    MORE = [("T1851.y.group-flag-gpu-alias", "w_MST_MREL_GPU", "r_SUMACQF_GPU_OWN"), ("T1851.y.own-flag-gpu-alias", "w_MST_UREL_GPU", "r_ACQF_GPU_OWN"),
            ("T1851.y.group-flag-gpu-read-sum", "w_MST_MREL_GPU", "r_SUMACQ_GPU_SUM"), ("T1851.y.own-flag-gpu-read-sum", "w_MST_UREL_GPU", "r_ACQ_GPU_SUM"),
            ("T1851.z.own-flag-gpu", "w_MST_UREL_GPU", "r_ACQ_GPU_OWN"), ("T1851.z.own-flag-relaxed-alias", "w_MST_URLX_GPU", "r_ACQF_GPU_OWN"), ("T1851.z.group-flag-relaxed-alias", "w_MST_MRLX_GPU", "r_SUMACQF_GPU_OWN"),
            ("T1851.z.own-flag-relaxed-read-sum", "w_MST_URLX_GPU", "r_ACQ_GPU_SUM"), ("T1851.z.group-flag-relaxed-read-sum", "w_MST_MRLX_GPU", "r_SUMACQ_GPU_SUM"),
            ("T1855.q.poll-sum-acquire", "w_MST_MREL_SYS", "r_SUMACQ_SYS_OWN"), ("T1855.c.poll-sum-relaxed", "w_MST_MREL_SYS", "r_SUMRLX_SYS_OWN"), ("T1855.c.flag-relaxed-poll-sum", "w_MST_MRLX_SYS", "r_SUMACQ_SYS_OWN")]
    for lever in (1, 17, 8, 16, 2, 9, 64): group([r + (1,) for r in MORE], lever)
    sys.exit()
for lever in (1, 17, 8): group([r + (1,) for r in MP], lever)
group([r + (1,) for r in MP], 16)
for order in (0, 1):
    for lever in (0, 32, 1): group(ONE, lever, order)
for lever in (0, 1, 32, 64, 17): group([(n, k, "-", p) for n, k, p in ALL], lever)
group([("T1856.q.add-" + n, "a_" + k, "-", 0) for n, k in (("sys", "SYS"), ("gpu", "GPU"), ("cta", "CTA"), ("mixed-sys", "MIXED"), ("mixed-gpu", "MIXEDGPU"))] + [("T1856.c.add-split", "a_SPLIT", "-", 0)], 0)
for lag in (20000, 200000):
    for n, k in (("q.waits", "wait"), ("c.does-not-wait", "nowait")): print(f"T1858.{n}-{lag} h_store h_sum_{k} 0 0 {lag} 0 {L * 4}")
    print()
