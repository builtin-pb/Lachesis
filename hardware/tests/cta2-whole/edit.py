"""Write one arm of cta2-whole from the captured fa4-clc-causal-2cta PTX. Read README.md first. Usage:
    python3 -I -B edit.py ARM kernel.ptx out.ptx out.sites
ARM is one of B, E, A, G1, W, G4, CAL, G7, F, G8, G9. Every edit is checked against the captured line it changes (whitespace-normalized
text) and refused on any difference, so a recapture with moved lines fails here rather than editing the wrong place.
Edits prepend to or substitute within a line, so no line of the kernel moves; W and G4 also add a body before the
entry's closing brace. After writing, the arm's lines are compared with the kernel's: every differing line must be a
listed site, written as listed. out.sites lists each edited line (number, edit, before, after).

K: lines below are kernel lines. Ring words, as offsets from the dynamic shared base %r3 (K:90-186): Q FULL 0 and 8,
Q EMPTY 16 and 24 (count 1, K:98-100), KV FULL 32 + 8s, KV EMPTY 80 + 8s for stages s < 6 (count 1, K:131-137).
The producer (warp 14, both CTAs) fills per tile K0 (K:402-445), Q0 (K:447-483), Q1 (K:490-527), V0 (K:530-560), then
Kj, Vj for j = 1 .. n - 1 (K:571-662); every lane waits the fill's EMPTY, the even CTA's elected lane arms FULL with
both CTAs' bytes (the expect_tx lines), and each CTA's copies complete on the even CTA's FULL. After its last tile it
waits the six KV EMPTY words (K:712-809) and Q1's (K:815-820).
"""
import re, sys

LINES = 7463
ENTRY = ("kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_object_at__tensor0000o11101213_"
         "tensor0000o11101213_tensor0000o10111213_None_None_tensor0000o11101213_tensorpt_0")

# E-reacquire's sites (the expect_tx lines): FULL word, the parity register of the site's own EMPTY wait (unwritten
# between the two), the EMPTY word's register (G1's relay target), and the fill counter's guard for G1's relay
EXPECT = {
    420: ("[%r28+32]", "%r4643", "%r527", "%hw0, 6"),  # K0
    463: ("[%r3]", "%r4640", "%r559", "%hw1, 0"),  # Q0 (Q0 EMPTY at %r3+16, K:447)
    506: ("[%r21]", "%r4640", "%r568", "%hw1, 1"),  # Q1 (Q1 EMPTY at %r3+24, K:490)
    548: ("[%r34+32]", "%r580", "%r579", "%hw0, 6"),  # V0
    591: ("[%r36+32]", "%r4643", "%r591", "%hw0, 6"),  # Kj
    641: ("[%r42+32]", "%r603", "%r602", "%hw0, 6"),  # Vj
}
# the producer's EMPTY waits (every lane, both CTAs): fills, then the drain
EMPTY_WAITS = [409, 452, 495, 537, 580, 630, 719, 737, 755, 773, 791, 809, 820]
# the lines where every producer lane passes once per KV fill (the fill's odd-CTA branch), and Q1's
KV_PASS = [415, 543, 586, 636]
Q1_PASS = 501
# the drain: the line after each EMPTY wait's asm block, that wait's word base (FULL = base + 32), EMPTY register, parity
DRAIN = {
    725: ("%r638", "%r625", "%r4643"),
    743: ("%r643", "%r626", "%r627"),
    761: ("%r648", "%r628", "%r629"),
    779: ("%r653", "%r630", "%r631"),
    797: ("%r658", "%r632", "%r633"),
    815: ("%r663", "%r634", "%r635"),
}
Q1_DRAIN = 826  # after Q1's drain wait (K:820): FULL [%r21], EMPTY %r636, parity %r4640

ORIGINAL = {
    5: ".extern .shared .align 1024 .b8 __dynamic_shmem__0[];",
    39: ".reqntid 512, 1, 1",
    40: ".minnctapersm 1 .maxnreg 128",
    44: ".reg .b32 %r<4740>;",
    99: "mbarrier.init.shared.b64 [%r7], %r479;",
    132: "mbarrier.init.shared.b64 [%r3+80], %r493;",
    247: "mov.b32 %r520, 1024;",
    253: "barrier.cluster.arrive.relaxed;",
    255: "setp.eq.b32 %p41, %r2, 14;",
    368: "mov.b32 %r4643, 1;",
    415: "@%p46 bra $L__BB0_65;",
    420: "mbarrier.arrive.expect_tx.shared.b64 %rd199, [%r28+32], %r550;",
    447: "add.s32 %r559, %r3, 16;",  # after K0's copies (K:446), before Q0's EMPTY wait (K:448-455)
    463: "mbarrier.arrive.expect_tx.shared.b64 %rd204, [%r3], %r561;",
    501: "@%p46 bra $L__BB0_79;",
    506: "mbarrier.arrive.expect_tx.shared.b64 %rd209, [%r21], %r572;",
    543: "@%p46 bra $L__BB0_86;",
    548: "mbarrier.arrive.expect_tx.shared.b64 %rd214, [%r34+32], %r583;",
    586: "@%p46 bra $L__BB0_93;",
    591: "mbarrier.arrive.expect_tx.shared.b64 %rd217, [%r36+32], %r594;",
    626: "// begin inline asm",  # Vj's EMPTY wait follows (K:627-634)
    636: "@%p46 bra $L__BB0_100;",
    641: "mbarrier.arrive.expect_tx.shared.b64 %rd222, [%r42+32], %r608;",
    725: "add.s32 %r639, %r4642, 1;",
    743: "add.s32 %r644, %r640, 1;",
    761: "add.s32 %r649, %r645, 1;",
    779: "add.s32 %r654, %r650, 1;",
    797: "add.s32 %r659, %r655, 1;",
    815: "add.s32 %r636, %r3, 24;",
    826: "@%p92 bra $L__BB0_107;",
    1807: "setmaxnreg.inc.sync.aligned.u32 192;",
    7461: "ret;",
    7463: "}",
}
for n, (reg, par) in zip(EMPTY_WAITS, [("%r527", "%r4643"), ("%r559", "%r4640"), ("%r568", "%r4640"),
                                       ("%r579", "%r580"), ("%r591", "%r4643"), ("%r602", "%r603"),
                                       ("%r625", "%r4643"), ("%r626", "%r627"), ("%r628", "%r629"),
                                       ("%r630", "%r631"), ("%r632", "%r633"), ("%r634", "%r635"),
                                       ("%r636", "%r4640")]):
    ORIGINAL[n] = f"mbarrier.try_wait.parity.shared.b64 P1, [{reg}], {par}, 10000000;"

RELEASE = "mbarrier.arrive.release.cluster.shared::cluster.b64"
ACQUIRE_WAIT = ("mbarrier.try_wait.parity.shared.b64 P1,", "mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 P1,")
# G7, F, G8, G9 (HWCTA6): PTX's other release pattern, "a release or acquire-release memory fence followed by a strong
# write on M in program order" (S:7147-7160), a fence and a .relaxed.cluster arrive-on; T1449 lowers the fence to the
# release arrive's MEMBAR.ALL.CTA, MEMBAR.ALL.GPU, ERRBAR, CGAERRBAR and a CCTL.IVALL, the arrive to a bare SYNCS.ARRIVE
FENCE = "fence.acq_rel.cluster"
RELAXED = "mbarrier.arrive.relaxed.cluster.shared::cluster.b64"


def reacquire(n, full, par):
    """E-reacquire as kernels/in-scope/index.json records it: an acquiring parity wait on FULL, at the start of line n."""
    return f"{{ .reg .pred %rq; RQ_{n}: mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %rq, {full}, {par}; " \
           f"@!%rq bra RQ_{n}; }} "


def send(form, pred, empty, tmp):
    """One relay under pred to the odd CTA's copy of the EMPTY word at empty: G1's .release.cluster arrive, G7's fence
    and .relaxed.cluster arrive, or F's fence alone (no arrive)."""
    to = f"@{pred} mapa.shared::cluster.u32 {tmp}, {empty}, 1; "
    if form == "G1":
        return to + f"@{pred} {RELEASE} _, [{tmp}]; "
    if form == "G7":
        return to + f"@{pred} {FENCE}; @{pred} {RELAXED} _, [{tmp}]; "
    return f"@{pred} {FENCE}; "


def relay(guard, empty, form="G1"):
    """G1's relay by the even producer's elected lane: if the fill counter passes the guard (this stage, or Q slot,
    was filled before), arrive .release.cluster on the odd CTA's copy of the stage's EMPTY word (G7 and F: send)."""
    return f"setp.gt.s32 %hwp0, {guard}; " + send(form, "%hwp0", empty, "%hw2")


def drain_relay(n, full, empty, par, guard, form="G1"):
    """G1's relay of a stage's last fill in the drain, after the drain's EMPTY wait: the even CTA's elected lane waits
    the fill's FULL (E-reacquire's wait) and relays if the stage was filled."""
    return (f"{{ .reg .pred %hq; .reg .b32 %hx; elect.sync %hx|%hq, -1; @%p92 bra HD_{n}; @!%hq bra HD_{n}; "
            f"HR_{n}: mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %hq, {full}, {par}; @!%hq bra HR_{n}; "
            f"setp.gt.s32 %hq, {guard}; " + send(form, "%hq", empty, "%hx") + f"HD_{n}: mov.b32 %hx, 0; }} ")


def wait(label, full, par, pred):
    return f"{label}: mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 {pred}, {full}, {par}; @!{pred} bra {label}; "


def relays(fence_pred, sends):
    """One fence for several relays: the fence under fence_pred (true when any relay is made), then each relay's
    .relaxed.cluster arrive under its own guard; sends: (guard predicate, odd EMPTY word, scratch register)."""
    text = f"@{fence_pred} {FENCE}; "
    for pred, empty, tmp in sends:
        text += f"@{pred} mapa.shared::cluster.u32 {tmp}, {empty}, 1; @{pred} {RELAXED} _, [{tmp}]; "
    return text


def pairs(n, k_empty, pair, tile_start):
    """One fence for a K fill's relays (G8, G9), by the lane E-reacquire's K-site wait elects: if pair, wait the FULL
    word of the next stage, the one this pair's V fill refills (stage %r4642 + 1 mod 6, the parity flipped on the wrap,
    as K:529-533 and K:618-622 compute it), and if tile_start (K0), Q0's and Q1's FULL words at the tile's Q parity
    (%r4640, as the Q EMPTY waits at K:452 and K:495 use it); then one fence for the relays of the previous fills of
    the K and V stages (more than six KV fills begun: every tile makes 2n KV fills, so a K fill is an odd-numbered one
    and its pair's two stages were both filled before or neither) and of Q0 and Q1 (a tile done: %hw1 counts Q1 fills
    begun, this tile's not yet). The K
    stage's FULL is E-reacquire's wait at the K fill, in this lane (in G9 elected again: elect.sync elects the same
    lane for the same membermask, S:28688-28689). Each wait is on a phase a parity wait may name, the current one or
    the one before (S:29912-29914): it passes once the phase before the one this producer will arm has completed, and
    the next cannot complete before the even CTA's expect_tx for it, made after this line, nor, when refilled, before
    this relay lands (its odd copy waits for it)."""
    text, sends, guards = "{ .reg .pred %hg<5>; .reg .b32 %hn<4>; ", [], []
    if pair:
        text += ("add.s32 %hn0, %r4642, 1; setp.eq.b32 %hg0, %hn0, 6; selp.b32 %hn0, 0, %hn0, %hg0; "
                 "selp.b32 %hn1, 1, 0, %hg0; xor.b32 %hn1, %r4643, %hn1; shl.b32 %hn0, %hn0, 3; add.s32 %hn0, %r3, %hn0; "
                 "add.s32 %hn3, %hn0, 80; " + wait(f"HN_{n}", "[%hn0+32]", "%hn1", "%hg0") + "setp.gt.s32 %hg1, %hw0, 6; ")
        sends, guards = [("%hg1", k_empty, "%hn2"), ("%hg1", "%hn3", "%hn3")], ["%hg1"]
    if tile_start:
        text += wait(f"HQ0_{n}", "[%r3]", "%r4640", "%hg0") + wait(f"HQ1_{n}", "[%r21]", "%r4640", "%hg0")
        text += "setp.gt.s32 %hg3, %hw1, 0; add.s32 %hn1, %r3, 16; add.s32 %hn0, %r3, 24; "
        sends, guards = sends + [("%hg3", "%hn1", "%hn1"), ("%hg3", "%hn0", "%hn0")], guards + ["%hg3"]
    if len(guards) == 2:
        text, guards = text + "or.pred %hg4, %hg1, %hg3; ", ["%hg4"]
    return text + relays(guards[0], sends) + "} "


def own_lane(n, body):
    """G9: body by the even CTA's elected lane, outside the fill's elected branch."""
    return (f"{{ .reg .pred %he; .reg .b32 %hx; elect.sync %hx|%he, -1; @%p46 bra HG_{n}; @!%he bra HG_{n}; "
            + body + f"HG_{n}: mov.b32 %hx, 0; }} ")


# CAL: thread 0 of every CTA spins lachesis_cal[0] clock64 cycles before the second cluster barrier (K:253-254), which
# holds every thread of both CTAs, so each cluster starts its work that much later; thread 0 of CTA (0, 0, 0) records
# clock64 and globaltimer there (words 1, 2, before the spin) and at its ret (words 3, 4), the harness's clock reading
CAL_DECL = ".visible .global .align 16 .u64 lachesis_cal[5]; "
CAL_SPIN = ("{ .reg .pred %lq; .reg .b64 %ls, %ln, %lt; .reg .b32 %lx, %ly; mov.u32 %lx, %tid.x; setp.ne.b32 %lq, %lx, 0; "
            "@%lq bra LC_253; mov.u64 %ls, %clock64; mov.u64 %ln, %globaltimer; mov.u32 %lx, %ctaid.x; "
            "mov.u32 %ly, %ctaid.y; or.b32 %lx, %lx, %ly; mov.u32 %ly, %ctaid.z; or.b32 %lx, %lx, %ly; "
            "setp.ne.b32 %lq, %lx, 0; @!%lq st.global.u64 [lachesis_cal+8], %ls; @!%lq st.global.u64 [lachesis_cal+16], %ln; "
            "ld.global.u64 %lt, [lachesis_cal]; LS_253: mov.u64 %ln, %clock64; sub.u64 %ln, %ln, %ls; "
            "setp.lt.u64 %lq, %ln, %lt; @%lq bra LS_253; LC_253: mov.u64 %ln, 0; } ")
CAL_EXIT = ("{ .reg .pred %lq; .reg .b64 %ls, %ln; .reg .b32 %lx, %ly; mov.u32 %lx, %tid.x; mov.u32 %ly, %ctaid.x; "
            "or.b32 %lx, %lx, %ly; mov.u32 %ly, %ctaid.y; or.b32 %lx, %lx, %ly; mov.u32 %ly, %ctaid.z; or.b32 %lx, %lx, %ly; "
            "setp.ne.b32 %lq, %lx, 0; @%lq bra LE_7461; mov.u64 %ls, %clock64; mov.u64 %ln, %globaltimer; "
            "st.global.u64 [lachesis_cal+24], %ls; st.global.u64 [lachesis_cal+32], %ln; LE_7461: mov.u64 %ln, 0; } ")

# W and G4: an added warp 16 (544 threads). ptxas sizes a setmaxnreg kernel's entry registers for whole warpgroups: at
# .maxnreg 120 it chose 96 under 13.3.73 (5 x 128 x 96 = 61,440 <= 65,536 < 5 x 128 x 104), where the captured 512
# threads get 128 (4 x 128 x 128). A CTA's setmaxnreg.inc takes only what its .dec released (S:46441-46451): at 96, the
# four warps released to 48 and the four to 80 free 4 x 48 + 4 x 16 = 256 registers a lane, so the eight softmax warps
# can rise to 96 + 256 / 8 = 128, not the 176 HWCTA4 planned (at 176 the softmax's .inc would never return, as the
# first preflight's audit showed). So .maxnreg is 96, what ptxas uses, and the softmax's setmaxnreg.inc 128, not 192.
DECL = ".reg .b32 %hw<4>; .reg .pred %hwp<2>; "
DISPATCH = "setp.eq.b32 %hwp1, %r2, 16; @%hwp1 bra HW_WARP16; "
W_BODY = """HW_WARP16:
	ret;
"""
# G4's relay warp (HWCTA4's RELAY 4 on the kernel): in the even CTA it walks the ring in the producer's order (K:373-662):
# per tile, the first KV fill, Q0, Q1, then the tile's other 2n - 1 KV fills; for each, every lane waits the fill's
# FULL (.acquire.cta, the default), then one elected lane arrives .release.cluster on the odd CTA's EMPTY word of the
# stage (every fill, the last ones too: the producer's drain waits each). Q0's relay is made at the next tile's start,
# once a response has named one, since the kernel's drain does not wait Q0's EMPTY word (K:712-820) and an arrive on it
# after the last tile could land after the odd CTA exits. In both CTAs it reads every response and hands it back as the
# producer does (K:663-710; CLCEMPTY counts 1088, K:247); the odd CTA's only reads them. Its n is the producer's
# (K:351-361, K:386-401) from the cluster's m-block, the first its own (K:351), then each response's (K:696-705).
G4_DECL = DECL + ".reg .pred %wq<8>; .reg .b32 %w<32>; .reg .b64 %wd<2>; .reg .b128 %wh; "
G4_BODY = """HW_WARP16:
	setp.ne.b32 	%wq7, %r5, 0;
	shr.u32 	%w0, %r4, 1;
	mov.b32 	%w1, 0;
	mov.b32 	%w2, 0;
	mov.b32 	%w3, 0;
	mov.b32 	%w4, 0;
	shr.s32 	%w6, %r470, 31;
	shr.u32 	%w6, %w6, 25;
	add.s32 	%w6, %r470, %w6;
	shr.s32 	%w7, %w6, 7;
	and.b32 	%w6, %w6, -128;
	setp.ne.b32 	%wq0, %r470, %w6;
	setp.gt.s32 	%wq1, %r470, -1;
	and.pred 	%wq0, %wq1, %wq0;
	selp.b32 	%w6, 1, 0, %wq0;
	add.s32 	%w5, %w7, %w6;
	ld.param.b32 	%w8, [ENTRY_param_14];
	mapa.shared::cluster.u32 	%w9, %r14, 0;
	mov.b32 	%w27, 0;
HW_RW_TILE:
	@%wq7 bra 	HW_RW_CLC;
	sub.s32 	%w10, %w8, %w0;
	shl.b32 	%w10, %w10, 9;
	sub.s32 	%w11, %r470, %r469;
	add.s32 	%w10, %w11, %w10;
	shr.s32 	%w11, %w10, 31;
	shr.u32 	%w11, %w11, 25;
	add.s32 	%w11, %w10, %w11;
	shr.s32 	%w12, %w11, 7;
	and.b32 	%w11, %w11, -128;
	setp.ne.b32 	%wq0, %w10, %w11;
	setp.gt.s32 	%wq1, %w10, -1;
	and.pred 	%wq0, %wq1, %wq0;
	selp.b32 	%w11, 1, 0, %wq0;
	add.s32 	%w12, %w12, %w11;
	min.s32 	%w13, %w5, %w12;
	shl.b32 	%w25, %w13, 1;
	mov.b32 	%w26, 0;
HW_RW_KV:
	shl.b32 	%w20, %w2, 3;
	add.s32 	%w21, %r3, %w20;
	add.s32 	%w22, %w21, 32;
HW_RW_KVW:
	mbarrier.try_wait.parity.shared::cta.b64 	%wq5, [%w22], %w3;
	@!%wq5 bra 	HW_RW_KVW;
	elect.sync 	%w23|%wq6, -1;
	add.s32 	%w24, %w21, 80;
	@%wq6 mapa.shared::cluster.u32 	%w24, %w24, 1;
	@%wq6 mbarrier.arrive.release.cluster.shared::cluster.b64 	_, [%w24];
	add.s32 	%w2, %w2, 1;
	setp.eq.b32 	%wq5, %w2, 6;
	@%wq5 mov.b32 	%w2, 0;
	@%wq5 xor.b32 	%w3, %w3, 1;
	add.s32 	%w26, %w26, 1;
	setp.ne.b32 	%wq5, %w26, 1;
	@%wq5 bra 	HW_RW_NEXT;
HW_RW_Q0:
	mbarrier.try_wait.parity.shared::cta.b64 	%wq5, [%r3], %w4;
	@!%wq5 bra 	HW_RW_Q0;
	mov.b32 	%w27, 1;
HW_RW_Q1:
	mbarrier.try_wait.parity.shared::cta.b64 	%wq5, [%r3+8], %w4;
	@!%wq5 bra 	HW_RW_Q1;
	elect.sync 	%w23|%wq6, -1;
	add.s32 	%w24, %r3, 24;
	@%wq6 mapa.shared::cluster.u32 	%w24, %w24, 1;
	@%wq6 mbarrier.arrive.release.cluster.shared::cluster.b64 	_, [%w24];
	xor.b32 	%w4, %w4, 1;
HW_RW_NEXT:
	setp.lt.u32 	%wq5, %w26, %w25;
	@%wq5 bra 	HW_RW_KV;
HW_RW_CLC:
	mbarrier.try_wait.parity.shared::cta.b64 	%wq5, [%r666], %w1;
	@!%wq5 bra 	HW_RW_CLC;
	ld.shared.v2.b64 	{%wd0, %wd1}, [%r15];
	mov.b128 	%wh, {%wd0, %wd1};
	clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 	%wq2, %wh;
	clusterlaunchcontrol.query_cancel.get_first_ctaid::x.b32.b128 	%w14, %wh;
	fence.proxy.async.shared::cta;
	add.s32 	%w15, %w14, %r5;
	shr.u32 	%w16, %w15, 31;
	add.s32 	%w16, %w15, %w16;
	shr.s32 	%w17, %w16, 1;
	and.b32 	%w18, %w16, -2;
	setp.ne.b32 	%wq3, %w15, %w18;
	setp.lt.s32 	%wq4, %w15, 0;
	and.pred 	%wq3, %wq4, %wq3;
	selp.b32 	%w18, -1, 0, %wq3;
	add.s32 	%w0, %w17, %w18;
	mov.b32 	%w19, 1;
	mbarrier.arrive.shared::cluster.b64 	_, [%w9], %w19;
	xor.b32 	%w1, %w1, 1;
	@!%wq2 bra 	HW_RW_DONE;
	setp.eq.b32 	%wq5, %w27, 0;
	@%wq5 bra 	HW_RW_TILE;
	elect.sync 	%w23|%wq6, -1;
	add.s32 	%w24, %r3, 16;
	@%wq6 mapa.shared::cluster.u32 	%w24, %w24, 1;
	@%wq6 mbarrier.arrive.release.cluster.shared::cluster.b64 	_, [%w24];
	mov.b32 	%w27, 0;
	bra 	HW_RW_TILE;
HW_RW_DONE:
	ret;
""".replace("ENTRY", ENTRY)

ARMS = ("B", "E", "A", "G1", "W", "G4", "CAL", "G7", "F", "G8", "G9")
# the arms with G1's counters, guards and drain, each relay in its form (send): G1's, G7's; F's fences without arrives;
# G8 and G9 relay the fills in pairs, one fence a K fill (pairs), with G7's drain: G8 in E-reacquire's elected branch
# before the K fill's expect_tx and copies (K:420 K0, K:591 Kj), G9 after the copies, before the next EMPTY wait the
# producer makes (K:447, Q0's, for K0; K:626, the V fill's, for Kj); for each, the K stage's odd EMPTY word, and
# whether the tile's Q relays are made there
FORM = {"G1": "G1", "G7": "G7", "F": "F", "G8": "G7", "G9": "G7"}
PAIRS = {"G8": {420: ("%r527", True), 591: ("%r591", False)},
         "G9": {447: ("%r527", True), 626: ("%r591", False)}}


def edits(arm):
    """{line: (edit name, kind, payload)}: kind 'pre' prepends payload, 'sub' substitutes (old, new) once."""
    e = {}
    form = FORM.get(arm)
    if arm in ("E", "A", "G4") or form:
        for n, (full, par, empty, guard) in EXPECT.items():
            text, name = reacquire(n, full, par), "E-reacquire"
            if arm in ("G1", "G7", "F"):
                text, name = text + relay(guard, empty, form), name + f" + {arm} relay"
            if arm == "G8" and n in PAIRS[arm]:
                k_empty, tile_start = PAIRS[arm][n]
                text, name = text + pairs(n, k_empty, True, tile_start), name + " + G8 relays"
            e[n] = (name, "pre", text)
    if arm in ("A", "G4") or form:  # A: E with G1's .acquire.cluster EMPTY waits, no relay (the waits' own price)
        for n in EMPTY_WAITS:
            e[n] = ("EMPTY wait .acquire.cluster", "sub", ACQUIRE_WAIT)
    if arm in ("G4",) or form in ("G1", "G7"):  # F arrives nowhere, so its odd words keep their count
        e[99] = ("Q EMPTY count + rank", "pre", "add.s32 %r479, %r479, %r5; ")
        e[132] = ("KV EMPTY count + rank", "pre", "add.s32 %r493, %r493, %r5; ")
    if form:
        e[44] = (f"{arm} registers", "pre", DECL)
        e[368] = (f"{arm} fill counters", "pre", "mov.b32 %hw0, 0; mov.b32 %hw1, 0; ")
        for n in KV_PASS:
            e[n] = (f"{arm} KV fill count", "pre", "add.s32 %hw0, %hw0, 1; ")
        e[Q1_PASS] = (f"{arm} tile count", "pre", "add.s32 %hw1, %hw1, 1; ")
        for n, (base, empty, par) in DRAIN.items():
            e[n] = (f"{arm} drain relay", "pre",
                    "add.s32 %hw0, %hw0, 1; " + drain_relay(n, f"[{base}+32]", empty, par, "%hw0, 6", form))
        e[Q1_DRAIN] = (f"{arm} Q1 drain relay", "pre", drain_relay(Q1_DRAIN, "[%r21]", "%r636", "%r4640", "%hw1, 0", form))
    if arm == "G9":
        for n, (k_empty, tile_start) in PAIRS[arm].items():
            e[n] = ("G9 relays", "pre", own_lane(n, pairs(n, k_empty, True, tile_start)))
    if arm in ("W", "G4"):
        e[39] = ("544 threads", "sub", ("512", "544"))
        e[40] = (".maxnreg 96", "sub", ("128", "96"))
        e[1807] = ("softmax setmaxnreg 128", "sub", ("192", "128"))
        e[44] = ("warp 16 registers", "pre", DECL if arm == "W" else G4_DECL)
        e[255] = ("warp 16 dispatch", "pre", DISPATCH)
        e[7463] = ("warp 16 body", "body", W_BODY if arm == "W" else G4_BODY)
    if arm == "G4":
        e[247] = ("CLCEMPTY count 1088", "sub", ("1024", "1088"))
    if arm == "CAL":
        e[5] = ("CAL global", "pre", CAL_DECL)
        e[253] = ("CAL spin", "pre", CAL_SPIN)
        e[7461] = ("CAL exit clock", "pre", CAL_EXIT)
    return e


def norm(s):
    return " ".join(s.split())


def apply(arm, lines):
    out = list(lines)
    sites = []
    for n, (name, kind, payload) in sorted(edits(arm).items()):
        old = lines[n - 1]
        if norm(old) != norm(ORIGINAL[n]):
            raise SystemExit(f"edit.py: K:{n} is {old.strip()!r}, not {ORIGINAL[n]!r}: refusing to edit")
        indent = old[: len(old) - len(old.lstrip())]
        if kind == "pre":
            new = indent + payload + old.lstrip()
        elif kind == "sub":
            a, b = payload
            if old.count(a) != 1:
                raise SystemExit(f"edit.py: K:{n} holds {a!r} {old.count(a)} times")
            new = old.replace(a, b)
        else:  # the added warp's body, before the entry's closing brace
            new = payload + old
        out[n - 1] = new
        sites.append((n, name, old.rstrip("\n"), new.rstrip("\n")))
    return out, sites


def verify(lines, out, sites):
    listed = {n: after for n, _, _, after in sites}
    for n, (a, b) in enumerate(zip(lines, out), 1):
        if a != b and listed.get(n) != b.rstrip("\n"):
            raise SystemExit(f"edit.py: K:{n} changed without a listed edit")
        if a == b and n in listed:
            raise SystemExit(f"edit.py: K:{n}'s listed edit is not in the output")


def main(arm, kernel, out_ptx, out_sites):
    if arm not in ARMS:
        raise SystemExit(f"edit.py: arm {arm!r} is not one of {', '.join(ARMS)}")
    lines = open(kernel).read().splitlines(keepends=True)
    if len(lines) != LINES or ENTRY not in lines[6]:
        raise SystemExit(f"edit.py: {kernel} is not the captured kernel ({len(lines)} lines, {LINES} expected)")
    out, sites = apply(arm, lines)
    verify(lines, out, sites)
    with open(out_ptx, "w") as f:
        f.writelines(out)
    with open(out_sites, "w") as f:
        f.write(f"# {arm}: {len(sites)} edited lines of the captured kernel's {LINES}\n")
        for n, name, before, after in sites:
            f.write(f"K:{n}\t{name}\n-\t{before.strip()}\n+\t{after.strip()}\n")
    print(f"{arm}: {len(sites)} edited lines")


if __name__ == "__main__":
    if len(sys.argv) != 5:
        raise SystemExit(__doc__)
    main(*sys.argv[1:])
