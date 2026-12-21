import Front.Prog
import Tools.Cert

/-!
# The front end's reading of illegal and edge texts, decided

Each program is a PTX text with the rule it holds. A text the grammar rules out is not read, by name (`refused`) or
not (`fail`: the front end has no reading for it); a legal one is read, and where the rule is a reading, it reads as
its twin and not as the wrong reading's (`same`). The illegal lines are `legal/` i01–i17 and its helper's
p01–p13, each one line added to one base module; the later sections are the checks' findings on the earlier front end,
restated over this one. Texts the front end reads though ptxas rejects them are kept as witnesses, marked: the front
end assumes ptxas accepts the program (`Lachesis/SURFACE.md`).
-/

namespace Lachesis.Tests.FrontProbes
open Lachesis Lachesis.Front

/-- How the front end takes a text: `read`, `refused` (by name) or `fail`. -/
def classify {α : Type} : Except String α → String
  | .ok _ => "read"
  | .error m => if m.startsWith "refused" then "refused" else "fail"

/-- How the front end takes a kernel text. -/
def verdict (src : String) : String := classify (decodeKernelText src)

/-- How the front end takes a litmus text. -/
def lverdict (src : String) : String := classify (readLitmus src)

/-- A kernel's code and variables as the front end decodes them, or its message. -/
def kcode (t : String) : String := match decodeKernelText t with
  | .ok d => reprStr (d.body, d.V.vars.map fun v => (v.space, v.base, v.size))
  | .error e => e

/-- A litmus program's code as the front end reads it, or its message. -/
def lcode (t : String) : String := match readLitmus t with
  | .ok r => reprStr (r.d.threads.map (·.env.code))
  | .error e => e

/-- Two kernel texts both read, to the same code. -/
def same (a b : String) : Bool := verdict a == "read" && kcode a == kcode b

/-! ## Sibling blocks and a wider destination -/

/-- Two inline blocks each declare `.reg .pred P1`, `LAB_WAIT:` and `DONE:` (the shape of CUTLASS's Blackwell GEMM,
among the kernels studied). -/
def blocks : String := r#".version 9.0
.target sm_100a
.address_size 64

.entry k(
	.param .u64 k_param_0
)
{
	.reg .b32 	%r<8>;
	.shared .align 8 .b64 bar;

	mov.u32 	%r1, 0;
	{
	.reg .pred P1;
	LAB_WAIT:
	mbarrier.try_wait.parity.shared::cta.b64 P1, [bar], %r1;
	@P1 bra DONE;
	bra LAB_WAIT;
	DONE:
	}
	{
	.reg .pred P1;
	LAB_WAIT:
	mbarrier.try_wait.parity.shared::cta.b64 P1, [bar], %r1;
	@P1 bra DONE;
	bra LAB_WAIT;
	DONE:
	}
	ret;
}
"#

-- sibling blocks reuse register and label names (S:26277-26280)
#guard verdict blocks == "read"

/-- `ld.global.u32 %rd2, [%rd1]` with `%rd2` declared `.b64` (S:8053–8067 lets the register be wider). -/
def width : String := r#".version 9.0
.target sm_100a
.address_size 64

.entry k(
	.param .u64 k_param_0
)
{
	.reg .b64 	%rd<4>;

	ld.param.u64 	%rd1, [k_param_0];
	ld.global.u32 	%rd2, [%rd1];
	ret;
}
"#

#guard verdict width == "read"

/-! ## Illegal lines -/

/-- base module (`mut/base.ptx`). -/
def base : String := r#".version 9.0
.target sm_100a
.address_size 64

.entry k(
	.param .u64 k_param_0
)
.maxntid 128
{
	.reg .pred 	%p<8>;
	.reg .b16 	%rs<4>;
	.reg .b32 	%r<32>;
	.reg .b64 	%rd<16>;
	.reg .f32 	%f<8>;
	.shared .align 8 .b64 bar;
	.shared .align 16 .b8 tile[256];

	ld.param.u64 	%rd1, [k_param_0];
	mov.u32 	%r1, %tid.x;
	add.s32 	%r2, %r1, 5;
	sub.s32 	%r3, %r2, %r1;
	shl.b32 	%r9, %r1, 2;
	ld.acquire.gpu.global.u32 	%r4, [%rd1+8];
	st.shared.v4.u32 	[tile+16], {%r1, %r2, %r3, %r4};
	atom.relaxed.gpu.global.add.s32 	%r5, [%rd1], %r3;
	cvt.rn.f32.s32 	%f1, %r5;
	mbarrier.init.shared::cta.b64 	[bar], 1;
	setp.eq.s32 	%p1, %r1, 0;
	@!%p1 bra 	$L__BB0_2;
	cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [tile], [%rd1], 16, [bar];
$L__BB0_2:
	bar.sync 	0;
	tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [tile], 32;
	tcgen05.mma.cta_group::1.kind::f16 [%r6], %rd2, %rd3, %r7, {%r8, %r8, %r8, %r8}, %p2;
$L__BB0_3:
	mbarrier.try_wait.parity.shared::cta.b64 %p3, [bar], %r10;
	@!%p3 bra 	$L__BB0_3;
	ret;
}
"#

/-- The base module with `line` added before its `ret`. -/
def withLine (line : String) : String := base.replace "\tret;\n" ("\t" ++ line ++ "\n\tret;\n")


#guard verdict base == "read"

-- i01, S:7975-7981: operand width must match the instruction type
#guard verdict (withLine "add.u32 \t%r11, %rd2, %r3;") != "read"
-- i02, S:15697-15710: setp destinations are predicates
#guard verdict (withLine "setp.eq.u32 \t%r11, %r2, %r3;") != "read"
-- i03, S:9393-9400: add takes two sources
#guard verdict (withLine "add.u32 \t%r11, %r2;") != "read"
-- i04, S:27246: atom .sem has no .sc
#guard verdict (withLine "atom.sc.gpu.global.add.u32 \t%r11, [%rd1], %r2;") != "read"
-- i05, S:29876: mbarrier .scope is .cta/.cluster
#guard verdict (withLine "mbarrier.try_wait.parity.acquire.gpu.shared::cta.b64 \t%p4, [bar], %r10;") != "read"
-- i06, S:27676: red .sem has no .acquire
#guard verdict (withLine "red.acquire.gpu.global.add.u32 \t[%rd1], %r2;") != "read"
-- i07, S:17777-17801: ld has no .release
#guard verdict (withLine "ld.release.gpu.global.u32 \t%r11, [%rd1];") != "read"
-- i08, S:41433: .sync.aligned is mandatory
#guard verdict (withLine "tcgen05.alloc.cta_group::1.sync.shared::cta.b32 [tile], 32;") != "read"
-- i09, S:26671-26674: bar.red op is .and/.or/.popc
#guard verdict (withLine "bar.red.xor.pred \t%p4, 0, %p1;") != "read"
-- i10, S:44181-44190: 4 lanes with cta_group::1
#guard verdict (withLine "tcgen05.mma.cta_group::1.kind::f16 [%r6], %rd2, %rd3, %r7, {%r8, %r8}, %p2;") != "read"
-- i11, S:26893-26899: arrive .sem is .release/.relaxed
#guard verdict (withLine "barrier.cluster.arrive.acquire;") != "read"
-- i12, S:18301-18321: st has no .acquire
#guard verdict (withLine "st.acquire.gpu.global.u32 \t[%rd1], %r1;") != "read"
-- i13, S:7975-7981: operand width must match
#guard verdict (withLine "mov.u32 \t%r11, %rd1;") != "read"
-- i14, S:5681-5712: a .v4 vector has four elements
#guard verdict (withLine "ld.global.v4.u32 \t{%r11, %r12, %r13}, [%rd1];") != "read"
-- i15, S:41715-41740: .x2 of 32x32b gives two registers
#guard verdict (withLine "tcgen05.ld.sync.aligned.32x32b.x2.b32 \t{%r11}, [%r6];") != "read"
-- i16, S:29447: mbarrier .scope is .cta/.cluster
#guard verdict (withLine "mbarrier.arrive.release.gpu.shared::cta.b64 \t%rd4, [bar];") != "read"
-- i17, S:26691: a barrier id is 32-bit
#guard verdict (withLine "bar.sync \t%rd1;") != "read"

/-! ## The helper's probes (a check `helper/probes`) -/

-- p01, legal (generic address, S:41435): refused, no generic Tensor Memory allocation address is read
#guard verdict (withLine "tcgen05.alloc.cta_group::1.sync.aligned.b32 [tile], 32;") == "refused"
-- p02, legal (S:41435): .exclusive refused by name
#guard verdict (withLine "tcgen05.alloc.exclusive.cta_group::1.sync.aligned.shared::cta.b32 [tile], 32;") == "refused"
-- p03, legal (generic address, S:29874): not read, as a `.shared` variable named in a generic address (`memOf`,
-- `holds`), whose state space the instruction's does not match (S:5625-5627); a register's generic address is read
-- (`mbMem`, `Tests/FrontMore.lean`)
#guard verdict (withLine "mbarrier.try_wait.parity.b64 %p4, [bar], %r10;") == "fail"
-- p04, illegal: try_wait .ss is .shared{::cta} (S:29874)
#guard verdict (withLine "mbarrier.try_wait.parity.shared::cluster.b64 %p4, [bar], %r10;") != "read"
-- p05, legal: 8 lanes with cta_group::2 (S:44181-44190): read in a kernel as in a litmus program (the pair's 256
-- lanes, `Mma.on`); the base made paired throughout, since one kernel takes one group (S:41557)
#guard verdict ((base.replace "cta_group::1" "cta_group::2").replace "{%r8, %r8, %r8, %r8}" "{%r8, %r8, %r8, %r8, %r8, %r8, %r8, %r8}") == "read"
#guard lverdict "name p05\nexpect allowed\ngrid 2\ncluster 2\nthread 0 0\n  tcgen05.mma.cta_group::2.kind::f16 [%r6], %rd2, %rd3, %r7, {%r8, %r8, %r8, %r8, %r8, %r8, %r8, %r8}, %p2;\n" == "read"
-- p06, illegal: 4 lanes with cta_group::2
#guard verdict (base.replace "cta_group::1" "cta_group::2") == "refused"
-- p07, illegal: the mbarrier operand is missing
#guard verdict (withLine "cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [tile], [%rd1], 16;") != "read"
-- p08, illegal: no global-to-global direction (S:21101-21136)
#guard verdict (withLine "cp.async.bulk.global.global.mbarrier::complete_tx::bytes [%rd2], [%rd1], 16, [bar];") != "read"
-- p09, illegal: a scope only with .relaxed/.acquire (S:17777-17801)
#guard verdict (withLine "ld.gpu.global.u32 \t%r11, [%rd1];") != "read"
-- p10, illegal: waitComplete is a predicate register
#guard verdict (withLine "mbarrier.try_wait.parity.shared::cta.b64 _, [bar], %r10;") != "read"
-- p11, illegal: .sem and .scope together (S:29954)
#guard verdict (withLine "mbarrier.try_wait.parity.acquire.shared::cta.b64 %p4, [bar], %r10;") != "read"
-- p12, illegal: not PTX syntax (S:26661-26674)
#guard verdict (withLine "bar.sync.aligned \t0;") != "read"
-- p13, illegal: waitComplete is a predicate
#guard verdict (withLine "mbarrier.try_wait.parity.shared::cta.b64 %r11, [bar], %r10;") != "read"

/-! ## The first check's findings -/

-- 1. Two threads store to one variable: one location
def racing : String := "name probe
expect allowed
grid 1
block 64
decl .global .u32 x;
thread 0 0
  st.relaxed.gpu.global.u32 [x], 1;
thread 0 32
  st.relaxed.gpu.global.u32 [x], 2;
final x = 1
"
#guard lverdict racing == "read"
#guard (match readLitmus racing with | .ok r => r.V.vars.length == 1 | _ => false)

-- 3. An octal literal: `010` is 8 (S:2417-2420)
#guard same (withLine "add.s32 \t%r12, %r1, 010;") (withLine "add.s32 \t%r12, %r1, 8;")
#guard kcode (withLine "add.s32 \t%r12, %r1, 010;") != kcode (withLine "add.s32 \t%r12, %r1, 10;")

-- 4. A litmus kernel's threads are one block, so `LW:` in two threads is declared twice (ptxas: "Duplicate definition of
-- label"); labels of their own names read
def spins : String := "name probe
expect allowed
grid 1
block 64
decl .global .u32 x;
thread 0 0
  LW:
  ld.relaxed.gpu.global.u32 %r1, [x];
  setp.eq.u32 %p1, %r1, 0;
  @%p1 bra LW;
thread 0 32
  LW:
  ld.relaxed.gpu.global.u32 %r2, [x];
  setp.eq.u32 %p2, %r2, 0;
  @%p2 bra LW;
"
#guard lverdict spins != "read"
def spinsAcross : String :=
  ((spins.replace "0 0\n  LW:" "0 0\n  LW0:").replace "0 32\n  LW:" "0 32\n  LW1:").replace "bra LW;" "bra LW0;"
#guard lverdict spinsAcross == "read"

/-! ## The second check's findings -/

-- the tensor reduction refused by name (S:22656)
#guard verdict (withLine "cp.reduce.async.bulk.tensor.1d.global.shared::cta.add.tile.bulk_group [%rd1, {%r1}], [tile];") == "refused"
-- generic addressing on an mbarrier (S:29379, S:29457, S:29932) not read as `.shared::cta`: a `.shared` variable named
-- in a generic address is not read (`memOf`, `holds`; S:5625-5627), a register's generic address is converted (`mbMem`)
#guard verdict (withLine "mbarrier.complete_tx.b64 [bar], 32;") == "fail"
-- `.multicast::cluster::32b` not read (S:29365)
#guard verdict (withLine "mbarrier.complete_tx.relaxed.cta.shared::cluster.multicast::cluster::32b.b64 [bar], 32, %r1;") != "read"
-- `st.bulk` refused
#guard verdict (withLine "st.bulk.weak.shared::cta [tile], 16, 0;") == "refused"
-- `cp.reduce.async.bulk`'s `.global` row (S:21531–21545) and `.noftz` (S:21500–21503)
def reduce (q : String) : String := withLine ("cp.reduce.async.bulk.global.shared::cta.bulk_group." ++ q ++ " [%rd1], [tile], 16;")
#guard verdict (reduce "add.u32") == "read"
#guard verdict (reduce "add.f32") == "read"
#guard verdict (reduce "add.noftz.f32") != "read"
#guard verdict (reduce "add.noftz.f16") == "read"
#guard verdict (reduce "and.b64") == "read"
#guard verdict (reduce "add.f16") != "read"
#guard verdict (reduce "min.noftz.u32") != "read"
#guard verdict (reduce "and.u32") != "read"
#guard verdict (reduce "add.s64") != "read"
#guard verdict (reduce "add.b32") != "read"
#guard verdict (reduce "inc.s32") != "read"
#guard verdict (reduce "max.f32") != "read"
#guard verdict (reduce "add.u16") != "read"

-- `tcgen05.cp`'s shapes with the multicast each requires (S:42240-42244, S:42277-42280): `.64x128b` read with either
-- `.warpx2` and `.32x128b` with its `.warpx4`, neither without, and no multicast on another shape
#guard verdict (withLine "tcgen05.cp.cta_group::1.128x256b [%r1], %rd1;") == "read"
#guard verdict (withLine "tcgen05.cp.cta_group::1.128x128b [%r1], %rd1;") == "read"
#guard verdict (withLine "tcgen05.cp.cta_group::1.64x128b.warpx2::02_13 [%r1], %rd1;") == "read"
#guard verdict (withLine "tcgen05.cp.cta_group::1.64x128b.warpx2::01_23 [%r1], %rd1;") == "read"
#guard verdict (withLine "tcgen05.cp.cta_group::1.4x256b [%r1], %rd1;") == "read"
#guard verdict (withLine "tcgen05.cp.cta_group::1.32x128b.warpx4 [%r1], %rd1;") == "read"
#guard verdict (withLine "tcgen05.cp.cta_group::1.32x128b [%r1], %rd1;") == "refused"
#guard verdict (withLine "tcgen05.cp.cta_group::1.128x256b.warpx4 [%r1], %rd1;") == "refused"
#guard verdict (withLine "tcgen05.cp.cta_group::1.4x256b.warpx2::01_23 [%r1], %rd1;") == "refused"
#guard verdict (withLine "tcgen05.cp.cta_group::1.32x128b.warpx2::02_13 [%r1], %rd1;") == "refused"
#guard verdict (withLine "tcgen05.cp.cta_group::1.64x128b.warpx4 [%r1], %rd1;") == "refused"
#guard verdict (withLine "tcgen05.cp.cta_group::1.64x128b.b16 [%r1], %rd1;") != "read"
#guard verdict (withLine "tcgen05.cp.cta_group::1.64x128b [%r1], %rd1;") != "read"
#guard verdict (withLine "tcgen05.cp.cta_group::1.128x256b.b8x16.b6x16_p32 [%r1], %rd1;") == "refused"

-- A width no operand fixes is the type's: an immediate store is 32 bits wide
#guard same (withLine "st.global.u32 \t[%rd1], 5;") (withLine "st.global.b32 \t[%rd1], 5;")
#guard kcode (withLine "st.global.u32 \t[%rd1], 5;") != kcode (withLine "st.global.u64 \t[%rd1], 5;")

-- `.weak` is the default semantics of `ld`, `st` and `cp.async.bulk` (S:17855-17856, S:18359-18360, S:21318)
#guard same (withLine "ld.weak.global.u32 \t%r11, [%rd1];") (withLine "ld.global.u32 \t%r11, [%rd1];")
#guard same (withLine "st.weak.global.u32 \t[%rd1], %r2;") (withLine "st.global.u32 \t[%rd1], %r2;")
#guard same (withLine "cp.async.bulk.weak.shared::cluster.global.mbarrier::complete_tx::bytes [tile], [%rd1], 16, [bar];")
  (withLine "cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [tile], [%rd1], 16, [bar];")
-- `.relaxed` with a scope (S:21117-21125), strong 16-byte accesses (S:21322-21323), is refused by name in each
-- direction; nor is `.relaxed` read on a tensor copy, which PTX does not spell (S:22215-22250)
#guard verdict (withLine "cp.async.bulk.relaxed.gpu.shared::cta.global.mbarrier::complete_tx::bytes.b128 [tile], [%rd1], 16, [bar];") == "refused"
#guard verdict (withLine "cp.async.bulk.relaxed.sys.global.shared::cta.bulk_group.b128 [%rd1], [tile], 16;") == "refused"
#guard verdict (withLine "cp.async.bulk.relaxed.cluster.shared::cluster.shared::cta.mbarrier::complete_tx::bytes.b128 [%r1], [tile], 16, [%r2];") == "refused"
#guard verdict (withLine "cp.async.bulk.weak.gpu.shared::cta.global.mbarrier::complete_tx::bytes.b128 [tile], [%rd1], 16, [bar];") == "fail"
#guard verdict (withLine "cp.async.bulk.tensor.1d.relaxed.gpu.shared::cta.global.mbarrier::complete_tx::bytes [tile], [%rd1, {%r1}], [bar];") == "fail"
-- `.mbarrier::report::disabled` is the default report mechanism (S:20721), `.multicast::cluster::16b` the default mask
-- width (S:21294-21295); `::32b` reads a 32-bit mask (S:21292-21294), the others are not read
#guard same (withLine "cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes.mbarrier::report::disabled [tile], [%rd1], 16, [bar];")
  (withLine "cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [tile], [%rd1], 16, [bar];")
#guard verdict (withLine "cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes.mbarrier::report::validity::per_16bytes::8000 [tile], [%rd1], 16, [bar];") == "fail"
#guard same (withLine "cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes.multicast::cluster::16b [tile], [%rd1], 16, [bar], %rs1;")
  (withLine "cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes.multicast::cluster [tile], [%rd1], 16, [bar], %rs1;")
#guard verdict (withLine "cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes.multicast::cluster::32b [tile], [%rd1], 16, [bar], %r3;") == "read"
#guard verdict (withLine "cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes.multicast::cluster::32b [tile], [%rd1], 16, [bar], %rs1;") != "read"
#guard verdict (withLine "tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.multicast::cluster::32b.b64 [bar], %r3;") == "read"
#guard same (withLine "tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.multicast::cluster::16b.b64 [bar], %rs1;")
  (withLine "tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.multicast::cluster.b64 [bar], %rs1;")

-- `.acq_rel` is `fence`'s default semantics (S:27038-27039): `fence.sys` reads as `fence.acq_rel.sys`, not `fence.sc.sys`
#guard same (withLine "fence.sys;") (withLine "fence.acq_rel.sys;")
#guard kcode (withLine "fence.sys;") != kcode (withLine "fence.sc.sys;")
-- the qualifiers by kind, in either order (D-QO): PTX's own `fence.cluster.acq_rel;` (S:26965); a scope is required
#guard same (withLine "fence.cluster.acq_rel;") (withLine "fence.acq_rel.cluster;")
#guard same (withLine "fence.cluster;") (withLine "fence.acq_rel.cluster;")
#guard verdict (withLine "fence.sc;") != "read"
#guard verdict (withLine "fence.acq_rel.sc.sys;") != "read"

/-! ## The third check's findings -/

-- 1. Registers and variables share one namespace (S:4093-4110, S:26277-26280): the entry's register hiding a module
-- variable is decided in `Tests/FrontScope.lean`; one block declaring `x` as a register and as a variable declares it
-- twice
def shadow : String := r#".version 9.0
.target sm_100a
.address_size 64
.global .u64 x;
.entry k()
{
	.reg .b32 	%r<2>;
	.reg .b64 	%rd<2>;
	.reg .b64 	x;
	ld.global.u32 	%r1, [x];
	mov.u64 	%rd1, x;
	ret;
}
"#
#guard verdict shadow == "read"
#guard verdict (shadow.replace "\t.reg .b64 \tx;\n" "\t.reg .b64 \tx;\n\t.shared .u64 x;\n") != "read"

-- 2. A special register is a predefined variable (S:2318-2320, S:46520): its name declared is refused by name
#guard verdict (withLine ".reg .b32 \t%clock;\n\tmov.u32 \t%r11, %clock;") == "refused"
#guard verdict (withLine "mov.u32 \t%r11, %clock;") == "read"

-- 3. PTX lists these 16-bit min/max forms (S:21531–21545). The decoder refuses them by name.
-- PTX specifies `.noftz` for `.add` (S:21452–21460, S:21500–21503).
#guard verdict (reduce "min.f16") == "refused"
#guard verdict (reduce "max.f16") == "refused"
#guard verdict (reduce "min.bf16") == "refused"
#guard verdict (reduce "max.bf16") == "refused"
#guard verdict (reduce "min.noftz.f16") != "read"
#guard verdict (reduce "max.noftz.bf16") != "read"

-- 4. `tcgen05.commit`'s barrier is `.shared::cluster` or generic (S:45115); generic as on an mbarrier (`mbMem`), so a
-- `.shared` variable named in a generic address is not read (`memOf`, `holds`)
#guard verdict (withLine "tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [bar];") == "read"
#guard verdict (withLine "tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cta.b64 [bar];") != "read"
#guard verdict (withLine "tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared.b64 [bar];") != "read"
#guard verdict (withLine "tcgen05.commit.cta_group::1.mbarrier::arrive::one.b64 [bar];") == "fail"

-- 5. `.weak` stands alone in a semantics slot: `ld.global.nc`, the tensor copy and `wait_group` have none
-- (S:18086-18091, S:22215ff), and `.weak` excludes the other semantics (S:17855-17856)
#guard verdict (withLine "ld.global.nc.weak.u32 \t%r11, [%rd1];") != "read"
#guard verdict (withLine "ld.weak.acquire.gpu.global.u32 \t%r11, [%rd1];") != "read"
#guard verdict (withLine "ld.weak.weak.global.u32 \t%r11, [%rd1];") != "read"
#guard verdict (withLine "cp.async.bulk.wait_group.weak 0;") != "read"
#guard verdict (withLine "cp.async.bulk.tensor.1d.weak.shared::cluster.global.tile.mbarrier::complete_tx::bytes [tile], [%rd1, {%r1}], [bar];") != "read"

-- 6. A litmus file's `local` lines are the kernel's wherever they stand
def lateLocal : String := "name probe
expect allowed
grid 1
block 64
decl .global .u32 x;
thread 0 0
  mov.u16 %rs1, 1;
  st.relaxed.gpu.global.u32 [x], 1;
local .reg .b16 %rs<2>;
final x = 1
"
#guard lverdict lateLocal == "read"

-- 7. Statements stand inside an entry's braces, and a litmus thread never closes its kernel's block
def twoRets : String := ".version 9.0\n.target sm_100a\n.address_size 64\n.entry k()\n{\n\tret;\n\tret;\n}\n"
def retAfter : String := ".version 9.0\n.target sm_100a\n.address_size 64\n.entry k()\n{\n\tret;\n}\n\tret;\n"
#guard verdict twoRets == "read"
#guard verdict retAfter != "read"
def braced : String := racing.replace "thread 0 32\n" "thread 0 32\n  {\n" |>.replace "final x = 1\n" "  }\nfinal x = 1\n"
def reopened : String := racing.replace "thread 0 32\n" "thread 0 32\n  }\n  {\n" |>.replace "final x = 1\n" "  }\nfinal x = 1\n"
#guard lverdict braced == "read"
#guard lverdict reopened != "read"

/-! ## The fourth check's findings -/

-- 1. A litmus kernel is one block: a register declared in one thread hiding a `decl` variable is decided in
-- `Tests/FrontScope.lean`

-- 2. An entry's parameters are declared in its body's outermost block (ptxas: "Duplicate definition of variable 'p'").
-- Kept witness: the front end reads the text, ptxas rejects it
def paramDup : String := ".version 9.0\n.target sm_100a\n.address_size 64\n.entry k(\n\t.param .u64 p\n)\n{\n" ++
  "\t.reg .b64 \t%rd<2>;\n\t.reg .b64 \tp;\n\tmov.b64 \t%rd1, p;\n\tret;\n}\n"
#guard verdict paramDup == "read"
#guard verdict (paramDup.replace "\t.reg .b64 \tp;\n\tmov.b64 \t%rd1, p;\n" "\tmov.b64 \t%rd1, 0;\n") == "read"

-- 3. An entry's body is one block (ptxas: a second block after it is a syntax error)
#guard verdict (base ++ "{\n\tret;\n}\n") != "read"

-- 4. A declared scalar `%tid` beside a read of `%tid.x` (ptxas: "Unknown video selector: '.x'"). Kept witness: the
-- front end reads `%tid.x` as the special register
#guard verdict (withLine ".reg .b32 \t%tid;\n\tmov.u32 \t%r11, %tid.x;") == "read"

/-! ## The fifth check's findings -/

-- 1. ptxas reads a register's numeric suffix as a number (`%r05` is `%r<8>`'s `%r5`: the SASS stores 2, `HFMA2 R5, -RZ,
-- RZ, 0, 1.19e-07 ; STG.E desc[UR4][R2.64], R5` with `ptxas -arch=sm_100a`, CUDA 13.3): read so (`Front.rangeKey`)
def padded : String := ".version 9.0\n.target sm_100a\n.address_size 64\n.visible .entry k(.param .u64 p)\n{\n" ++
  "  .reg .b64 %rd1;\n  .reg .b32 %r05;\n  ld.param.u64 %rd1, [p];\n  mov.u32 %r05, 1;\n  {\n    .reg .b32 %r<8>;\n" ++
  "    mov.u32 %r5, 2;\n    st.global.u32 [%rd1], %r05;\n  }\n  ret;\n}\n"
#guard verdict padded == "read" && kcode padded == kcode (padded.replace "%r05" "%r5")
#guard kcode padded != kcode (padded.replace "    st.global.u32 [%rd1], %r05;\n  }\n" "  }\n  st.global.u32 [%rd1], %r05;\n")
-- ... and a variable's name so spelt: where a range `u<3>` is in scope, ptxas reads `u01` as its `u1` though a variable
-- `u01` is declared (the SASS stores through `u1`): not read; a variable `v01` beside `u<3>` is the variable (ptxas
-- stores 1 to it and loads it back)
def paddedVar : String := ".version 9.0\n.target sm_100a\n.address_size 64\n.visible .entry k(.param .u64 p)\n{\n" ++
  "  .reg .b32 u<3>;\n  .shared .align 4 .u32 u01;\n  mov.u32 u1, 1024;\n  st.shared.u32 [u01], 1;\n  ret;\n}\n"
#guard verdict paddedVar != "read"
#guard verdict (paddedVar.replace "u01" "v01") == "read"
#guard verdict (paddedVar.replace "u01" "v1") == "read"
-- ... and in a litmus file, `%r05` beside `%r5`, and the numerals are decimal digits (ptxas: unknown symbol `%r1_0`)
def litHdr : String := "name probe\nexpect allowed\ngrid 1\nblock 64\ndecl .global .u32 x;\n"
def r05 : String := litHdr ++ "thread 0 0\n  mov.u32 %r5, 1;\n  mov.u32 %r05, 2;\n  st.relaxed.gpu.global.u32 [x], %r5;\nfinal x = 1\n"
#guard lverdict r05 == "read" && lcode r05 == lcode (r05.replace "%r05" "%r5")
#guard lcode r05 != lcode (r05.replace "%r05" "%r6")
def r1_0 : String := litHdr ++ "thread 0 0\n  mov.u32 %r1_0, 1;\n  st.relaxed.gpu.global.u32 [x], %r1_0;\nfinal x = 1\n"
#guard lverdict r1_0 != "read"

-- 2. A litmus thread closes only the blocks it opens
def crossBrace : String := litHdr ++
  "thread 0 0\n  {\n  st.relaxed.gpu.global.u32 [x], 1;\nthread 0 32\n  st.relaxed.gpu.global.u32 [x], 2;\n  }\nfinal x = 1\n"
#guard lverdict crossBrace != "read"
#guard lverdict (crossBrace.replace "thread 0 0\n  {\n" "thread 0 0\n  {\n  }\n" |>.replace "2;\n  }\n" "2;\n") == "read"

/-! ## The sixth check's findings -/

-- 1. A range's prefix ends in no digit: ptxas reads `%r1<3>`'s `%r10` as `%r` and 10, the outer `%r<20>`'s (the SASS
-- stores 2 twice)
def digitRange : String := ".version 9.0\n.target sm_100a\n.address_size 64\n.visible .entry k(.param .u64 p)\n{\n" ++
  "  .reg .b64 %rd1;\n  ld.param.u64 %rd1, [p];\n  .reg .b32 %r<20>;\n  mov.u32 %r10, 7;\n  {\n    .reg .b32 %r1<3>;\n" ++
  "    mov.u32 %r10, 2;\n    st.global.u32 [%rd1+4], %r10;\n  }\n  st.global.u32 [%rd1], %r10;\n  ret;\n}\n"
#guard verdict digitRange == "fail"
#guard verdict (digitRange.replace "%r1<3>" "%q<3>") == "read"

-- 2. ptxas reads a trailing numeral modulo 2^32: `%r4294967301` is `%r<8>`'s `%r5` (the SASS stores 2 through `R5` and 7
-- after the block, CUDA 13.3): read so
def wideSuffix : String := ".version 9.0\n.target sm_100a\n.address_size 64\n.visible .entry k(.param .u64 p)\n{\n" ++
  "  .reg .b64 %rd1;\n  ld.param.u64 %rd1, [p];\n  .reg .b32 %r4294967301;\n  mov.u32 %r4294967301, 7;\n  {\n" ++
  "    .reg .b32 %r<8>;\n    mov.u32 %r4294967301, 2;\n    st.global.u32 [%rd1+4], %r5;\n  }\n" ++
  "  st.global.u32 [%rd1], %r4294967301;\n  ret;\n}\n"
#guard verdict wideSuffix == "read" && kcode wideSuffix == kcode (wideSuffix.replace "%r4294967301" "%r5")

-- 3. Only a range declares the spellings its elements' numerals name (`Front.rangeKey`; ptxas 13.3, `-arch=sm_100a`):
-- `v01` and `v1` are two registers of one block (the SASS stores 7 and `0x500000009`); `%r05` declared alone is no
-- `%r5` ("Unknown symbol '%r5'"); `%r05` beside `%r<8>` is "Duplicate definition of variable '%r05'"
def spellings : String := ".version 9.0\n.target sm_100a\n.address_size 64\n.visible .entry k(.param .u64 p)\n{\n" ++
  "  .reg .b64 %rd1;\n  ld.param.u64 %rd1, [p];\n  .reg .b32 v1;\n  .reg .b64 v01;\n  mov.u32 v1, 7;\n" ++
  "  mov.u64 v01, 0x500000009;\n  st.global.u32 [%rd1], v1;\n  st.global.u64 [%rd1+8], v01;\n  ret;\n}\n"
#guard verdict spellings == "read" && kcode spellings == kcode (spellings.replace "v01" "w")
#guard verdict (spellings.replace "  .reg .b32 v1;\n" "") == "fail"
#guard verdict (spellings.replace "  .reg .b32 v1;\n" "  .reg .b32 v<2>;\n") == "fail"

/-! ## One declaration per name in a block

A name declared twice in one block is not read; sibling and nested blocks may declare a name again, the innermost
declaration winning (`Tests/FrontScope.lean`). The seventh check's probes are `check7-probes/ptx`, with
ptxas's reading where the critics compiled them (SASS, sm_103a). -/

def hdr : String := ".version 9.0\n.target sm_100a\n.address_size 64\n"
/-- An entry storing through its parameter `p`, its body `body`. -/
def kern (body : String) : String :=
  hdr ++ ".visible .entry k(.param .u64 p)\n{\n  .reg .b64 %rd1;\n  ld.param.u64 %rd1, [p];\n" ++ body ++ "  ret;\n}\n"

-- check7 H: a use before an inner declaration of a name the outer block declares (ptxas binds the outer `%r5`, the
-- SASS stores 2): read as the outer register, the declaration's own uses the inner
def declAfterUse : String := kern ("  .reg .b32 %r<20>;\n  mov.u32 %r5, 7;\n  {\n    mov.u32 %r5, 2;\n" ++
  "    .reg .b32 %r5;\n    mov.u32 %r5, 3;\n  }\n  st.global.u32 [%rd1], %r5;\n")
#guard same declAfterUse (declAfterUse.replace "    .reg .b32 %r5;\n    mov.u32 %r5, 3;" "    .reg .b32 %q;\n    mov.u32 %q, 3;")
#guard kcode declAfterUse != kcode (declAfterUse.replace "    mov.u32 %r5, 2;\n    .reg .b32 %r5;\n" "    .reg .b32 %r5;\n    mov.u32 %r5, 2;\n")

-- check7 D: an inner `%r<5>` inside an outer `%r<20>`: the inner `%r1` is the inner range's, `%r10` the outer's
def rangeInRange : String := kern ("  .reg .b32 %r<20>;\n  mov.u32 %r10, 7;\n  {\n    .reg .b32 %r<5>;\n" ++
  "    mov.u32 %r10, 2;\n    mov.u32 %r1, 3;\n    st.global.u32 [%rd1+4], %r1;\n  }\n  st.global.u32 [%rd1], %r10;\n")
#guard same rangeInRange (rangeInRange.replace "%r<5>" "%q<5>" |>.replace "%r1," "%q1," |>.replace "], %r1;" "], %q1;")

-- check7 A, B, C, F: a range and a name of its prefix, or a single outside a range's names, are different names, in
-- nested blocks or one (A: ptxas binds the inner `%r5` to the outer `%r<20>`'s)
#guard verdict (kern ("  .reg .b32 %r<20>;\n  mov.u32 %r5, 7;\n  {\n    .reg .b32 %r;\n    mov.u32 %r, 3;\n" ++
  "    mov.u32 %r5, 2;\n    st.global.u32 [%rd1+4], %r5;\n    st.global.u32 [%rd1+8], %r;\n  }\n" ++
  "  st.global.u32 [%rd1], %r5;\n")) == "read"
#guard verdict (kern ("  .reg .b32 %r;\n  mov.u32 %r, 7;\n  {\n    .reg .b32 %r<4>;\n    mov.u32 %r1, 3;\n" ++
  "    mov.u32 %r, 2;\n    st.global.u32 [%rd1+4], %r1;\n  }\n  st.global.u32 [%rd1], %r;\n")) == "read"
#guard verdict (kern ("  .reg .b32 %r10;\n  mov.u32 %r10, 7;\n  {\n    .reg .b32 %r<5>;\n    mov.u32 %r10, 2;\n" ++
  "    mov.u32 %r1, 3;\n    st.global.u32 [%rd1+4], %r1;\n  }\n  st.global.u32 [%rd1], %r10;\n")) == "read"
#guard verdict (kern ("  .reg .b32 %r<4>;\n  .reg .b32 %r10;\n  mov.u32 %r10, 2;\n  mov.u32 %r1, 3;\n" ++
  "  st.global.u32 [%rd1+4], %r1;\n  st.global.u32 [%rd1], %r10;\n")) == "read"
-- check7 G: a name outside a range's names is undeclared
#guard verdict (kern "  .reg .b32 %r<4>;\n  mov.u32 %r7, 2;\n  st.global.u32 [%rd1], %r7;\n") == "fail"

-- check7 I: a parameter named as a module variable: the parameter, innermost, wins
def paramGlobal : String := hdr ++ ".global .u64 p;\n.visible .entry k(.param .u64 p)\n{\n  .reg .b64 %rd1;\n" ++
  "  ld.param.u64 %rd1, [p];\n  st.global.u64 [%rd1], %rd1;\n  ret;\n}\n"
#guard same paramGlobal (paramGlobal.replace ".global .u64 p;" ".global .u64 q;")

-- check7 J, K: a parameterized variable name (`s<4>`, legal: the shorthand may be used with any state space,
-- S:4292-4293) is not read
#guard verdict (kern ("  .shared .b32 s<4>;\n  .reg .b32 %r1;\n  mov.u32 %r1, 1;\n  st.shared.u32 [s2], %r1;\n" ++
  "  st.global.u32 [%rd1], %r1;\n")) != "read"
#guard verdict (hdr ++ ".global .b32 g<4>;\n.visible .entry k(.param .u64 p)\n{\n  .reg .b64 %rd1;\n" ++
  "  ld.param.u64 %rd1, [p];\n  .reg .b32 %r1;\n  mov.u32 %r1, 1;\n  st.global.u32 [g2], %r1;\n  ret;\n}\n") != "read"

-- check7 L1-L4: ptxas reads labels as written (the SASS: `bra $L05` reaches `$L05:`, not `$L5:`; `$L5:` and `$L05:` in
-- one block compile), so a label's name is its spelling
def labels (target inner : String) : String := kern ("  .reg .b32 %r1;\n  ld.global.u32 %r1, [%rd1+12];\n  {\n" ++
  s!"    bra {target};\n    add.u32 %r1, %r1, 2;\n  {inner}:\n    st.global.u32 [%rd1+4], %r1;\n  }\n" ++
  s!"  add.u32 %r1, %r1, 3;\n{target}:\n  st.global.u32 [%rd1], %r1;\n")
#guard same (labels "$L05" "$L5") (labels "$L05" "$L6")
#guard verdict (labels "$L4294967301" "$L5") == "read"
#guard verdict (kern ("  .reg .b32 %r1;\n  ld.global.u32 %r1, [%rd1+12];\n  bra $L05;\n  add.u32 %r1, %r1, 2;\n" ++
  "$L5:\n  st.global.u32 [%rd1+4], %r1;\n  add.u32 %r1, %r1, 3;\n$L05:\n  st.global.u32 [%rd1], %r1;\n")) == "read"

-- A label and a variable share one namespace (ptxas: "Label expected" for `bra s`). Kept witness: the front end reads
-- the text, ptxas rejects it
def labelVar : String := kern "  .local .b32 s;\n  bra s;\ns:\n"
#guard verdict labelVar == "read"
-- ... but a `.shared` variable's name is declared once (`Front.namedOf`)
#guard (verdict (labelVar.replace ".local" ".shared")).startsWith "refused"
#guard verdict (labelVar.replace "bra s;\ns:" "bra t;\nt:") == "read"

-- A use before every declaration of its name (ptxas: "Label expected for forward reference of '%q'") is not read
def declFirst : String := kern "  .reg .b32 %q;\n  mov.u32 %q, 1;\n  st.global.u32 [%rd1], %q;\n"
def useFirst : String := kern "  mov.u32 %q, 1;\n  .reg .b32 %q;\n  st.global.u32 [%rd1], %q;\n"
#guard verdict declFirst == "read"
#guard verdict useFirst == "fail"

-- A special register's name declared after a use of it (ptxas reads the use as the special register: `CS2R.32 R5,
-- SR_CLOCKLO`): refused by name; and a module variable named as one (ptxas: "Inconsistent redefinition of variable
-- '%laneid'"): refused by name too (`Decl.of`)
def clockBefore : String := kern ("  .reg .b32 %r1;\n  mov.u32 %r1, %clock;\n  .reg .b32 %clock;\n" ++
  "  mov.u32 %clock, 5;\n  st.global.u32 [%rd1], %r1;\n  st.global.u32 [%rd1+4], %clock;\n")
#guard verdict clockBefore == "refused"
#guard verdict (clockBefore.replace "%clock;\n  mov.u32 %clock, 5;" "%c;\n  mov.u32 %c, 5;" |>.replace "+4], %clock" "+4], %c")
  == "read"
#guard verdict (hdr ++ ".global .u32 %laneid;\n.visible .entry k(.param .u64 p)\n{\n  ret;\n}\n") != "read"
#guard verdict (hdr ++ ".global .u32 %lane;\n.visible .entry k(.param .u64 p)\n{\n  ret;\n}\n") == "read"

-- A litmus thread's nested `.reg .b32 %r` beside `%r5`, a nested `%q<2>`, and `$L5:` beside `$L05:` read
def litNested (decl : String) : String := litHdr ++ "thread 0 0\n  mov.u32 %r5, 1;\n  {\n  " ++ decl ++
  "\n  mov.u32 %r5, 2;\n  }\n  st.relaxed.gpu.global.u32 [x], %r5;\nfinal x = 2\n"
#guard lverdict (litNested ".reg .b32 %r;") == "read"
#guard lverdict (litNested ".reg .b32 %q<2>;") == "read"
#guard lverdict (litHdr ++ "thread 0 0\n  mov.u32 %r5, 1;\n  bra $L05;\n  mov.u32 %r5, 2;\n  $L5:\n" ++
  "  mov.u32 %r5, 3;\n  $L05:\n  st.relaxed.gpu.global.u32 [x], %r5;\nfinal x = 1\n") == "read"

-- A litmus file's `local` naming a register the runner declares for every thread declares it twice in the kernel's
-- block; one naming a special register the front end reads (launched or varying) is refused by name, as in a kernel's
-- body (ptxas reads a declared `%laneid` as the special register until written, then as the register: `cuobjdump
-- -sass`); another name reads
def litOwn (lines : String) : String :=
  litHdr ++ lines ++ "thread 0 0\n  st.relaxed.gpu.global.u32 [x], 1;\nfinal x = 1\n"
#guard lverdict (litOwn "local .reg .b64 %rd1;\n") != "read"
#guard lverdict (litOwn "local .reg .b32 %laneid;\n") == "refused"
#guard lverdict (litOwn "local .reg .b32 %clock;\n") == "refused"
#guard lverdict (litOwn "local .reg .b64 %rx1;\n") == "read"
#guard verdict (withLine ".reg .b32 %laneid;") == "refused"
-- ... in every declaration: a litmus file's `local` and `decl` variables, an entry's parameter, a module variable (ptxas
-- reads a variable so named as the variable, its address: `S2UR UR5, SR_CgaCtaId; ULEA UR4, UR5, 0x400`, where the
-- front end would read the special register)
#guard lverdict (litOwn "local .shared .b32 %laneid;\n") == "refused"
#guard lverdict (litOwn "decl .global .u32 %laneid;\n") == "refused"
#guard lverdict (litOwn "local .shared .b32 %lane;\n") == "read"
#guard verdict (hdr ++ ".visible .entry k(.param .u32 %laneid)\n{\n  ret;\n}\n") == "refused"
#guard verdict (hdr ++ ".global .u32 %laneid;\n.visible .entry k(.param .u64 p)\n{\n  ret;\n}\n") == "refused"

-- An entry's name is the module's (ptxas: a variable named as the entry is "Inconsistent redefinition")
#guard verdict (hdr ++ ".global .u32 k;\n.visible .entry k(.param .u64 p)\n{\n  ret;\n}\n") != "read"
#guard verdict (hdr ++ ".global .u32 k2;\n.visible .entry k(.param .u64 p)\n{\n  ret;\n}\n") == "read"

-- ptxas 13 also predefines `%stackend`, which the front end does not read: declared first it is a register; read before
-- its block's declaration (ptxas: the special register, SASS `S2R R5, SR_LMEMHIOFF`) it is undeclared, not read
def seFirst : String := kern ("  .reg .b32 %r1;\n  .reg .b32 %stackend;\n  mov.u32 %r1, %stackend;\n" ++
  "  mov.u32 %stackend, 5;\n  st.global.u32 [%rd1], %r1;\n  st.global.u32 [%rd1+4], %stackend;\n")
def seBefore : String := kern ("  .reg .b32 %r1;\n  mov.u32 %r1, %stackend;\n  .reg .b32 %stackend;\n" ++
  "  mov.u32 %stackend, 5;\n  st.global.u32 [%rd1], %r1;\n  st.global.u32 [%rd1+4], %stackend;\n")
#guard verdict seFirst == "read"
#guard verdict seBefore == "fail"

-- A block comment from one header line to a later one hides the lines between: here a live `local .reg .b64 x` and a
-- whole thread; the front end reads a litmus file line by line, so such a file is not read
def spanLocal : String := "name probe\nexpect allowed\ngrid 1\nblock 64\ndecl .global .u32 x; /* ;\n" ++
  "local .reg .b64 x;\ndecl .global .u32 y; */ // ;\nthread 0 0\n  st.relaxed.gpu.global.u32 [x], 1;\nfinal x = 1\n"
def spanThread : String := "name probe\nexpect allowed\ngrid 1\nblock 64\ndecl .global .u32 x; /* ;\nthread 0 0\n" ++
  "  st.relaxed.gpu.global.u32 [x], 2;\ndecl .global .u32 y; */ // ;\nthread 0 1\n  st.relaxed.gpu.global.u32 [x], 1;\n" ++
  "final x = 1\n"
#guard lverdict spanLocal != "read"
#guard lverdict spanThread != "read"

/-! ## The lexer -/

-- an unclosed comment or string is no text
#guard lex "ret; /* unterminated" = none && lex ".pragma \"x" = none && lex ".pragma \"x\n\";" = none

/-! ## The module's address size

The address size holds throughout the module, once (S:48416, S:48419), and is 32 where the directive is omitted
(S:48426); the front end's generic windows are 64-bit (`cvta`, `sharedGeneric`), so it reads a module only at
`.address_size 64` (`decodeKernelText`). One module whose body is `ret;`, varying only its address-size lines. -/

/-- The module with `dir` as its address-size lines. -/
def sized (dir : String) : String := s!".version 9.0\n.target sm_100a\n{dir}.visible .entry k()\n\{\n  ret;\n}\n"

#guard verdict (sized ".address_size 64\n") == "read"
-- omitted: 32 (S:48426)
#guard verdict (sized "") == "refused"
#guard verdict (sized ".address_size 32\n") == "refused"
-- given twice (S:48419)
#guard verdict (sized ".address_size 64\n.address_size 64\n") == "refused"

/-! ## Targets whose meaning the front end does not read

Under `.target sm_75` and below every lane of an `ldmatrix` must hold a valid address (S:34919–34921; `ldmatrix`
requires sm_75, S:34977), under sm_6x and below a `barrier` without `.aligned` is the aligned form (S:26761–26767),
and `map_f64_to_f32` runs `.f64` instructions as `.f32` (S:48289–48293); the front end reads none of these, so it
refuses them (`targetsOf`), `compute_xx` the synonym of `sm_xx` (S:48297). Other targets and options are read and
dropped; a module not beginning with `.version` and `.target` is refused (S:1890–1891, `decodeKernelText`). -/

/-- The `ret;` module above at `.address_size 64` with `.target tgt`. -/
def targeted (tgt : String) : String := s!".version 9.0\n.target {tgt}\n.address_size 64\n.visible .entry k()\n\{\n  ret;\n}\n"

#guard verdict (targeted "sm_62") == "refused"
#guard verdict (targeted "sm_20") == "refused"
#guard verdict (targeted "compute_60") == "refused"
#guard verdict (targeted "sm_75") == "refused"
#guard verdict (targeted "compute_75") == "refused"
#guard verdict (targeted "sm_70") == "refused"
#guard verdict (targeted "sm_80") == "read"
#guard verdict (targeted "compute_90") == "read"
#guard verdict (targeted "sm_90, map_f64_to_f32") == "refused"
#guard verdict (targeted "sm_90, texmode_independent") == "read"
#guard verdict (targeted "sm_90, debug") == "read"
-- a module begins with `.version` and then `.target` (S:1890–1891; ptxas 13.3: "Missing .target directive at start of
-- file", "Missing .version directive at start of file"): `targeted`'s module without `.target`, with it after
-- `.address_size`, and without `.version`
#guard verdict (".version 9.0\n.address_size 64\n.visible .entry k()\n{\n  ret;\n}\n") == "refused"
#guard verdict (".version 9.0\n.address_size 64\n.target sm_100a\n.visible .entry k()\n{\n  ret;\n}\n") == "refused"
#guard verdict (".target sm_100a\n.address_size 64\n.visible .entry k()\n{\n  ret;\n}\n") == "refused"
-- the header is read once (`targetsOf`): a later `.version` is not read, PTX allowing none (S:47932–47933); a later
-- `.target`, which PTX allows (S:48023–48026) and ptxas 13.3 rejects after `.address_size` ("Parsing error near
-- '.target'"), is not covered, whatever its target; and a `.target` lists at least one target (S:47958)
#guard verdict (targeted "sm_100a\n.target sm_90a") == "fail"
#guard verdict (targeted "sm_100a\n.target sm_75") == "fail"
#guard verdict (targeted "sm_100a\n.version 9.0") == "fail"
#guard verdict (".version 9.0\n.target") == "fail"

/-! ## The spellings values are read by

`launchedNames.idxOf?` takes the first match: the list's spellings are distinct, and it holds every special register. -/

#guard launchedNames.Nodup

theorem launched_all (s : PTX.SReg) : s ∈ launched := by
  rcases s with d | d | _ | d | d | d | d | d | d | _ | _ | c <;> (try rcases d with _ | _ | _) <;> (try rcases c with _ | _) <;>
    decide

/-! ## Entry directives in the launch -/

private def probeLaunch (block : Nat) : KLaunch :=
  { grid := (1, 1, 1), block := (block, 1, 1), dyn := 0, args := [0], allocs := [] }

/-- The same decoded entry admits 128 threads and excludes 129 (S:49047–49053). -/
theorem probe_launch {d : KDecoded} (hd : decodeKernelText base = .ok d) :
    (probeLaunch 128).Admits d ∧ ¬(probeLaunch 129).Admits d := by
  have hp : (decodeKernelText base).toOption.map (·.params.length) = some 1 := by native_decide
  have he : (decodeKernelText base).toOption.map (·.dirs) = some [.maxntid (128, 1, 1)] := by native_decide
  have hc : (decodeKernelText base).toOption.map (·.peers) = some false := by native_decide
  rw [hd] at hp he hc
  have hlen : d.params.length = 1 := Option.some.inj hp
  have hdirs : d.dirs = [.maxntid (128, 1, 1)] := Option.some.inj he
  have hcl : d.peers = false := Option.some.inj hc
  constructor
  · refine ⟨by decide, by decide, by simp [probeLaunch, hlen], ?_, ?_, ?_, ?_, by decide, ?_,
      by rw [hdirs, hcl]; decide⟩
    · intro p n h
      have hn := (List.of_mem_zip h).2
      simp [probeLaunch] at hn
      subst n
      exact Nat.pow_pos (by decide)
    all_goals simp [probeLaunch]
  · rintro ⟨-, -, -, -, -, -, -, -, -, h⟩
    rw [hdirs, hcl] at h
    exact (by decide : (PTX.checkLaunchDirectives [.maxntid (128, 1, 1)]
      { grid := (probeLaunch 129).grid, block := (probeLaunch 129).block, cluster := some (1, 1, 1) }).toOption ≠
        some (1, 1, 1)) h.1

-- Limits compare volume, requirements compare dimensions, and the mutually exclusive pairs cannot coincide.
open PTX in
theorem directive_shapes :
    (checkLaunchDirectives [.maxntid (1, 2, 1)] { block := (2, 1, 1) }).isOk = true ∧
    (checkLaunchDirectives [.reqntid (1, 2, 1)] { block := (1, 2, 1) }).isOk = true ∧
    (checkLaunchDirectives [.reqntid (1, 2, 1)] { block := (2, 1, 1) }).isOk = false ∧
    (checkLaunchDirectives [.reqntid (2, 1, 1), .maxntid (2, 1, 1)] { block := (2, 1, 1) }).isOk = false ∧
    (checkLaunchDirectives [.maxntid (2, 1, 1), .reqntid (2, 1, 1)] { block := (2, 1, 1) }).isOk = false ∧
    (checkLaunchDirectives [.maxclusterrank 2, .reqnctapercluster (2, 1, 1)] { grid := (2, 1, 1) }).isOk = false ∧
    (checkLaunchDirectives [.reqnctapercluster (2, 1, 1), .maxclusterrank 2] { grid := (2, 1, 1) }).isOk = false := by
  decide

open PTX in
/-- A directive stated twice with different values is refused, whichever order and whether or not either value admits
the launch (`checkEntryDirectives`, `EntryDir.clashes`, a check must-fix 1): `.maxntid 1` then `2` and both
`.maxclusterrank` orders, including `2` then `3`, which each admit a cluster of 2 but together meet no launch. -/
theorem directive_maxima :
    let cfg : LaunchConfig := { grid := (2, 1, 1), block := (2, 1, 1), cluster := some (2, 1, 1) }
    (checkLaunchDirectives [.maxntid (1, 1, 1), .maxntid (2, 1, 1)] cfg).isOk = false ∧
    (checkLaunchDirectives [.maxntid (2, 1, 1), .maxntid (1, 1, 1)] cfg).isOk = false ∧
    (checkLaunchDirectives [.maxclusterrank 1, .maxclusterrank 2] cfg).isOk = false ∧
    (checkLaunchDirectives [.maxclusterrank 2, .maxclusterrank 1] cfg).isOk = false ∧
    (checkLaunchDirectives [.maxclusterrank 2, .maxclusterrank 3] cfg).isOk = false := by
  decide

private def withDirective (s : String) : String := base.replace ".maxntid 128" s

theorem directives_parse :
    (decodeKernelText (withDirective ".maxntid 16,8")).isOk = true ∧
    (decodeKernelText (withDirective ".maxntid")).isOk = false ∧
    (decodeKernelText (withDirective ".reqntid 1,1,1,1")).isOk = false ∧
    (decodeKernelText (withDirective ".maxnreg 128,1")).isOk = false ∧
    (decodeKernelText (withDirective ".minnctapersm")).isOk = false ∧
    (readHeader "directive .explicitcluster 1\nthread 0 0\n  ret;").isOk = false ∧
    (readHeader "directive .maxclusterrank\nthread 0 0\n  ret;").isOk = false ∧
    (readHeader "directive .reqnctapercluster 1,1,1,1\nthread 0 0\n  ret;").isOk = false ∧
    (readLitmus "directive .reqnctapercluster 1\nthread 0 0\n  ret;").isOk = true := by
  native_decide

/-- The decoder names entry directives that cannot admit a launch. -/
theorem directive_refusals :
    let refusal := fun s => match decodeKernelText (withDirective s) with
      | .error e => e
      | .ok _ => ""
    refusal ".maxntid 128\n.reqntid 128" = "refused: .maxntid with .reqntid (S:49095)" ∧
    refusal ".reqntid 128\n.maxntid 128" = "refused: .maxntid with .reqntid (S:49095)" ∧
    refusal ".maxclusterrank 2\n.reqnctapercluster 2" =
      "refused: .maxclusterrank with .reqnctapercluster (S:50062)" ∧
    refusal ".maxntid 128,0,1" = "refused: .maxntid with a zero extent (S:49047–49053, S:46653–46659)" := by
  native_decide

#print axioms probe_launch
#print axioms directive_shapes
#print axioms directive_maxima
#print axioms directives_parse
#print axioms directive_refusals

/-! ## Witness: a header `local .reg` vector (a check item 7) -/

-- The same declaration used to bind scalar registers in a header while failing in a body. Neither may
-- bind the name of a vector to one of its elements (S:4115–4118, S:5683–5697).
#guard (readLitmus "local .reg .v2 .u32 %g<2>;\nthread 0 0\n  ret;") matches
  .error "not covered: a vector register (S:4115-4118)"
#guard (readLitmus "thread 0 0\n  .reg .v2 .u32 %g<2>;\n  ret;").isOk = false
#guard (readLitmus "local .reg .v2 .u32 %g<2>;\nthread 0 0\n  mov.u32 %g0, 5;") matches
  .error "not covered: a vector register (S:4115-4118)"
#guard (readLitmus "local .reg .u32 %g<2>;\nthread 0 0\n  mov.u32 %g0, 5;").isOk = true

/-! ## Witness: a litmus `cluster 0` (a check item 8) -/

-- Flipped: a litmus zero cluster extent reaches `checkLaunchDirectives` (`LitmusFile.buildLaunch`: only the
-- shape `(1, 1, 1)` is `none`), which refuses it since zero divides no axis of the grid. Before, a
-- volume of at most 1 was read as no cluster, so `cluster 0` was taken. `cluster 1` is still one CTA a cluster.
#guard (readLitmus "cluster 0\nthread 0 0\n  ret;").isOk = false
#guard (readLitmus "grid 2 2 1\ncluster 2 0 1\nthread 0 0\n  ret;").isOk = false
#guard (readLitmus "cluster 1\nthread 0 0\n  ret;").isOk = true

/-! ## Host allocations -/

private def heapStore (n : Nat) : String := s!".version 9.0
.target sm_100a
.address_size 64
.global .u32 g = 19;
.entry k() \{
  .reg .u64 %ptr;
  .reg .u32 %value;
  mov.u64 %ptr, {n};
  mov.u32 %value, 17;
  st.global.u32 [%ptr], %value;
  ret;
}"

private def heapLaunch : KLaunch :=
  { grid := (1, 1, 1), block := (1, 1, 1), dyn := 0, args := [],
    allocs := [⟨4097, 7, fun b => if b = 3 then some 43 else none⟩] }

private def heapEnv (n : Nat) : Option (Env Reg Loc) :=
  (decodeKernelText (heapStore n)).toOption.map fun d => heapLaunch.env d 0 0

/-- Host alignment is at the access's address (S:5605–5614). A declared variable takes precedence at its byte. -/
theorem heap_lookup :
    ((decodeKernelText (heapStore 4100)).toOption.map fun d =>
      let env := heapLaunch.env d 0 0
      let overlap : KLaunch := { heapLaunch with allocs := [⟨2 ^ 32, 4, fun _ => some 31⟩] }
      let word : Option (List Loc) := some [.heap 0 3, .heap 0 4, .heap 0 5, .heap 0 6]
      [decide (env.bytes (.sp .global) 4 4 4100 = word), decide (env.bytes .generic 4 4 4100 = word),
       (env.bytes (.sp .global) 4 4 4097).isNone, (env.bytes (.sp .global) 4 4 4104).isNone,
       decide ((overlap.env d 0 0).locate .generic 4 (2 ^ 32) = some (.byte "g" none 0)),
       heapLaunch.init d (.byte "g" none 0) == .num 19,
       heapLaunch.init d (.heap 0 3) == .num 43, heapLaunch.init d (.heap 0 4) == .leftover]) =
    some (List.replicate 8 true) := by
  native_decide

private def heapSetup (n : Nat) : List (Pick Reg) :=
  [⟨.alu .mov 0 [.imm n], n⟩, ⟨.alu .mov 1 [.imm 17], 17⟩]

/-- The store at 4100 takes a step. The same store at 4097 has no valid step (S:5605–5614). -/
theorem heap_store_runs :
    (∃ env rs s, heapEnv 4100 = some env ∧ Run env env.start rs s ∧ s.pc = 3) ∧
    (∃ env rs s, heapEnv 4097 = some env ∧ Run env env.start rs s ∧ ¬Exited env s ∧
      ∀ r s', ¬Valid env s r s') := by
  constructor
  · let picks := heapSetup 4100 ++ [⟨.st .weak (.sp .global) 4 (.disp 0 64 0) [.reg 1], ()⟩]
    have h : ((heapEnv 4100).bind fun env => (Cert.runOf env env.start picks).map fun (_, s) => s.pc) =
        some 3 := by native_decide
    obtain ⟨env, he, hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rs, s⟩, hr, hc⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨env, rs, s, he, Cert.run_of hr, hc⟩
  · have h : ((heapEnv 4097).bind fun env => (Cert.runOf env env.start (heapSetup 4097)).map
        fun (_, s) => Cert.stuckAt env s) = some true := by native_decide
    obtain ⟨env, he, hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rs, s⟩, hr, hc⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨env, rs, s, he, Cert.run_of hr, Cert.stuck_of hc⟩

#print axioms heap_lookup
#print axioms heap_store_runs

end Lachesis.Tests.FrontProbes
