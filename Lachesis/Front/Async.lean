import Front.Memory

/-!
# Asynchronous copies, Tensor Memory and matrices

The table's entries for the bulk and tensor copies and their groups, `cp.async`, `cp.reduce`, the `tcgen05` family,
cluster launch control, and the warp-level matrix instructions. Each entry cites its instruction's syntax block.
-/

namespace Lachesis.Front

/-! ## Bulk copies and Tensor Core -/

/-- A copy's completion mechanism: an mbarrier's (`true`) or the bulk async-group's. `.mbarrier::report::disabled`
is the default report mechanism (S:20716–20721); the others inspect the data and report on the mbarrier
(S:20713–20800), which no event takes, so they are not read. -/
def completion : R Bool := do
  ignore ["mbarrier::report::disabled"] "the default report mechanism (S:20721)"
  need "completion" [("mbarrier::complete_tx::bytes", true), ("bulk_group", false)]

/-- `.multicast::cluster{::16b, ::32b}`: the CTA mask's type where the qualifier is given, 16 bits by default (S:21290–21297,
S:22459–22464, S:45146–45154). -/
def multicast : R (Option PTX.Ty) :=
  one [("multicast::cluster", .b 16), ("multicast::cluster::16b", .b 16), ("multicast::cluster::32b", .b 32)]

/-- `cp.async.bulk{.sem}{.scope}.dst.src.completion{.multicast}{.type} [dst], [src], size{, [mbar]}{, ctaMask}`
(S:21101–21210): `Instr.cpBulk`, in PTX's directions. A copy to `.shared::cta` or `.shared::cluster` from `.global`,
or to `.shared::cluster` from `.shared::cta`, completes on an mbarrier in the destination's window; one to `.global`
from `.shared::cta` is in the bulk async-group. `.multicast::cluster` takes only `.shared::cluster` from `.global`,
with its CTA mask (`multicast`). `.weak` is the default (S:21318). Refused by name: `.relaxed.scope`, whose data
accesses are "naturally-aligned strong memory operations" of 16 bytes at the scope (S:21117, S:21322–21323), beyond the
memory model's 64-bit scalars (S:6857–6858). -/
def cpBulk : Form := do
  refuseQ (· == "relaxed") "cp.async.bulk.relaxed.scope, strong 16-byte accesses (S:21322-21323) beyond the memory model's 64-bit scalars (S:6857-6858)"
  ignore ["weak"] "the copy's one semantics (S:21104, S:21139, S:21175, S:21193)"
  let dw ← need "destination" bulkWins
  let sw ← need "source" bulkWins
  let mbQ ← completion
  let mc ← multicast
  match dw, sw, mbQ, mc with
  | .sp .shared, .sp .global, true, none | .cluster, .sp .global, true, _ | .cluster, .sp .shared, true, none
  | .sp .global, .sp .shared, false, none => pure ()
  | _, _, _, _ => throw "not covered: cp.async.bulk in this direction"
  let d ← mem dw
  let s ← mem sw
  let k ← src (.b 32)
  let mb ← if mbQ then some <$> mem dw else pure none
  let cm ← mc.mapM src
  pure (.ins [.cpBulk dw sw d s (.bytes k) mb cm false])

/-- `cp.async.bulk.tensor.Nd.dst.src{.tile}.completion{.cta_group::k}{.multicast::cluster}` (S:22215–22405): a tile,
the box at the coordinates `[map, {c, …}]` names (`Span.tile`), with the map's address on the global side. A load to
`.shared::cta` or `.shared::cluster` from `.global` completes on an mbarrier, which with `.cta_group::2` may be in the
destination's CTA or its peer (`Instr.cpBulk`'s `g`, S:22387–22393). A store to `.global` from `.shared::cta` is in the
bulk async-group. Refused by name: the `im2col` modes, and a store with either `.cta_group`, which is ill-formed because
`.cta_group` needs the mbarrier completion (S:22387). -/
def cpTensor : Form := do
  refuseQ (fun q => q.startsWith "override::" || q.startsWith "im2col::w" || q == "im2col_no_offs::w" || q.startsWith "tile::")
    "cp.async.bulk.tensor .override, im2col::w, gather4 or scatter4, or an OOB-NaN or 96-byte-swizzle map (S:22101, S:4758, S:4539, S:4529, S:5155)"
  let dim ← need "dimension" [("1d", 1), ("2d", 2), ("3d", 3), ("4d", 4), ("5d", 5)]
  let dw ← need "destination" bulkWins
  let sw ← need "source" bulkWins
  ignore ["tile"] "the load mode assumed when absent (S:22399)"
  refuseQ (["im2col", "im2col_no_offs"].contains ·) "cp.async.bulk.tensor's im2col modes (S:22232, S:22273)"
  let g ← oneOf ["cta_group::1", "cta_group::2"]
  let mbQ ← completion
  let mc ← multicast
  if mc.isSome && dw != .cluster then throw "not covered: cp.async.bulk.tensor's multicast in this direction"
  let tile : R (Src Reg × List (Src Reg)) := do
    let .mem [m, .vec cs] ← next | throw "a tensor map and its coordinates expected"
    if cs.length != dim then refuse "ill-formed: coordinates of another dimension (S:22224-22274)"
    pure (← srcOf (.b 64) m, ← cs.mapM (srcOf (.b 32)))
  match dw, sw, mbQ with
  | .sp .shared, .sp .global, true | .cluster, .sp .global, true =>
    let d ← mem dw
    let (m, cs) ← tile
    let mb ← mem dw
    let cm ← mc.mapM src
    pure (.ins [.cpBulk dw (.sp .global) d m (.tile cs) (some mb) cm (g == some "cta_group::2")])
  | .sp .global, .sp .shared, false =>
    if g.isSome then refuse "ill-formed: .cta_group without an mbarrier (S:22387)"
    let (m, cs) ← tile
    let s ← mem sw
    pure (.ins [.cpBulk (.sp .global) sw m s (.tile cs) none none false])
  | _, _, _ => throw "not covered: cp.async.bulk.tensor in this direction"

/-- `cp.async.bulk.commit_group` (S:23020–23065) where `bulk`, else `cp.async.commit_group` (S:20885–21000). -/
def groupCommit (bulk : Bool) : Form := pure (.ins [.groupCommit bulk])

/-- `cp.async.bulk.wait_group{.read} N` (S:23066–23115) where `bulk`, else `cp.async.wait_group N` (S:20885–21000). -/
def groupWait (bulk : Bool) : Form := do
  let rd ← if bulk then flag "read" else pure false
  let some n ← natLit? (← next) | throw "a constant expected"
  pure (.ins [.asyncWait (if rd then .groupRead n else .group bulk n)])

/-- A `tcgen05` instruction's required `.cta_group::1` or `.cta_group::2`: whether it is paired. PTX makes the value
the kernel's: "all tcgen05 instructions within a kernel must specify the same value of .cta_group" (S:41557;
`kernelGroup`). The kernel's value gives each step its pair (`Env.pair`), so the instruction carries no operand for
it. -/
def group : R Bool := need "cta group" [("cta_group::1", false), ("cta_group::2", true)]

/-- A statement's `.cta_group::k`, where it names one: `tcgen05`'s (`group`) or a tensor copy's (S:22387–22393). -/
def Stmt.ctaGroup (s : Stmt) : Option String := s.op.find? (·.startsWith "cta_group::")

/-- The `.cta_group` of a kernel's `tcgen05` statements: paired where they name `.cta_group::2`. Refused by name: a
kernel naming both (S:41557). -/
def kernelGroup (ss : List Stmt) : Except String Bool := do
  let gs := (ss.filterMap fun s => if s.op.head? == some "tcgen05" then s.ctaGroup else none).eraseDups
  if gs.length > 1 then throw "refused: ill-formed: tcgen05 instructions of both .cta_group::1 and .cta_group::2 in one kernel (S:41557)"
  pure (gs == ["cta_group::2"])

/-- `tcgen05.mma.cta_group::k.kind{.block_scale{.scale_vectorsize}} [d], a, b, idesc{, disable-output-lane}{, [sa],
[sb]}, en` (S:43944–43969), with A in Tensor Memory (`[a]`) or given by its descriptor: `Instr.mma`. The
disable-output-lane vector has four words, eight under `.cta_group::2` (S:44181–44190; their lanes, `Mma.on`). A
block-scaled kind takes `.block_scale` and its scale factors' Tensor Memory addresses in place of the vector
(S:43959–43969), and a vector size naming its block (`MmaKind.block`; `.scale_vec::NX` a block of K/N, S:44198–44220):
`.kind::mxf8f6f4`'s only, by default (Table 68, S:43229–43332), and `.kind::mxf4nvf4`'s required one (S:44219–44220).
A collector usage `::discard` is PTX's default (S:44262–44263). Refused by name: `.kind::tf32`, `.kind::i8`,
`.kind::mxf4` and `.kind::mxf4nvf4` with a block of 32 (D190). A negated `enable-input-d` is its value's complement,
taken into a fresh predicate (`predInto`; ptxas 13.3 takes it).

Departure from PTX (stricter): D190. `tcgen05.mma` with `.kind::tf32`, `.kind::i8` or `.kind::mxf4`, or
`.kind::mxf4nvf4` with a block of 32 (`.scale_vec::2X`, `.block32`), is refused by name. PTX: S:43954, S:44037,
S:43969 (the kinds), S:44198–44220. Basis: every `tcgen05` form of the production kernels studied decodes without
them, and the kinds read (`MmaKind`) are those MMA-Sim's function is taken for (D15) whose arithmetic the records
measured (T1570). -/
def tcMma : Form := do
  let g ← group
  let some k ← need "kind" [("kind::f16", some MmaKind.f16), ("kind::f8f6f4", some .f8f6f4),
      ("kind::mxf8f6f4", some .mxf8f6f4), ("kind::mxf4nvf4", some .mxf4nvf4), ("kind::tf32", none), ("kind::i8", none),
      ("kind::mxf4", none)] | refuse "tcgen05.mma .kind::tf32, .kind::i8 and .kind::mxf4 (D190)"
  if (← flag "block_scale") != k.block.isSome then
    refuse "ill-formed: .block_scale goes with .kind::mxf8f6f4, .kind::mxf4 and .kind::mxf4nvf4 (S:43959-43969)"
  if k.block.isSome then
    match ← one [("scale_vec::1X", k.k), ("scale_vec::2X", k.k / 2), ("scale_vec::4X", k.k / 4), ("block16", 16),
        ("block32", 32)] with
    | none => if k == .mxf4nvf4 then refuse "ill-formed: .kind::mxf4nvf4 without .scale_vectorsize (S:44219-44220)"
    | some b => if some b != k.block then
        refuse (if b == 32 then "tcgen05.mma .kind::mxf4nvf4 with a block of 32 (D190)"
          else s!"ill-formed: a block of {b} under this kind (Table 68, S:43229-43332)")
  ignore ["collector::a::discard"] "the default collector usage (S:44262)"
  ignore ["collector::b::discard"] "the default collector usage (S:44263)"
  let (d, dk) ← tmem
  let (a, aT) ← match ← next with
    | o@(.mem _) => do let (t, k) ← tmemOf o; pure (t, some k)
    | o => do pure (← srcOf (.b 64) o, none)
  let b ← src (.b 64)
  let i ← src (.b 32)
  let (ms, sc, en) ← if k.block.isSome then do pure ([], some (← tmem, ← tmem), ← next) else match ← next with
    | .vec zs => do
      if zs.length != (if g then 8 else 4) then refuse "ill-formed: disable-output-lane has 4 elements, 8 with .cta_group::2 (S:44181-44190)"
      pure (← zs.mapM (srcOf (.b 32)), none, ← next)
    | o => do pure ([], none, o)
  let (en, neg) ← predSrcOf en
  if !neg then return .ins [.mma k d dk a aT b i ms sc en]
  let t ← freshReg
  pure (.ins [predInto t en true, .mma k d dk a aT b i ms sc (.reg t)])

/-- `tcgen05.commit.cta_group::k.mbarrier::arrive::one.shared::cluster{.multicast::cluster}.b64 [mb]{, ctaMask}`
(S:45111–45156): `Instr.commit`, `.multicast::cluster` taking its CTA mask (`multicast`). Refused by name: a generic barrier
address. -/
def tcCommit : Form := do
  let _ ← group
  need "completion" [("mbarrier::arrive::one", ())]
  let mc ← multicast
  let w ← mbSpace [("shared::cluster", .cluster)]
  let mb ← mem w
  pure (.ins [.commit mb (← mc.mapM src)])

/-! ## Asynchronous copies -/

/-- `cp.async.{ca,cg}.shared{::cta}.global [dst], [src], cp-size{, src-size | , ignore-src}` (S:20856–20889):
`Instr.cpAsync`. `.cg` copies 16 bytes; `src-size` is `cp-size` where none is given; a prefetch size is a hint
(`prefetchSize`). The non-immediate predicate `ignore-src` ignores the source
"completely" and copies zeros when true (S:20886–20889). A predicate register with or without `!` selects a
`src-size` of 0 or `cp-size`. An integer expression like `!1` is a size (S:2591, S:20881–20884), outside `srcOf`. -/
def cpAsync : Form := do
  let cg ← need "cache operator" [("ca", false), ("cg", true)]
  let dw ← need "destination" ctaShared
  need "source" [("global", ())]
  prefetchSize (.sp .global)
  let d ← mem dw
  let s ← mem (.sp .global)
  let some k := (← natLit? (← next)).filter ([4, 8, 16].contains ·) | throw "cp.async's size is 4, 8 or 16"
  if cg && k != 16 then throw "cp.async.cg copies 16 bytes (S:20858-20859)"
  let E ← read
  match ← next? with
  | none => pure (.ins [.cpAsync d s k (.imm k)])
  | some o =>
    let ign := match o with
      | .word w | .neg (.word w) => (E.name w matches some (.reg _ .pred))
      | _ => false
    if ign then
      let (p, neg) ← predSrcOf o
      let (t, n) := (← freshReg, ← freshReg)
      pure (.ins [predInto t p neg, .alu .selp n [.imm 0, .imm k, .reg t], .cpAsync d s k (.reg n)])
    else pure (.ins [.cpAsync d s k (← srcOf (.u 32) o)])

/-- `cp.async.wait_all`, read as the two lines it "is equivalent to: `cp.async.commit_group; cp.async.wait_group 0;`"
(S:21036–21039). -/
def asyncWaitAll : Form := pure (.ins [.groupCommit false, .asyncWait (.group false 0)])

/-- `cp.async.mbarrier.arrive{.noinc}.shared{::cta}.b64 [mb]` (S:29751–29769). -/
def asyncArrive : Form := do
  let noinc ← flag "noinc"
  let w ← mbSpace ctaShared
  pure (.ins [.cpArrive (!noinc) (← mem w)])

/-- `cp.reduce.async.bulk{.relaxed.scope}.global.shared::cta.bulk_group.op.type [dst], [src], size` (S:21425–21460;
the `.global` row, S:21531–21545): `Instr.cpReduce`. Its type and operation are read as `atom`'s (`atomOp`, with the
floats `.f32`, `.f64`, `.f16` and `.bf16`), always preserving subnormals (S:21500–21503; `.f64` supports them,
S:11208–11209). `.relaxed.sys` is the default (S:21604) and `.relaxed.gpu` the scope the model's updates take
(`sysScope`), so both are the form without them. Refused by name: `.min` and `.max` on `.f16` and `.bf16`, whose NaNs
PTX does not state (S:21531–21545); `.relaxed` at `.cta` or `.cluster`, a narrower scope than the model's updates
(S:21600–21602); the `.shared::cluster` and tensor forms (S:21432, S:22656). -/
def cpReduce : Form := do
  refuseQ (fun q => ["shared::cluster", "tensor"].contains q)
    "cp.reduce.async.bulk to .shared::cluster, or .tensor (S:21432, S:22656)"
  if ← flag "relaxed" then
    if (← need "scope" scopes) != sysScope then
      refuse "cp.reduce.async.bulk.relaxed at .cta or .cluster scope (the reduction's updates are at .gpu, S:21600-21602)"
  need "destination" [("global", ())]
  need "source" [("shared::cta", ())]
  need "completion" [("bulk_group", ())]
  let q := (← getThe Rest).quals
  if let (some o, some t) := (q.find? (["min", "max"].contains ·), q.find? (["f16", "bf16"].contains ·)) then
    refuse s!"cp.reduce.async.bulk.{o}.{t} (S:21531-21545)"
  let (t, _, o) ← atomOp ["f32", "f64", "f16", "bf16"] (fun _ => some false) false
  let d ← mem (.sp .global)
  let s ← mem (.sp .shared)
  let k ← src (.u 32)
  pure (.ins [.cpReduce d s k o (t.width / 8)])

/-- `prefetch.tensormap [a]` (S:19065–19080), generic addressing: `Instr.prefetchMap`. -/
def prefetchMap : Form := do need "kind" [("tensormap", ())]; pure (.ins [.prefetchMap (← mem .generic)])

/-- `cp.async.bulk.prefetch.tensor.Nd.L2.global{.tile} [map, {c, …}]` (S:22804–22832), "a hint to the system to
initiate the asynchronous prefetch of tensor data to the cache" (S:22808): the map's prefetch, `prefetch.tensormap`'s
(`Instr.prefetchMap`; "the generic address of the opaque tensor-map object", S:22833), each coordinate then read into
a scratch register no line reads, so that it is read as every operand is. Not covered: the other load modes, overrides and the eviction priority.

Departure from PTX (choice, looser): D-TPF. The box is no access: PTX treats the prefetch as "a weak memory operation"
(S:22925), so another thread's unordered write to the box would race with it, which the model does not judge. PTX:
S:22808, S:22925. Basis: the prefetch changes no value a thread reads; on the B300 it did not fault on never-mapped
memory and left no stale value after racing or earlier prefetches (T1641, pending its record). -/
def prefetchTensor : Form := do
  let dim ← need "dimension" [("1d", 1), ("2d", 2), ("3d", 3), ("4d", 4), ("5d", 5)]
  need "level" [("L2", ())]
  need "source" [("global", ())]
  ignore ["tile"] "the load mode assumed when absent (S:22870)"
  let .mem [m, .vec cs] ← next | throw "a tensor map and its coordinates expected"
  if cs.length != dim then refuse "ill-formed: coordinates of another dimension (S:22841-22866)"
  let m ← srcOf (.b 64) m
  let r ← freshReg
  pure (.ins (.prefetchMap m :: (← cs.mapM (srcOf (.b 32))).map fun c => .alu .mov r [c]))

/-! ## Tensor Memory -/

/-- The `.cta_group::k.sync.aligned` qualifiers of `tcgen05.alloc.cta_group::k.sync.aligned.shared::cta.b32 [dst],
nCols`, `tcgen05.dealloc.cta_group::k.sync.aligned.b32 taddr, nCols` and
`tcgen05.relinquish_alloc_permit.cta_group::k.sync.aligned` (S:41435–41439, S:41606–41620), read by `tcAlloc`,
`tcDealloc` and `tcRelinquish`. -/
def ctaGroupSync : R Unit := do
  let _ ← group
  syncAligned
def tcAlloc : Form := do
  ctaGroupSync
  if !(← flag "shared::cta") then refuse "a generic tcgen05.alloc destination (S:41435; no form reads one)"
  need "type" [("b32", ())]
  let a ← mem (.sp .shared)
  pure (.ins [.alloc a (← src (.b 32))])
def tcDealloc : Form := do
  ctaGroupSync
  need "type" [("b32", ())]
  let t ← src (.b 32)
  pure (.ins [.dealloc t (← src (.b 32))])
def tcRelinquish : Form := do ctaGroupSync; pure (.ins [.relinquish])

/-- The `tcgen05.ld` and `st` shapes, each with its registers per repeat (Tables 59, 61, S:41764–41826). Refused by
name: `.16x64b` and `.16x128b`, which no production kernel studied or litmus test uses. -/
def tcShapes : List (String × Option (TcShape × Nat)) :=
  [("32x32b", some (.s32x32b, 1)), ("16x256b", some (.s16x256b, 4)), ("16x32bx2", some (.s16x32bx2, 1)),
   ("16x64b", none), ("16x128b", none)]

/-- `tcgen05.ld.sync.aligned.shape.num.b32 r, [taddr]{, half}` and `tcgen05.st.sync.aligned.shape.num.b32 [taddr]{, half},
r` (S:41686–41757, S:41191–41200). The vector has the size the shape and repeat give, at most 128 registers, and
`.16x32bx2`'s half-split offset is an immediate. Refused by name: `.pack::16b` and `.unpack::16b`. -/
def tcLdSt (isLd : Bool) : Form := do
  syncAligned
  let some (sh, per) ← need "shape" tcShapes |
    refuse "tcgen05.ld/st .16x64b and .16x128b (S:39398-39443; no in-scope kernel or litmus test uses them)"
  let num ← need "repeat" ((List.range 8).map fun i => (s!"x{2 ^ i}", 2 ^ i))
  refuseQ (["pack::16b", "unpack::16b"].contains ·)
    "tcgen05.ld .pack::16b, tcgen05.st .unpack::16b (S:41686-41689; no in-scope kernel uses them)"
  need "type" [("b32", ())]
  let half : R Nat := do
    if sh != .s16x32bx2 then return 0
    let some v ← natLit? (← next) | throw "a half-split offset other than a non-negative immediate"
    pure v
  let n := per * num
  if n > 128 then refuse "ill-formed: a tcgen05.ld/st vector past 128 registers (Tables 59, 61, S:41764-41826)"
  if isLd then
    let xs ← vecOf n (← next)
    let ds ← xs.mapM (dstOf (.bits 32))
    let (t, k) ← tmem
    pure (.ins [.tcLd sh ds t k (← half)])
  else
    let (t, k) ← tmem
    let h ← half
    let xs ← vecOf n (← next)
    pure (.ins [.tcSt sh t k h (← xs.mapM (srcOf (.b 32)))])

/-- `tcgen05.wait::ld.sync.aligned`, `tcgen05.wait::st.sync.aligned` (S:42131–42133): `Instr.tcWait`. -/
def tcWait (st : Bool) : Form := do
  syncAligned
  pure (.ins [.tcWait st])

/-- `tcgen05.fence::before_thread_sync`, `::after_thread_sync` (S:41255–41265). -/
def tcFence (f : Fence) : Form := pure (.ins [.fence f])

/-- `tcgen05.cp.cta_group::k.shape{.warpx4} [taddr], s-desc` (S:42240–42320): `Instr.tcCp`, `.32x128b` with the
`.warpx4` it requires and the other shapes without it (S:42289–42291). Refused by name: `.4x256b` and `.64x128b`, whose
lanes PTX's text does not give (S:42246–42250, S:42293–42298). -/
def tcCp : Form := do
  let _ ← group
  let some sh ← need "shape" [("128x256b", some CpShape.s128x256b), ("128x128b", some .s128x128b),
      ("32x128b", some .s32x128b), ("4x256b", none), ("64x128b", none)] |
    refuse "tcgen05.cp .4x256b and .64x128b, whose lanes PTX's text does not give (S:42246-42250, S:42293-42298)"
  if (← flag "warpx4") != (sh == .s32x128b) then refuse "ill-formed: .32x128b requires .warpx4, the only shape taking it (S:42289-42291)"
  let (t, k) ← tmem
  pure (.ins [.tcCp sh t k (← src (.b 64))])

/-! ## Cluster launch control, matrices, control -/

/-- `clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes{.multicast::cluster::all}.b128
[addr], [mbar]` (S:30321–30474): `Instr.tryCancel`. `clusterlaunchcontrol.query_cancel` (S:30475–30534; `clcQuery`)
reads the response's fields (`Front.clcField`, `clcSuccess`) from the 128-bit handle (`Instr.clcQuery`):
`is_canceled.pred.b128 p, h`, `get_first_ctaid::d.b32.b128 r, h` and `get_first_ctaid.v4.b32.b128 {x, y, z, w}, h`.
A `get_first_ctaid` query takes no step where the success bit is clear (S:30511–30512), and `w` is any 32-bit value
(S:30506). -/
def clcTry : Form := do
  need "async" [("async", ())]
  need "state space" [("shared::cta", ())]
  need "completion" [("mbarrier::complete_tx::bytes", ())]
  let mc ← flag "multicast::cluster::all"
  need "type" [("b128", ())]
  let a ← mem (.sp .shared)
  let mb ← mem (.sp .shared)
  let csize := (← read).cluster
  pure (.ins [.tryCancel a mb (if mc then some (.imm (2 ^ csize - 1)) else none)])

def clcQuery : Form := do
  let q ← need "query" [("is_canceled", none), ("get_first_ctaid::x", some (some PTX.Dim3.x)),
    ("get_first_ctaid::y", some (some .y)), ("get_first_ctaid::z", some (some .z)), ("get_first_ctaid", some none)]
  let v4 ← flag "v4"
  let t ← ty ["pred", "b32"]
  need "handle type" [("b128", ())]
  let dO ← next
  let h ← src (.b 128)
  let get := fun (f : Option PTX.Dim3) (d : Reg) =>
    (Instr.clcQuery d h clcSuccess (f.map clcField) : Instr Reg)
  match q, v4, t, dO with
  | none, false, .pred, o => do pure (.ins [get none (← dstOf .pred o)])
  | some (some f), false, .b 32, o => do pure (.ins [get (some f) (← dstOf (.bits 32) o)])
  | some none, true, .b 32, .vec [x, y, z, w] =>
    let x ← dstOf (.bits 32) x
    let y ← dstOf (.bits 32) y
    let z ← dstOf (.bits 32) z
    let w ← if w matches .sink then pure [] else do pure [Instr.havoc 32 (← dstOf (.bits 32) w) []]
    pure (.ins ([get (some .x) x, get (some .y) y, get (some .z) z] ++ w))
  | _, _, _, _ => throw "clusterlaunchcontrol.query_cancel not in the layer"

/-- `mma.sync.aligned.m16n8k16.row.col.dtype.f16.f16.ctype` and its `.bf16` form, and `.m16n8k8` at `.tf32`
(S:34102–34728): `Instr.mmaSync`, with A's and D's types and the fragment sizes PTX's tables give (S:33048–33460,
S:34113–34125). A source element may be a literal (S:5683–5685), C's at C's type (`.f32` or `.f16x2`'s `.b32`), A's
and B's at `.b32`; D's may be the sink `_` (S:7731–7733). Refused by name: `.m16n8k8` at `.f16` and `.bf16`, unmeasured
(D15), and the other shapes and types PTX gives (S:34112–34184); in an `.f32` C, a 64-bit floating-point literal
(decimal or `0d`) whose low 32 bits are not its value at `.f32`, as ptxas 12.8 to 13.3 take there those bits, not the
value converted (S:2433–2438), so that only `0.` is read among the decimal ones. -/
def mmaSync : Form := do
  need "aligned" [("aligned", ())]
  let some k16 ← one [("m16n8k16", true), ("m16n8k8", false)] | refuse "mma.sync of another shape (S:34112-34184)"
  need "A's layout" [("row", ())]
  need "B's layout" [("col", ())]
  let fl : List (String × Float.Fmt) := [("f16", Float.f16), ("bf16", Float.bf16), ("tf32", Float.tf32), ("f32", Float.f32)]
  let tyOf : R Float.Fmt := do
    let some f ← one fl | refuse "mma.sync at another type (S:34112-34184)"
    pure f
  let (acc, elt, b, c) := (← tyOf, ← tyOf, ← tyOf, ← tyOf)
  unless elt == b && acc == c && (acc == Float.f32 || acc == Float.f16 && elt == Float.f16) &&
      elt != Float.f32 && !(k16 && elt == Float.tf32) do throw "mma.sync not in the layer"
  if !k16 && elt != Float.tf32 then refuse "mma.sync.aligned.m16n8k8 at a 16-bit type (unmeasured, D15; S:34113-34125)"
  let dc := acc.bits / 8 -- four elements in 32-bit registers (S:33048–33460)
  let srcs := fun (n : Nat) (t : PTX.Ty) => do (← vecOf n (← next)).mapM (srcOf t)
  let ds ← (← vecOf dc (← next)).mapM (dstOf (.bits 32))
  let as_ ← srcs 4 (.b 32)
  let bs ← srcs 2 (.b 32)
  let ct := if acc == Float.f32 then .f acc 1 else .b 32
  let cs ← (← vecOf dc (← next)).mapM fun o => do
    let c ← srcOf ct o
    if let (.word s, .imm n, .f _ _) := (o, c, ct) then
      if !(s.startsWith "0f" || s.startsWith "0F") && (litAt (.f Float.f64 1) s).any (·.toOption.map (· % 2 ^ 32) != some n) then
        refuse s!"{s} in mma.sync's C: ptxas takes a 64-bit literal's low 32 bits there, not its value (S:2433-2438)"
    pure c
  pure (.ins [.mmaSync elt acc ds as_ bs cs])

/-- `ldmatrix.sync.aligned.m8n8.num{.trans}.shared{::cta}.b16 d, [a]` and `stmatrix…` (S:34737–34760,
S:35089–35110), `num` being `.x1`, `.x2` or `.x4` registers. Refused by name: the other shapes (S:34737–34744,
S:35089–35091) and generic addressing (S:34756–34758, S:35099–35101). -/
def ldst (isLd : Bool) : Form := do
  syncAligned
  if !(← flag "m8n8") then refuse "ldmatrix or stmatrix of another shape (S:34737-34744, S:35089-35091)"
  let n ← need "num" [("x1", 1), ("x2", 2), ("x4", 4)]
  let tr ← flag "trans"
  let some w ← one ctaShared |
    refuse "ldmatrix or stmatrix by generic address (S:34756-34758, S:35099-35101)"
  need "type" [("b16", ())]
  if isLd then
    let xs ← vecOf n (← next)
    let ds ← xs.mapM (dstOf (.bits 32))
    pure (.ins [.ldmatrix tr ds (← mem w)])
  else
    let a ← mem w
    let xs ← vecOf n (← next)
    pure (.ins [.stmatrix tr a (← xs.mapM (srcOf (.b 32)))])

end Lachesis.Front
