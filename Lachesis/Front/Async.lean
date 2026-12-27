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
  ignore ["mbarrier::report::disabled"]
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
  ignore ["weak"]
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

/-- A tensor's dimension `.dim` (S:22229, S:22822). -/
def tensorDim : R Nat := need "dimension" [("1d", 1), ("2d", 2), ("3d", 3), ("4d", 4), ("5d", 5)]

/-- A tensor operand `[map, {c, …}]` of `n` coordinates (S:22224–22274, S:22318–22324, S:22841–22866): the map's
address and the coordinates. -/
def tensorOpd (n : Nat) : R (Src Reg × List (Src Reg)) := do
  let .mem [m, .vec cs] ← next | throw "a tensor map and its coordinates expected"
  if cs.length != n then refuse "ill-formed: coordinates of another dimension (S:22224-22274, S:22318-22324, S:22841-22866)"
  pure (← srcOf (.b 64) m, ← cs.mapM (srcOf (.b 32)))

/-- `cp.async.bulk.tensor.Nd.dst.src{.load_mode}.completion{.cta_group::k}{.multicast::cluster}` (S:22215–22405): a
tile, the box at the coordinates `[map, {c, …}]` names (`Span.tile`), with the map's address on the global side; with
`.tile::gather4`, a load of a 2-dimensional map's four rows `[map, {x, y0, y1, y2, y3}]` (`Span.tile`, S:4539–4567,
S:22318–22324); with `.im2col`, a load of a 3- to 5-dimensional map's column, its im2col offsets `{oW, oH, (oD)}`, one
per spatial dimension, `.b16` operands after the mbarrier, and with `.im2col_no_offs` a store of one, with none
(`Span.im2col`, S:4572–4760, S:22406–22440). A load to `.shared::cta` or `.shared::cluster` from `.global` completes on
an mbarrier, which with `.cta_group::2` may be in the destination's CTA or its peer (`Instr.cpBulk`'s `g`,
S:22387–22393). A store to `.global` from `.shared::cta` is in the bulk async-group. Refused by name: `.tile::scatter4`,
the `::w` im2col modes, and a store with either `.cta_group`, which is ill-formed because `.cta_group` needs the
mbarrier completion (S:22387). -/
def cpTensor : Form := do
  refuseQ (fun q => q.startsWith "override::" || q.startsWith "im2col::w" || q == "im2col_no_offs::w" || q == "tile::scatter4")
    "cp.async.bulk.tensor .override, im2col::w or scatter4, or an OOB-NaN or 96-byte-swizzle map (S:22101, S:4758, S:4539, S:4529, S:5155)"
  let dim ← tensorDim
  let dw ← need "destination" bulkWins
  let sw ← need "source" bulkWins
  let mode ← oneOf ["tile::gather4", "im2col", "im2col_no_offs"]
  let (gather, im2col, noOffs) := (mode == some "tile::gather4", mode == some "im2col", mode == some "im2col_no_offs")
  ignore ["tile"]  -- the load mode assumed when absent (S:22399)
  if gather && dim != 2 then refuse "ill-formed: .tile::gather4 of a map of other than 2 dimensions (S:4541)"
  if (im2col || noOffs) && dim < 3 then refuse "ill-formed: an im2col mode of a map of fewer than 3 dimensions (S:22407-22410)"
  let g ← oneOf ["cta_group::1", "cta_group::2"]
  let mbQ ← completion
  let mc ← multicast
  if mc.isSome && dw != .cluster then throw "not covered: cp.async.bulk.tensor's multicast in this direction"
  let tile := tensorOpd (if gather then 5 else dim)
  match dw, sw, mbQ with
  | .sp .shared, .sp .global, true | .cluster, .sp .global, true =>
    if noOffs then throw "ill-formed: .im2col_no_offs is a store's mode, not a load's (S:22232)"
    let d ← mem dw
    let (m, cs) ← tile
    let mb ← mem dw
    let sz : Span Reg ← if im2col then do
        let .vec os ← next | throw "im2col offsets expected (S:22406-22440)"
        if os.length + 2 != dim then refuse "ill-formed: im2col offsets other than two fewer than its dimensions (S:22410-22427)"
        pure (.im2col cs (← os.mapM (srcOf (.b 16))))
      else pure (.tile (match gather, cs with | true, x :: ys => ys.map ([x, ·]) | _, cs => [cs]))
    let cm ← mc.mapM src
    pure (.ins [.cpBulk dw (.sp .global) d m sz (some mb) cm (g == some "cta_group::2")])
  | .sp .global, .sp .shared, false =>
    if g.isSome then refuse "ill-formed: .cta_group without an mbarrier (S:22387)"
    if gather || im2col then throw "ill-formed: .tile::gather4 and .im2col are loads' modes, not a store's (S:22273)"
    let (m, cs) ← tile
    let s ← mem sw
    pure (.ins [.cpBulk (.sp .global) sw m s (if noOffs then .im2col cs [] else .tile [cs]) none none false])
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
`.kind::mxf8f6f4`'s and `.kind::mxf4`'s only, by default (Table 68, S:43229–43332), and `.kind::mxf4nvf4`'s required
one (S:44219–44220). `.kind::mxf4nvf4` with a block of 32 is `.kind::mxf4`: the same E2M1 elements, descriptor (Table 53)
and UE8M0 scales, its only scale type at that block before `sm_107f` (S:43405–43406; `MmaKind.scale`); the B300 issued
both as one instruction word and computed them alike (T1621). A collector usage `::discard` is PTX's default
(S:44262–44263). A negated `enable-input-d` is its value's complement, taken into a fresh predicate (`predInto`; ptxas
13.3 takes it).

`.ws` (S:44725–44731) only for group 1, `.kind::f16`, implicit B0 discard (S:44818–44823). No lane mask.
After the predicate only an absent or literal zero column-mask descriptor: bit 39 clear leaves all B columns
(S:44786–44790, S:40609–40617, S:40695–40698). PTX names a register. The literal is the spelling assembled
and run on B300 in `hardware/b300-2026-12-26/weight-stationary` (both probes). -/
def tcMma : Form := do
  let ws ← flag "ws"
  let g ← group
  let unsupported := "tcgen05.mma.ws outside group 1 kind::f16 with no mask or literal zero (S:44725-44746)"
  let half := "kind::f16"
  let k ← if ws then do
    if g || !(← flag half) then refuse unsupported
    pure MmaKind.wsF16
  else need "kind" [(half, MmaKind.f16), ("kind::tf32", .tf32), ("kind::f8f6f4", .f8f6f4), ("kind::i8", .i8),
    ("kind::mxf8f6f4", .mxf8f6f4), ("kind::mxf4", .mxf4), ("kind::mxf4nvf4", .mxf4nvf4)]
  if (← flag "block_scale") != k.block.isSome then
    refuse "ill-formed: .block_scale goes with .kind::mxf8f6f4, .kind::mxf4 and .kind::mxf4nvf4 (S:43959-43969)"
  let k ← if k.block.isNone then pure k else
    match ← one [("scale_vec::1X", k.k), ("scale_vec::2X", k.k / 2), ("scale_vec::4X", k.k / 4), ("block16", 16),
        ("block32", 32)] with
    | none => do
      if k == .mxf4nvf4 then refuse "ill-formed: .kind::mxf4nvf4 without .scale_vectorsize (S:44219-44220)"
      pure k
    | some b =>
      if some b == k.block then pure k
      else if k == .mxf4nvf4 && b == 32 then pure .mxf4
      else refuse s!"ill-formed: a block of {b} under this kind (Table 68, S:43229-43332)"
  if !ws then
    ignore ["collector::a::discard"]
    ignore ["collector::b::discard"]
  refuseQ (·.startsWith "collector::") "tcgen05.mma collector usage (S:44262-44263, S:44792-44823)"
  let (d, dk) ← tmem
  let (a, aT) ← match ← next with
    | o@(.mem _) => do let (t, k) ← tmemOf o; pure (t, some k)
    | o => do pure (← srcOf (.b 64) o, none)
  let b ← src (.b 64)
  let i ← src (.b 32)
  let (ms, sc, en) ← if k.block.isSome then do pure ([], some (← tmem, ← tmem), ← next) else match ← next with
    | .vec zs => do
      if ws then refuse unsupported
      if zs.length != (if g then 8 else 4) then refuse "ill-formed: disable-output-lane has 4 elements, 8 with .cta_group::2 (S:44181-44190)"
      pure (← zs.mapM (srcOf (.b 32)), none, ← next)
    | o => do pure ([], none, o)
  let (en, neg) ← predSrcOf en
  if ws then
    if let some mask ← next? then
      if rawLit? mask != some 0 then refuse unsupported
  if !neg then return .ins [.mma k d dk a aT b i ms sc en]
  let t ← freshReg
  pure (.ins [predInto t en true, .mma k d dk a aT b i ms sc (.reg t)])

/-- `tcgen05.commit.cta_group::k.mbarrier::arrive::one.shared::cluster{.multicast::cluster}.b64 [mb]{, ctaMask}`
(S:45111–45156): `Instr.commit`, `.multicast::cluster` taking its CTA mask (`multicast`), a generic barrier address in
the cluster's window (`mbMem`; S:45157–45159). -/
def tcCommit : Form := do
  let _ ← group
  needs ["mbarrier::arrive::one"]
  let mc ← multicast
  let (_, ls, mb) ← mbMem [("shared::cluster", .cluster)] .cluster
  pure (.ins (ls ++ [.commit mb (← mc.mapM src)]))

/-! ## Asynchronous copies -/

/-- `cp.async.{ca,cg}.shared{::cta}.global [dst], [src], cp-size{, src-size | , ignore-src}` (S:20856–20889):
`Instr.cpAsync`. `.cg` copies 16 bytes; `src-size` is `cp-size` where none is given; a prefetch size is a hint
(`prefetchSize`). The non-immediate predicate `ignore-src` ignores the source
"completely" and copies zeros when true (S:20886–20889). A predicate register with or without `!` selects a
`src-size` of 0 or `cp-size`. An integer expression like `!1` is a size (S:2591, S:20881–20884), outside `srcOf`. -/
def cpAsync : Form := do
  let cg ← need "cache operator" [("ca", false), ("cg", true)]
  let dw ← need "destination" ctaShared
  needs ["global"]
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

/-- `cp.async.mbarrier.arrive{.noinc}{.shared{::cta}}.b64 [mb]` (S:29751–29769), a generic address in the
`.shared::cta` window (`mbMem`; S:29770–29772). -/
def asyncArrive : Form := do
  let noinc ← flag "noinc"
  let (_, ls, a) ← mbMem ctaShared (.sp .shared)
  pure (.ins (ls ++ [.cpArrive (!noinc) a]))

/-- `cp.reduce.async.bulk{.relaxed.scope}.global.shared::cta.bulk_group.op.type [dst], [src], size` (S:21425–21460; the
`.global` row, S:21531–21545): `Instr.cpReduce`. Its type and operation are read as `atom`'s (`atomOp`, with the floats
`.f32`, `.f64`, `.f16` and `.bf16`), always preserving subnormals (S:21500–21503; `.f64` supports them, S:11208–11209).
`.relaxed.sys` is the default (S:21604) and the scope of the model's updates.
Refused by name: `.min` and `.max` on `.f16` and `.bf16`, whose NaNs PTX does not state (S:21531–21545); `.relaxed` at
a narrower scope (S:21600–21602), which no kernel studied uses; the `.shared::cluster` and tensor forms
(S:21432, S:22656). -/
def cpReduce : Form := do
  refuseQ (fun q => ["shared::cluster", "tensor"].contains q)
    "cp.reduce.async.bulk to .shared::cluster, or .tensor (S:21432, S:22656)"
  if ← flag "relaxed" then
    if (← need "scope" scopes) != .sys then refuse "cp.reduce.async.bulk.relaxed at a narrower scope than .sys (S:21600-21602)"
  needs ["global", "shared::cta", "bulk_group"]
  let q := (← getThe Rest).quals
  if let (some o, some t) := (q.find? (["min", "max"].contains ·), q.find? (["f16", "bf16"].contains ·)) then
    refuse s!"cp.reduce.async.bulk.{o}.{t} (S:21531-21545)"
  let (t, _, o) ← atomOp ["f32", "f64", "f16", "bf16"] (fun _ => some false) false
  let d ← mem (.sp .global)
  let s ← mem (.sp .shared)
  let k ← src (.u 32)
  pure (.ins [.cpReduce d s k o (t.width / 8)])

/-- `prefetch.tensormap [a]` (S:19065–19080), generic addressing: `Instr.prefetchMap`. `prefetch{.global,.local}.level
[a]` and `prefetch.global.L2::evict_{last,normal} [a]` (S:19050–19100) bring a cache line nearer, which no value a thread
reads depends on and PTX's memory model does not name, so only the address is read, into a scratch register no line
reads, as every operand is. Not covered: `.L1::32B.valid_addr`, undefined where its byte is not valid (S:19072–19079). -/
def prefetch : Form := do
  if ← flag "tensormap" then return .ins [.prefetchMap (← mem .generic)]
  let w := (← one [("global", Win.sp .global), ("local", .sp .local)]).getD .generic
  let _ ← need "level" [("L1", ()), ("L2", ()), ("L2::evict_last", ()), ("L2::evict_normal", ())]
  let r ← freshReg
  pure (.ins [.alu .mov r [← mem w]])

/-! ## Tensor maps in memory -/

/-- The scope of a tensormap proxy fence (S:27007, S:30262): `.gpu`, the model's (`Exec.ProxyFence`). Refused by name:
the others, which no kernel studied uses. -/
def tmapScope : R Unit := do
  if (← need "scope" scopes) != .gpu then refuse "a tensormap proxy fence at another scope than .gpu (S:27007, S:30262)"

/-- The size operand of a tensormap proxy fence or copy, the one valid value, 128 (S:27070, S:30275). -/
def size128 : R Unit := do
  let some 128 ← natLit? (← next) | throw "a size of 128 expected (S:27070, S:30275)"

/-- `tensormap.replace.tile.f.ss.b1024.type [a], {ord,} v` (S:23116–23379): `Instr.tmapReplace` of `.global_address`,
`.global_dim` or `.global_stride` (`MapField`) of a map in `.global` or `.shared::cta`, `.type` being `.b64` but for
`.global_dim`'s `.b32` (S:23147–23149), and `ord` an immediate in [0..4] (S:23150–23152). Refused by name: the other
fields, which change a map's rank, box or modes, and generic addressing, whose address may lie outside both windows
(S:23373–23377). -/
def tmapReplace : Form := do
  needs ["tile", "b1024"]
  let some w ← one (("global", Win.sp .global) :: ctaShared) | refuse "a generic tensormap.replace (S:23373-23377)"
  let some f ← one [("global_address", none), ("global_dim", some MapField.dim), ("global_stride", some .stride)]
    | refuse "tensormap.replace of a field other than .global_address, .global_dim and .global_stride (S:23127-23130)"
  let t : PTX.Ty := if (f.map (· 0)) == some (.dim 0) then .b 32 else .b 64
  needs [if t == .b 32 then "b32" else "b64"]
  let a ← mem w
  let f ← match f with
    | none => pure .address
    | some g => do
      let some i := (← natLit? (← next)).filter (· ≤ 4) | throw "an ordinal in [0..4] expected (S:23150-23152)"
      pure (g i)
  pure (.ins [.tmapReplace w a f (← src t)])

/-- `tensormap.cp_fenceproxy.global.shared::cta.tensormap::generic.release.scope.sync.aligned [dst], [src], 128`
(S:30249–30290): `Instr.cpFenceProxy`, at the scope `tmapScope` takes. -/
def cpFenceProxy : Form := do
  needs ["global", "shared::cta", "tensormap::generic", "release", "sync", "aligned"]
  tmapScope
  let d ← mem (.sp .global)
  let s ← mem (.sp .shared)
  size128
  pure (.ins [.cpFenceProxy d s])

/-- `fence.proxy.tensormap::generic.release.scope` and `fence.proxy.tensormap::generic.acquire.scope [a], 128`
(S:26995–27106), at the scope `tmapScope` takes: `Fence.tmapRelease` and `Instr.tmapAcquire`, the address generic
(S:27071–27073). -/
def tmapFence : Form := do
  let acq ← need "semantics" [("release", false), ("acquire", true)]
  tmapScope
  if !acq then return .ins [.fence (.tmapRelease none)]
  let a ← mem .generic
  size128
  pure (.ins [.tmapAcquire a])

/-- `cp.async.bulk.prefetch.tensor.Nd.L2.global{.tile} [map, {c, …}]` (S:22804–22832), "a hint to the system to
initiate the asynchronous prefetch of tensor data to the cache" (S:22808): the map's prefetch, `prefetch.tensormap`'s
(`Instr.prefetchMap`; "the generic address of the opaque tensor-map object", S:22833), each coordinate then read into
a scratch register no line reads, so that it is read as every operand is. Not covered: the other load modes, overrides and the eviction priority.

Departure from PTX (looser): D-TPF. The box is no access, nor is the read of the map: PTX treats the prefetch as "a weak
memory operation" (S:22925), so another thread's unordered write to the box would race with it, and an edit of the map
before the prefetch completes (S:22836, S:20645–20647), which the model does not judge. Nor does it ask that the address
hold a map (S:22833), only what `prefetch.tensormap` does (D-PF). PTX: S:22808, S:22833, S:22836, S:22925.
Basis: the prefetch changes no value a thread reads; on the B300 it did not fault on never-mapped
memory, in bounds or out, where a tile load of the same box did, and left no stale value after racing or earlier
prefetches, the calibrations firing (T1641: HW0 cal., ptxas 13.3 and 12.9 and the driver JIT); an edit of the map after
one is untried. -/
def prefetchTensor : Form := do
  let dim ← tensorDim
  needs ["L2", "global"]
  ignore ["tile"]  -- the load mode assumed when absent (S:22870)
  let (m, cs) ← tensorOpd dim
  let r ← freshReg
  pure (.ins (.prefetchMap m :: cs.map fun c => .alu .mov r [c]))

/-! ## Tensor Memory -/

/-- The `.cta_group::k.sync.aligned` qualifiers of `tcgen05.alloc.cta_group::k.sync.aligned.shared::cta.b32 [dst],
nCols`, `tcgen05.dealloc.cta_group::k.sync.aligned.b32 taddr, nCols` and
`tcgen05.relinquish_alloc_permit.cta_group::k.sync.aligned` (S:41435–41439, S:41606–41620), read by `tcAlloc`,
`tcDealloc` and `tcRelinquish`. -/
def ctaGroupSync : R Unit := do
  let _ ← group
  needs ["sync", "aligned"]
def tcAlloc : Form := do
  ctaGroupSync
  if !(← flag "shared::cta") then refuse "a generic tcgen05.alloc destination (S:41435; no form reads one)"
  needs ["b32"]
  let a ← mem (.sp .shared)
  pure (.ins [.alloc a (← src (.b 32))])
def tcDealloc : Form := do
  ctaGroupSync
  needs ["b32"]
  let t ← src (.b 32)
  pure (.ins [.dealloc t (← src (.b 32))])
def tcRelinquish : Form := do ctaGroupSync; pure (.ins [.relinquish])

/-- The `tcgen05.ld` and `st` shapes, each with its registers per repeat (Tables 59, 61, S:41764–41826). -/
def tcShapes : List (String × TcShape × Nat) :=
  [("32x32b", .s32x32b, 1), ("16x64b", .s16x64b, 1), ("16x128b", .s16x128b, 2), ("16x256b", .s16x256b, 4),
   ("16x32bx2", .s16x32bx2, 1)]

/-- The reduction of `tcgen05.ld.red.redOp{.abs}{.NaN}.f32 r, redval, [taddr]` (S:41711–41724, S:41840–41848), "performed
on the data that is loaded across columns in each lane", its result "written into the corresponding thread's 32-bit
destination register operand": `redval` as the pick `min` and `max` make (`pickOf`) of the registers `ds` the thread's
load gives. Those hold their values from the load's step on (`Instr.tcLd`), so `redval` does too, and a use of it needs
no `tcgen05.wait::ld`, as PTX says of a register dependency (S:41398–41400); a write to it before the wait stands, the
open corner `Instr.tcLd` states for the load's other registers. A reading: PTX states no rule here for the sign of a
zero, a subnormal or a NaN without `.NaN`, nor whether a thread's result under `.16x32bx2` covers its own half or both
of its lane's; the B300 gave this function of the thread's own registers in every row (T1881).
Tests: `litmus/tcgen05/ld-red-16x32bx2-reduces-its-own-half`. -/
def tcRed (ds : List Reg) : R (List (Instr Reg)) := do
  let hi ← need "redOp" [("min", false), ("max", true)]
  let (abs, nan) := (← flag "abs", ← flag "NaN")
  pickOf hi nan false abs Float.f32 1 (← dstOf (.bits 32) (← next)) (ds.map .reg)

/-- `tcgen05.ld.sync.aligned.shape.num{.pack::16b}.b32 r, [taddr]{, half}` and
`tcgen05.st.sync.aligned.shape.num{.unpack::16b}.b32 [taddr]{, half}, r` (S:41686–41757, S:41191–41200). The vector has
the size the shape and repeat give, at most 128 registers, and `.16x32bx2`'s half-split offset is an immediate.
`tcgen05.ld.red.….f32` is the load followed by its reduction (`tcRed`), of at least `.x2` (S:41843–41844) and, by its
syntax, of the shapes `.32x32b` and `.16x32bx2` without `.pack::16b` (S:41711–41724); of `.u32` and `.s32`, which no
kernel studied uses, it is refused by name (`SURFACE.md`, Refusals by name). -/
def tcLdSt (isLd : Bool) : Form := do
  needs ["sync", "aligned"]
  let red ← if isLd then flag "red" else pure false
  let (sh, per) ← need "shape" (if red then tcShapes.filter (·.2.1 ∈ [.s32x32b, .s16x32bx2]) else tcShapes)
  let num ← need "repeat" (((List.range 8).drop red.toNat).map fun i => (s!"x{2 ^ i}", 2 ^ i))
  if red then refuseQ (["u32", "s32"].contains ·) "tcgen05.ld.red of an integer type (S:41718-41725)"
  let pk ← if red then pure false else flag (if isLd then "pack::16b" else "unpack::16b")
  needs [if red then "f32" else "b32"]
  let half : R Nat := do
    if sh != .s16x32bx2 then return 0
    let some v ← natLit? (← next) | throw "a half-split offset other than a non-negative immediate"
    pure v
  let n := per * num
  if n > 128 then refuse "ill-formed: a tcgen05.ld/st vector past 128 registers (Tables 59, 61, S:41764-41826)"
  if isLd then
    let xs ← vecOf n (← next)
    let ds ← xs.mapM (dstOf (.bits 32))
    let after ← if red then tcRed ds else pure []
    let (t, k) ← tmem
    pure (.ins (.tcLd sh pk ds t k (← half) :: after))
  else
    let (t, k) ← tmem
    let h ← half
    let xs ← vecOf n (← next)
    pure (.ins [.tcSt sh pk t k h (← xs.mapM (srcOf (.b 32)))])

/-- `tcgen05.wait::ld.sync.aligned`, `tcgen05.wait::st.sync.aligned` (S:42131–42133): `Instr.tcWait`. -/
def tcWait (st : Bool) : Form := do
  needs ["sync", "aligned"]
  pure (.ins [.tcWait st])

/-- `tcgen05.fence::before_thread_sync`, `::after_thread_sync` (S:41255–41265). -/
def tcFence (f : Fence) : Form := pure (.ins [.fence f])

/-- `tcgen05.cp.cta_group::k.shape{.multicast} [taddr], s-desc` (S:42240–42320): `Instr.tcCp`, `.64x128b` with the
`.warpx2::02_13` or `.warpx2::01_23` it requires, `.32x128b` with `.warpx4`, and the other shapes without either
(S:42277–42281). -/
def tcCp : Form := do
  let _ ← group
  -- `.64x128b` is the shape its `.warpx2` names
  let sh ← need "shape" [("128x256b", some CpShape.s128x256b), ("128x128b", some .s128x128b),
    ("4x256b", some .s4x256b), ("64x128b", none), ("32x128b", some .s32x128b)]
  let m ← one [("warpx2::02_13", CpShape.s64x128b0213), ("warpx2::01_23", .s64x128b0123), ("warpx4", .s32x128b)]
  let ill := "ill-formed: .64x128b requires .warpx2, .32x128b .warpx4, and only they take them (S:42277-42281)"
  let sh ← match sh, m with
    | none, some m => if m == .s32x128b then refuse ill else pure m
    | some sh, m => if m == (if sh == .s32x128b then some sh else none) then pure sh else refuse ill
    | none, none => refuse ill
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
  needs ["async", "shared::cta", "mbarrier::complete_tx::bytes"]
  let mc ← flag "multicast::cluster::all"
  needs ["b128"]
  let a ← mem (.sp .shared)
  let mb ← mem (.sp .shared)
  pure (.ins [.tryCancel a mb mc])

def clcQuery : Form := do
  let q ← need "query" [("is_canceled", none), ("get_first_ctaid::x", some (some PTX.Dim3.x)),
    ("get_first_ctaid::y", some (some .y)), ("get_first_ctaid::z", some (some .z)), ("get_first_ctaid", some none)]
  let v4 ← flag "v4"
  let t ← ty ["pred", "b32"]
  needs ["b128"]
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
    let w ← if w matches .sink then pure [] else do pure [Instr.alu (.any 32 0) (← dstOf (.bits 32) w) []]
    pure (.ins ([get (some .x) x, get (some .y) y, get (some .z) z] ++ w))
  | _, _, _, _ => uncovered

/-- `mma.sync.aligned.shape.row.col{.rnd}{.satfinite}.dtype.atype.btype.ctype d, a, b, c` (S:34102–34728):
`Instr.mmaSync`, with the shape's M (16, or 8 for `.m8n8`) and K, A's, B's and D's types, C's
type D's, and `.satfinite`: those some measured path or PTX's integer rule computes (`Numerics.paths`, D15), its
architecture checked at the launch; `.f64` rounds in `.rn`, its default (S:34281–34290) (S:34112–34184). The fragments PTX's figures give (S:33048–33460): r-bit registers, r = 32 or w if wider (`.f64`,
S:32493–32580), A's M·K·w/(32·r), B's K·w/(4·r), and C's and D's M·8/32 elements. A source element may be a literal
(S:5683–5685), C's at C's type (`.f16x2`'s `.b32` for `.f16`), A's and B's at r bits; D's may be the sink `_`
(S:7731–7733). Refused by name: any other shape or type PTX gives (S:34112–34184), `.m8n8k4` at
`.f16`, four MMAs a warp (S:32331–32334), among them, a `.kind`, `.f64` rounding otherwise, and in an `.f32` C a 64-bit
floating-point literal (decimal or `0d`) whose low 32 bits are not its value at `.f32`, as ptxas 12.8 to 13.3 take there
those bits, not the value converted (S:2433–2438), in every form but the FP8 ones, whose C an `FADD` adds converted,
and which the one refusal covers too; so only `0.` is read among the decimal ones. -/
def mmaSync : Form := do
  need "aligned" [("aligned", ())]
  let some (m, k) ← one [("m16n8k8", (16, 8)), ("m16n8k16", (16, 16)), ("m16n8k32", (16, 32)), ("m16n8k64", (16, 64)),
      ("m8n8k16", (8, 16)), ("m8n8k32", (8, 32)), ("m8n8k4", (8, 4))] | refuse "mma.sync of another shape (S:34112-34184)"
  if (← one [("kind::f8f6f4", ()), ("kind::mxf8f6f4", ()), ("kind::mxf4", ()), ("kind::mxf4nvf4", ())]).isSome then
    refuse "mma.sync with a .kind (S:34112-34184)"
  need "A's layout" [("row", ())]
  need "B's layout" [("col", ())]
  let rn ← one [("rn", true), ("rz", false), ("rm", false), ("rp", false)]
  let sat ← flag "satfinite"
  let tys : List (String × Numerics.Elt) := [("f16", Float.f16), ("bf16", Float.bf16), ("tf32", Float.tf32),
    ("f32", Float.f32), ("f64", Float.f64), ("e4m3", Float.e4m3), ("e5m2", Float.e5m2), ("s8", .int true 8), ("u8", .int false 8),
    ("s4", .int true 4), ("u4", .int false 4), ("s32", Numerics.s32)]
  let tyOf : R Numerics.Elt := do
    let some x ← one tys | refuse "mma.sync at another type (S:34112-34184)"
    pure x
  let d ← tyOf
  let a ← tyOf
  let b ← tyOf
  let c ← tyOf
  if a == Float.f64 && rn == some false then refuse "mma.sync .f64 rounding other than .rn (S:34281-34290)"
  if rn.isSome && a != Float.f64 || c != d then uncovered
  if !Numerics.paths.any fun (x, _) => x == .sync a b d m k sat x.arch then
    refuse "mma.sync of a shape and types no path computes (D15, S:34112-34184)"
  let r := max 32 a.bits
  let srcs := fun (n : Nat) (t : PTX.Ty) => do (← vecOf n (← next)).mapM (srcOf t)
  let ds ← (← vecOf (m * d.bits / (4 * r)) (← next)).mapM (dstOf (.bits r))
  let as_ ← srcs (m * k * a.bits / (32 * r)) (.b r)
  let bs ← srcs (k * a.bits / (4 * r)) (.b r)
  let ct : PTX.Ty := match d with | .fl f => if f == Float.f16 then .b 32 else .f f 1 | .int _ w => .s w
  let cs ← (← vecOf (m * d.bits / (4 * r)) (← next)).mapM fun o => do
    let c ← srcOf ct o
    if let (.word s, .imm n, true) := (o, c, d == Float.f32) then
      if !(s.startsWith "0f" || s.startsWith "0F") && (litAt (.f Float.f64 1) s).any (·.toOption.map (· % 2 ^ 32) != some n) then
        refuse s!"{s} in mma.sync's C: ptxas takes a 64-bit literal's low 32 bits there but in the FP8 forms, not its value (S:2433-2438)"
    pure c
  pure (.ins [.mmaSync m k a b d sat ds as_ bs cs])

/-- `ldmatrix.sync.aligned.m8n8.num{.trans}.shared{::cta}.b16 d, [a]` and `stmatrix…` (S:34737–34760,
S:35089–35110), `num` being `.x1`, `.x2` or `.x4` registers, and `stmatrix`'s `.m16n8.num.trans….b8`, whose `.trans`
is mandatory (S:35194–35195; ptxas rejects PTX's example without it, S:35277, T1780). Refused by name: `ldmatrix`'s
other shapes (S:34737–34744) and generic addressing (S:34756–34758, S:35099–35101). -/
def ldst (isLd : Bool) : Form := do
  needs ["sync", "aligned"]
  -- the shape gives the element's bytes
  let some k ← one (("m8n8", 2) :: if isLd then [] else [("m16n8", 1)]) |
    refuse "ldmatrix or stmatrix of another shape (S:34737-34744, S:35089-35091)"
  let n ← need "num" [("x1", 1), ("x2", 2), ("x4", 4)]
  let tr ← flag "trans"
  if k == 1 && !tr then uncovered
  let some w ← one ctaShared |
    refuse "ldmatrix or stmatrix by generic address (S:34756-34758, S:35099-35101)"
  needs [if k == 1 then "b8" else "b16"]
  if isLd then
    let xs ← vecOf n (← next)
    let ds ← xs.mapM (dstOf (.bits 32))
    pure (.ins [.ldmatrix tr ds (← mem w)])
  else
    let a ← mem w
    let xs ← vecOf n (← next)
    pure (.ins [.stmatrix k tr a (← xs.mapM (srcOf (.b 32)))])

end Lachesis.Front
