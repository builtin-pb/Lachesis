import Tools.Runner
import Tests.Alu

/-!
# Tensor copies, decided

Programs on each side of each rule of a tensor copy's bytes (`Tmap.bytes`, `Tmap.rows`, `Env.copies`;
`cp.async.bulk.tensor`'s `.tile`, `.tile::gather4` and `.im2col` modes, S:22215–22524) and of `prefetch.tensormap` (`Instr.prefetchMap`), decided through the checker as
`Async.lean`'s are (`Runner.summary`). Each map is the launch's (a litmus `tensormap` line, `Env.tmap`); each program
cites its record.

* **Swizzle** (T1187, T535): a 128-byte-swizzled row loaded at tile + 128 (phase 1) puts chunk 0 at tile + 144 and
  chunk 1 at tile + 128 (`swizzle_absolute`); a swizzle relative to the copy's origin fails `swizzle_not_origin`. A
  64-byte swizzle's phase is the address over 128 modulo 4 (S:5474–5517, T533): at tile + 640 chunk 0 lands at
  tile + 656 (`swizzle_64_phase`); a reading of every span as 128 bytes' phase, or of none, fails it, and no swizzle
  fails `swizzle_64_not_unswizzled`.
* **Pitch** (T542, T928): a 16-byte row under 128-byte swizzle is padded to the span, row 1 at (tile + 128) ^ 16, the
  gap untouched and the barrier credited the box's 32 bytes (`pitch_pads_rows`); dense rows fail `pitch_not_dense`, a
  credit of the padded span hangs `pitch_pads_rows`.
* **Step** (T1174): an outer step of 2 samples rows 0 and 2, packed, credited ⌈box/step⌉ rows (`step_samples`); a
  reading that ignores the step fails `step_not_ignored`, one that credits the whole box hangs `step_samples`; over a box
  of 3 the ceiling samples two rows (`step_ceil`), where a floor's one row hangs the barrier.
* **Fill** (T1186, T1434): a load crossing the upper bound writes zeros past it (`fill_zeros`); one reading the bytes
  past the bound fails `fill_not_read`.
* **Bounds** (T1434, T1720, T1721): a store drops its out-of-bounds elements where its row ends on 16 bytes
  (`clip_drops`, `clip_not_written`; `clip_at_16`, where a unit of 32 bytes faults); across an end at 24 bytes it has no
  step (D-TE, `clip_off_16_undefined`; a reading that drops the elements there, swizzled or not, or takes the
  coordinate of 4-bit elements for whole bytes, makes a program clean), and inside that row or wholly past it a store
  keeps its step (`clip_off_16_uncrossed`; a reading that refuses the map faults); a store at a
  negative coordinate faults (S:22046–22049), at −4 a 16-byte aligned box wholly out of bounds
  (`store_negative_undefined`), and a
  tile's shared side must be 128-byte aligned (T533:
  `shared_16_undefined`); a reading without either premise makes the program clean.
* **Credits** (T932, T1174): a wholly out-of-bounds load is credited its whole box and zero-fills it
  (`credit_whole_box`); crediting only in-bounds bytes hangs it.
* **Atoms** (S:5350–5473, Table 14): under the 128-byte span with 32-byte atoms a row loaded at tile + 128 swaps 32-byte
  halves, chunk 2 at tile + 128 (`atom_32_phase`; a 16-byte atom's chunk 1 fails `atom_32_not_16`, no swizzle's chunk 0
  too). A copy through a map of 64-byte atoms has no step (D-TF: the B300 faulted, F-tensormaps-2; `atom_64_undefined`).
* **What a map is** (`Tmap.Ok`): a 96-byte swizzle, which `Tmap.Ok` leaves out, is refused by name (S:5155–5197,
  `tensor_copy_forms_refused`); a traversal step of 0 (S:4506–4508, `step_0_undefined`), a swizzled row longer than the span (T542,
  `row_past_span_undefined`), a step on axis 0 (S:4510–4512, `axis0_step_undefined`), an outer stride not a multiple
  of 16 bytes (`stride_20_undefined`), axes that overlap, one store writing a byte twice (`overlap_undefined`), and a
  tensor PTX does not guarantee 16-byte aligned, by its declared alignment and whatever address the layout gave it
  (`Env.copies`, `base_align_4_undefined`), have no copy; a reading that drops one makes its program clean. Axes nest
  in any order (`permuted_axes`, samples still in axis order: `permuted_not_sorted`), and a unit axis may sit at any
  stride (`unit_axis_any_stride`), as FlashAttention-4's one-CTA causal kernel and CUTLASS's Blackwell FMHA, among the
  kernels studied, do: nesting in axis order over every axis rejects it; over the axes of more than one element only
  `permuted_axes` separates it. A unit axis's stride may be 0 (`unit_axis_stride_0`), as CUTLASS gives a batch of one,
  where a reading that asks every stride to be positive leaves the copy undefined; an axis of two elements at stride 0
  has no copy (`stride_0_undefined`), where a reading that allows 0 on any axis makes its program clean; axis 0's
  stride, the element's size, stays positive at one element (`axis0_stride_0_undefined`, below).
* **Gather4** (S:4539–4567, S:22318–22324; T1683): `.tile::gather4` loads four one-row boxes as the tile rule's rows,
  one pitch apart, swizzled at their absolute addresses, a row past the tensor zero-filled, a repeated row loaded
  twice, credited whole (`gather4_rows`, against unpadded rows, rows in ascending `y` and a swizzle relative to the
  destination); a box of two rows has no step.
* **Im2col** (S:4572–4760, S:22406–22440; T1683): an `.im2col` load's column (`Tmap.column`) walks its base positions
  `W` fastest, a coordinate past `S − 1 + upper` back at the lower corner and carrying its stride on, past `H` into the
  next image, each pixel read at its base plus the offsets, outside the image a zero, its rows one pitch apart and
  swizzled at their addresses, credited whole (`im2col_column`, against the offsets ignored, the corners read `H` first,
  a wrap to the start, a column kept in its image and the upper corner one position further); a base outside the
  bounding box has no step. An `.im2col_no_offs` store writes the same walk (`im2col_store`, a column that does not wrap
  refuted), and one whose map's box leaves the image has no step (D-TF).
* **Packed elements** (S:4410–4417; T1720): through a `.b4x16` map the coordinate, the tensor's size and the box count
  4-bit elements, two to a byte (`b4_elements`, `b4_tile`, `b4_store`; a reading that counts any of them in bytes
  fails), and the other axes count as in any map (row 1 in `b4_tile`, one row left in `b4_edit_dim`; a reading that
  halves every coordinate or every edited size fails). A box that starts off 16 bytes has no step, on a whole byte or
  not; a size `tensormap.replace` ends inside a byte leaves no map (`b4_edit_odd_no_map`); a map's `pack` is the fewest
  elements that fill whole bytes (`pack_fewest`); the 6-bit types and a part of a byte are not read (`b4_not_covered`).
* **Padded elements** (S:4419–4426; T1720, T1761; D-P64): `.b4x16_p64` pads each 8 bytes to 16 in shared memory
  (`b4_pad_tile`), and PTX's restrictions on the type (S:21951–21988, S:22006–22010), each broken alone, give no copy
  (`b4_pad_restricted`, the tensor's alignment in `b4_pad_align`), nor does a store (`b4_pad_store`).
* **What a map suits** (`Tmap.bytes`' guard): a box at an address not 16-byte aligned (S:4488–4489,
  `box_unaligned_undefined`) and a coordinate count other than the map's rank (`rank_mismatch_undefined`) have no
  step; a reading that drops one makes its program clean.
* **A map's bytes** are the host's encoding, 128 of them (S:5522–5526): a map declared on a smaller parameter is not
  covered (`map_param_small_not_covered`); a litmus launch writes its encoding there (`Front.mapBits`), so reading
  them is clean (`map_bytes_encoded`), where the reading before tensor maps in memory, leftover contents (D-LO), faults;
  a parameter's bytes past the map's 128 keep the declaration's (`map_tail_declared`), where a reading that makes the
  whole parameter leftover faults.
* **A map edited in memory** (`edited`): published by `tensormap.cp_fenceproxy` and acquired, or edited in `.global`
  and crossed by the tensormap proxy's release and acquire fences, a copy loads the edited tensor and never the old;
  without the acquire, the release or the acquire of this map, with `fence.proxy.async` in their place, or with
  another map's `cp_fenceproxy` as the release, the edit and the copy's map read race; an edit the warp has not
  synced races the copy (`twoLanes`); an edit after the copy leaves the copy its map once the copy's completion, or a bulk
  group's wait, reports its map read, and races it before (`reused`); a copy of half a map is undefined;
  `global_dim` and
  `global_stride` edit their axes (T715) and an ordinal past the rank changes nothing (T1583). The edits' other fields
  and the fences' other scopes than `.gpu` are refused by name (`tensormap_forms_refused`). The acquire fence's range lies in
  `.global` at any alignment (`tensormap_acquire_any_alignment`), and a store cannot supply the map that places it
  (`self_map_thin_air`).
* **Forms refused by name** (`tensor_copy_forms_refused`, `map_outside_global_refused`):
  `.override::global_address` (S:22101–22165), `im2col::w` and `im2col_no_offs::w` (S:4758–4812), `.tile::scatter4`
  (S:4539–4567), a declared map with
  OOB-NaN fill (S:4529–4533), and a declared map over a variable outside `.global` (S:4382–4383, S:22224–22274,
  S:22305–22306; T1434).
* **`.L2::cache_hint`** (S:22481–22486; D-POL, T971): a tensor load or store runs as its unhinted twin with a policy of
  `cachePolicies`, and has no step with an all-ones one (`tensor_cache_hint`).
* **Prefetch** (T973, T976): `prefetch.tensormap` of 128 bytes of a parameter orders nothing and completes, with a map
  there (`prefetch_map`) or none (`prefetch_param`); of any other address it has no step (D-PF, `prefetch_undefined`),
  where a plain prefetch never does: it reads only its address, racing with no store and completing at an address naming
  no byte (`prefetch_plain`).
* **Same-CTA mbarrier under `.cta_group::1`** (S:22388–22393, `Env.ctaWin`): a tile load's `mb` lies in the
  destination's CTA, multicast included (`peer_dst_own_mbar_undefined`, `peer_dst_rank1_peer_mbar_rank2_undefined`,
  `multicast_own_dst_peer_mbar_undefined`), while a peer destination on that peer's mbarrier (`peer_dst_peer_mbar_clean`),
  an own-CTA load on an own-rank `mapa` mbarrier (`own_cta_cluster_mapa_own_rank_clean`), and a 1D non-tensor bulk copy
  (`peer_dst_own_mbar_bulk_bytes_clean`, S:21092–21330) step cleanly.
-/

namespace Lachesis.TmapTests

open Runner

def swizzle : String :=
  "name 128-byte swizzle by absolute shared address\nstatus HW+ T1187 T535 (hardware/index/tensor-maps.md:11, tcgen05-descriptors.md:11-12)\nexpect allowed\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[8] = {0x11111111, 0, 0, 0, 0x22222222, 0, 0, 0};\ndecl .global .u32 a;\ndecl .global .u32 b;\ntensormap m = g .f16 dims {16, 1} strides {32} box {16, 1} steps {1, 1} swizzle 128\nlocal .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 32;\n  cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile+128], [%rd2, {0, 0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile+128];\n  ld.shared.u32 %r2, [tile+144];\n  st.global.u32 [a], %r1;\n  st.global.u32 [b], %r2;\nfinal a = 0x22222222\nfinal b = 0x11111111\n"

def swizzleOrigin : String :=
  "name 128-byte swizzle by absolute shared address\nstatus HW+ T1187 T535 (hardware/index/tensor-maps.md:11, tcgen05-descriptors.md:11-12)\nexpect forbidden\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[8] = {0x11111111, 0, 0, 0, 0x22222222, 0, 0, 0};\ndecl .global .u32 a;\ndecl .global .u32 b;\ntensormap m = g .f16 dims {16, 1} strides {32} box {16, 1} steps {1, 1} swizzle 128\nlocal .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 32;\n  cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile+128], [%rd2, {0, 0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile+128];\n  ld.shared.u32 %r2, [tile+144];\n  st.global.u32 [a], %r1;\n  st.global.u32 [b], %r2;\nfinal a = 0x11111111\nfinal b = 0x22222222\n"

def pitch : String :=
  "name a short row padded to the swizzle span, the gap untouched, credited the box\nstatus HW+ T542 T928 (hardware/index/tcgen05-descriptors.md:15-16)\nexpect allowed\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[8] = {0x11111111, 0x11111111, 0x11111111, 0x11111111, 0x22222222, 0x22222222, 0x22222222, 0x22222222};\ndecl .global .u32 a;\ndecl .global .u32 b;\ntensormap m = g .f16 dims {8, 2} strides {16} box {8, 2} steps {1, 1} swizzle 128\nlocal .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  st.shared.u32 [tile+16], 7;\n  fence.proxy.async.shared::cta;\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 32;\n  cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], [%rd2, {0, 0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile+16];\n  ld.shared.u32 %r2, [tile+144];\n  st.global.u32 [a], %r1;\n  st.global.u32 [b], %r2;\nfinal a = 7\nfinal b = 0x22222222\n"

def pitchDense : String :=
  "name a short row padded to the swizzle span, the gap untouched, credited the box\nstatus HW+ T542 T928 (hardware/index/tcgen05-descriptors.md:15-16)\nexpect forbidden\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[8] = {0x11111111, 0x11111111, 0x11111111, 0x11111111, 0x22222222, 0x22222222, 0x22222222, 0x22222222};\ndecl .global .u32 a;\ndecl .global .u32 b;\ntensormap m = g .f16 dims {8, 2} strides {16} box {8, 2} steps {1, 1} swizzle 128\nlocal .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  st.shared.u32 [tile+16], 7;\n  fence.proxy.async.shared::cta;\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 32;\n  cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], [%rd2, {0, 0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile+16];\n  ld.shared.u32 %r2, [tile+144];\n  st.global.u32 [a], %r1;\n  st.global.u32 [b], %r2;\nfinal a = 0x22222222\nfinal b = 0x22222222\n"

def step : String :=
  "name an outer traversal step samples every other row, packed, credited ceil(box/step) rows\nstatus HW+ T1174 (hardware/index/tensor-maps.md:10)\nexpect allowed\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[16] = {1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4};\ndecl .global .u32 a;\ntensormap m = g .u32 dims {4, 4} strides {16} box {4, 4} steps {1, 2} swizzle none\nlocal .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 32;\n  cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], [%rd2, {0, 0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile+16];\n  st.global.u32 [a], %r1;\nfinal a = 3\n"

def stepIgnored : String :=
  "name an outer traversal step samples every other row, packed, credited ceil(box/step) rows\nstatus HW+ T1174 (hardware/index/tensor-maps.md:10)\nexpect forbidden\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[16] = {1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4};\ndecl .global .u32 a;\ntensormap m = g .u32 dims {4, 4} strides {16} box {4, 4} steps {1, 2} swizzle none\nlocal .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 32;\n  cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], [%rd2, {0, 0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile+16];\n  st.global.u32 [a], %r1;\nfinal a = 2\n"

def fill : String :=
  "name a load past the upper bound fills zeros\nstatus HW+ T1186 T1434 (hardware/index/tensor-maps.md:11, :12)\nexpect allowed\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[8] = {10, 20, 30, 40, 50, 60, 99, 99};\ndecl .global .u32 a;\ntensormap m = g .u32 dims {6} strides {} box {4} steps {1} swizzle none\nlocal .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  st.shared.v4.u32 [tile], {77, 77, 77, 77};\n  fence.proxy.async.shared::cta;\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n  cp.async.bulk.tensor.1d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], [%rd2, {4}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile+8];\n  st.global.u32 [a], %r1;\nfinal a = 0\n"

def fillRead : String :=
  "name a load past the upper bound fills zeros\nstatus HW+ T1186 T1434 (hardware/index/tensor-maps.md:11, :12)\nexpect forbidden\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[8] = {10, 20, 30, 40, 50, 60, 99, 99};\ndecl .global .u32 a;\ntensormap m = g .u32 dims {6} strides {} box {4} steps {1} swizzle none\nlocal .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  st.shared.v4.u32 [tile], {77, 77, 77, 77};\n  fence.proxy.async.shared::cta;\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n  cp.async.bulk.tensor.1d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], [%rd2, {4}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile+8];\n  st.global.u32 [a], %r1;\nfinal a = 99\n"

/-- A store of a box of `box` words at word `x` of a tensor of `n` words, the first of `out`'s twelve. -/
def clip (n box x : Nat) (finals : List (Nat × Nat)) : String :=
  "name a store near its tensor's edge\nstatus HW+ T1434 T1720 T1721 (hardware/index/tensor-maps.md:12, :28)\nexpect allowed\n" ++
  "decl .param .align 64 .b8 m[128];\n" ++
  "decl .global .align 128 .u32 out[12] = {88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88};\n" ++
  s!"tensormap m = out .u32 dims \{{n}} strides \{} box \{{box}} steps \{1} swizzle none\n" ++
  "local .shared .align 128 .u32 s[8];\nthread 0 0\n  st.shared.v4.u32 [s], {1, 2, 3, 4};\n  st.shared.v4.u32 [s+16], {5, 6, 7, 8};\n" ++
  "  fence.proxy.async.shared::cta;\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n" ++
  s!"  cp.async.bulk.tensor.1d.global.shared::cta.tile.bulk_group [%rd2, \{{x}}], [s];\n" ++
  "  cp.async.bulk.commit_group;\n  cp.async.bulk.wait_group 0;\n" ++
  String.join (finals.map fun (o, v) => s!"final out+{o} = {v}\n")

def creditOob : String :=
  "name a wholly out-of-bounds load is credited its whole box\nstatus HW+ T932 T1174 (hardware/index/tensor-maps.md:10)\nexpect allowed\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[8] = {10, 20, 30, 40, 50, 60, 99, 99};\ndecl .global .u32 a;\ntensormap m = g .u32 dims {6} strides {} box {4} steps {1} swizzle none\nlocal .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n  cp.async.bulk.tensor.1d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], [%rd2, {8}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile];\n  st.global.u32 [a], %r1;\nfinal a = 0\n"

def storeNegative : String :=
  "name a store at a negative coordinate, its box 16-byte aligned, faults\nstatus PTX S:22046-22049; HW+ T1434 (hardware/index/tensor-maps.md:14)\nexpect bad\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 out[8] = {88, 88, 88, 88, 88, 88, 88, 88};\ntensormap m = out .u32 dims {6} strides {} box {4} steps {1} swizzle none\nlocal .shared .align 128 .u32 s[4];\nthread 0 0\n  st.shared.v4.u32 [s], {1, 2, 3, 4};\n  fence.proxy.async.shared::cta;\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  cp.async.bulk.tensor.1d.global.shared::cta.tile.bulk_group [%rd2, {-4}], [s];\n  cp.async.bulk.commit_group;\n  cp.async.bulk.wait_group 0;\n"

def shared16 : String :=
  "name the shared side 16-aligned, not 128\nstatus HW+ T533 (hardware/index/tcgen05-descriptors.md:11)\nexpect bad\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[8] = {10, 20, 30, 40, 50, 60, 99, 99};\ndecl .global .u32 a;\ntensormap m = g .u32 dims {6} strides {} box {4} steps {1} swizzle none\nlocal .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n  cp.async.bulk.tensor.1d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile+16], [%rd2, {0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n"

def prefetch : String :=
  "name prefetch.tensormap of a map\nstatus HW0 T976 (hardware/index/tensor-maps.md:21)\nexpect allowed\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[4];\ntensormap m = g .u32 dims {4} strides {} box {4} steps {1} swizzle none\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  prefetch.tensormap [%rd2];\n"

/-- A parameter of `size` bytes with no map in it, its generic address computed by `addr`, prefetched. -/
def prefetchParam (size : Nat) (addr : String) : String :=
  "name prefetch.tensormap of a parameter that holds no map, as CUTLASS's epilogue does where there is no C\nstatus PTX\n" ++
    s!"expect allowed\ndecl .param .align 64 .b8 nomap[{size}];\ndecl .global .u32 out;\nthread 0 0\n{addr}" ++
    "  prefetch.tensormap [%rd2];\n  st.global.u32 [out], 1;\nfinal out = 1\n"

def prefetchNoMap : String :=
  "name prefetch.tensormap of an address with no map faults\nstatus HW+ T973 (hardware/index/accesses.md)\nexpect bad\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[4];\ntensormap m = g .u32 dims {4} strides {} box {4} steps {1} swizzle none\nthread 0 0\n  mov.u64 %rd1, g;\n  cvta.global.u64 %rd2, %rd1;\n  prefetch.tensormap [%rd2];\n"

def swizzle64 : String :=
  "name 64-byte swizzle by absolute shared address, its phase (address / 128) mod 4\nstatus PTX S:5474-5517; HW+ T533 (hardware/index/tcgen05-descriptors.md:11)\nexpect allowed\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[16] = {0x11111111, 0, 0, 0, 0x22222222, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};\ndecl .global .u32 a;\ndecl .global .u32 b;\ntensormap m = g .u32 dims {16, 1} strides {64} box {16, 1} steps {1, 1} swizzle 64\nlocal .shared .align 1024 .b8 tile[1024];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 64;\n  cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile+640], [%rd2, {0, 0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile+656];\n  ld.shared.u32 %r2, [tile+640];\n  st.global.u32 [a], %r1;\n  st.global.u32 [b], %r2;\nfinal a = 0x11111111\nfinal b = 0x22222222\n"

def swizzle64None : String :=
  "name 64-byte swizzle by absolute shared address, its phase (address / 128) mod 4\nstatus PTX S:5474-5517; HW+ T533 (hardware/index/tcgen05-descriptors.md:11)\nexpect forbidden\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[16] = {0x11111111, 0, 0, 0, 0x22222222, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};\ndecl .global .u32 a;\ndecl .global .u32 b;\ntensormap m = g .u32 dims {16, 1} strides {64} box {16, 1} steps {1, 1} swizzle 64\nlocal .shared .align 1024 .b8 tile[1024];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 64;\n  cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile+640], [%rd2, {0, 0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile+656];\n  ld.shared.u32 %r2, [tile+640];\n  st.global.u32 [a], %r1;\n  st.global.u32 [b], %r2;\nfinal a = 0x22222222\nfinal b = 0x11111111\n"

def boxUnaligned : String :=
  "name a box at an address not 16-byte aligned\nstatus PTX S:4488-4489\nexpect bad\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[16];\ntensormap m = g .u32 dims {16} strides {} box {4} steps {1} swizzle none\nlocal .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n  cp.async.bulk.tensor.1d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], [%rd2, {1}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n"

def rowPastSpan : String :=
  "name a swizzled box row longer than the span\nstatus T542 (hardware/index/tcgen05-descriptors.md:15)\nexpect bad\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[16];\ntensormap m = g .u32 dims {16} strides {} box {16} steps {1} swizzle 32\nlocal .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 64;\n  cp.async.bulk.tensor.1d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], [%rd2, {0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n"

def axis0Step : String :=
  "name a traversal step on axis 0\nstatus PTX S:4510-4512\nexpect bad\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[16];\ntensormap m = g .u32 dims {16} strides {} box {8} steps {2} swizzle none\nlocal .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n  cp.async.bulk.tensor.1d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], [%rd2, {0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n"

def rankMismatch : String :=
  "name a 1D copy of a 2D map\nstatus PTX S:22305-22308\nexpect bad\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[16];\ntensormap m = g .u32 dims {4, 4} strides {16} box {4, 1} steps {1, 1} swizzle none\nlocal .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n  cp.async.bulk.tensor.1d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], [%rd2, {0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n"

def mapBytes : String :=
  "name a map's bytes, the litmus launch's encoding\nstatus PTX S:5520-5526\nexpect allowed\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[4];\ntensormap m = g .u32 dims {4} strides {} box {4} steps {1} swizzle none\nthread 0 0\n  ld.param.u32 %r1, [m];\n"

def span96 : String :=
  "name a 96-byte swizzle, which Tmap does not express\nstatus PTX S:5350-5473, S:5485-5487\nexpect bad\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[16];\ntensormap m = g .u32 dims {16} strides {} box {8} steps {1} swizzle 96\nlocal .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 32;\n  cp.async.bulk.tensor.1d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], [%rd2, {0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n"

def step0 : String :=
  "name a traversal step of 0\nstatus PTX S:4506-4508\nexpect bad\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[16];\ntensormap m = g .u32 dims {4, 4} strides {16} box {4, 2} steps {1, 0} swizzle none\nlocal .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 32;\n  cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], [%rd2, {0, 0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n"

def mapSmall : String :=
  "name a map declared on a parameter smaller than its 128 bytes\nstatus PTX S:5520-5522\nexpect bad\ndecl .param .align 64 .b8 m[1];\ndecl .global .align 128 .u32 g[4];\ntensormap m = g .u32 dims {4} strides {} box {4} steps {1} swizzle none\nlocal .shared .align 128 .b8 tile[16];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n  cp.async.bulk.tensor.1d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], [%rd2, {0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n"

def atom32 : String :=
  "name 128-byte swizzle with 32-byte atoms, its phase (address / 128) mod 4 in 32-byte steps\nstatus PTX S:5353-5400, S:5439-5473 (Table 14); K:c70-blackwell-gemm's epilogue maps (hardware/tests/minitwins/twin-specs.json, 128B_atom32B)\nexpect allowed\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[16] = {1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0};\ndecl .global .u32 a;\ntensormap m = g .f16 dims {32, 1} strides {64} box {32, 1} steps {1, 1} swizzle 128 atom 32\nlocal .shared .align 1024 .b8 tile[512];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 64;\n  cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile+128], [%rd2, {0, 0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile+128];\n  st.global.u32 [a], %r1;\nfinal a = 3\n"

def atom32As16 : String :=
  "name 128-byte swizzle with 32-byte atoms, its phase (address / 128) mod 4 in 32-byte steps\nstatus PTX S:5353-5400, S:5439-5473 (Table 14); K:c70-blackwell-gemm's epilogue maps (hardware/tests/minitwins/twin-specs.json, 128B_atom32B)\nexpect forbidden\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[16] = {1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0};\ndecl .global .u32 a;\ntensormap m = g .f16 dims {32, 1} strides {64} box {32, 1} steps {1, 1} swizzle 128 atom 32\nlocal .shared .align 1024 .b8 tile[512];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 64;\n  cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile+128], [%rd2, {0, 0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile+128];\n  st.global.u32 [a], %r1;\nfinal a = 2\n"

def atom64 : String :=
  "name a 128-byte swizzle with 64-byte atoms faults\nstatus HW F-tensormaps-2 (hardware/ledger/decided.md: faults, B; T172); PTX S:5414-5473 lists the atom\nexpect bad\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[16] = {1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0};\ndecl .global .u32 a;\ntensormap m = g .f16 dims {32, 1} strides {64} box {32, 1} steps {1, 1} swizzle 128 atom 64\nlocal .shared .align 1024 .b8 tile[512];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 64;\n  cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile+128], [%rd2, {0, 0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile+192];\n  st.global.u32 [a], %r1;\n"

def stride20 : String :=
  "name an outer stride not a multiple of 16 bytes\nstatus the host's API (cuTensorMapEncodeTiled: globalStrides multiples of 16)\nexpect bad\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[16];\ntensormap m = g .u32 dims {4, 2} strides {20} box {4, 2} steps {1, 1} swizzle none\nlocal .shared .align 1024 .b8 tile[512];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 32;\n  cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile+0], [%rd2, {0, 0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n"

def permuted : String :=
  "name axes need not nest in their order: axis 2 inside axis 1, axis 1 fastest in shared memory\nstatus PTX S:4390-4404 (axes in order in shared memory), S:4402-4404 (a stride an axis's extent and padding, read order-free)\nexpect allowed\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[16] = {1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0};\ndecl .global .u32 a;\ntensormap m = g .u32 dims {4, 2, 2} strides {32, 16} box {4, 2, 2} steps {1, 1, 1} swizzle none\nlocal .shared .align 1024 .b8 tile[512];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 64;\n  cp.async.bulk.tensor.3d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile+0], [%rd2, {0, 0, 0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile+16];\n  st.global.u32 [a], %r1;\nfinal a = 3\n"

def permutedSorted : String :=
  "name axes need not nest in their order: axis 2 inside axis 1, axis 1 fastest in shared memory\nstatus PTX S:4390-4404 (axes in order in shared memory), S:4402-4404 (a stride an axis's extent and padding, read order-free)\nexpect forbidden\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[16] = {1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0};\ndecl .global .u32 a;\ntensormap m = g .u32 dims {4, 2, 2} strides {32, 16} box {4, 2, 2} steps {1, 1, 1} swizzle none\nlocal .shared .align 1024 .b8 tile[512];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 64;\n  cp.async.bulk.tensor.3d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile+0], [%rd2, {0, 0, 0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile+16];\n  st.global.u32 [a], %r1;\nfinal a = 2\n"

def unitAxis : String :=
  "name a unit axis at any stride: no two elements share an address\nstatus K:fa4-clc-causal (dims {128, 128, 1, 1} strides {256, 256, 32768}, hardware/tests/minitwins/twin-specs.json)\nexpect allowed\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[16] = {1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0};\ndecl .global .u32 a;\ntensormap m = g .u32 dims {4, 2, 1} strides {16, 16} box {4, 2, 1} steps {1, 1, 1} swizzle none\nlocal .shared .align 1024 .b8 tile[512];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 32;\n  cp.async.bulk.tensor.3d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile+0], [%rd2, {0, 0, 0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile+16];\n  st.global.u32 [a], %r1;\nfinal a = 2\n"

def unitAxis0 : String :=
  "name a unit axis at stride 0: its index is 0 alone, so its stride moves no element\nstatus the host's API (cuTensorMapEncodeTiled: globalStrides multiples of 16, 0 among them); CUTLASS 4.7.1 make_cute_packed_stride (packed_stride.hpp:84-89: a batch of one at stride 0, vLLM's FP8 GEMM)\nexpect allowed\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[16] = {1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0};\ndecl .global .u32 a;\ntensormap m = g .u32 dims {4, 2, 1} strides {16, 0} box {4, 2, 1} steps {1, 1, 1} swizzle none\nlocal .shared .align 1024 .b8 tile[512];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 32;\n  cp.async.bulk.tensor.3d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile+0], [%rd2, {0, 0, 0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile+16];\n  st.global.u32 [a], %r1;\nfinal a = 2\n"

def stride0 : String :=
  "name an axis of two elements at stride 0: one store writes a byte twice\nstatus PTX S:4402-4404 (a stride an axis's extent and padding: no two elements share a byte)\nexpect bad\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 out[16];\ntensormap m = out .u32 dims {4, 2} strides {0} box {4, 2} steps {1, 1} swizzle none\nlocal .shared .align 128 .u32 s[8];\nthread 0 0\n  st.shared.v4.u32 [s], {1, 1, 1, 1};\n  st.shared.v4.u32 [s+16], {2, 2, 2, 2};\n  fence.proxy.async.shared::cta;\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  cp.async.bulk.tensor.2d.global.shared::cta.tile.bulk_group [%rd2, {0, 0}], [s];\n  cp.async.bulk.commit_group;\n  cp.async.bulk.wait_group 0;\n"

def base4 : String :=
  "name a tensor whose declared alignment is 4: its first element is not 16-byte aligned\nstatus PTX S:4262-4270, S:4488-4489; the host's API (globalAddress 16-byte aligned)\nexpect bad\ndecl .param .align 64 .b8 m[128];\ndecl .global .u32 g[4] = {10, 20, 30, 40};\ntensormap m = g .u32 dims {4} strides {} box {4} steps {1} swizzle none\nlocal .shared .align 1024 .b8 tile[512];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n  cp.async.bulk.tensor.1d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile+0], [%rd2, {0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n"

def overlap : String :=
  "name axes that overlap: one store writes a byte twice\nstatus PTX S:4402-4404 (a stride an axis's extent and padding: no two elements share a byte)\nexpect bad\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 out[16];\ntensormap m = out .u32 dims {8, 2} strides {16} box {8, 2} steps {1, 1} swizzle none\nlocal .shared .align 128 .u32 s[16];\nthread 0 0\n  st.shared.v4.u32 [s], {1, 1, 1, 1};\n  st.shared.v4.u32 [s+16], {1, 1, 1, 1};\n  st.shared.v4.u32 [s+32], {2, 2, 2, 2};\n  st.shared.v4.u32 [s+48], {2, 2, 2, 2};\n  fence.proxy.async.shared::cta;\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  cp.async.bulk.tensor.2d.global.shared::cta.tile.bulk_group [%rd2, {0, 0}], [s];\n  cp.async.bulk.commit_group;\n  cp.async.bulk.wait_group 0;\n"

def stepCeil : String :=
  "name an outer step of 2 over a box of 3 samples ceil(3/2) = 2 rows\nstatus HW+ T1174 (hardware/index/tensor-maps.md:10)\nexpect allowed\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[16] = {1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4};\ndecl .global .u32 a;\ntensormap m = g .u32 dims {4, 4} strides {16} box {4, 3} steps {1, 2} swizzle none\nlocal .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 32;\n  cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], [%rd2, {0, 0}], [bar];\n  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile+16];\n  st.global.u32 [a], %r1;\nfinal a = 3\n"

def overrideAddress : String :=
  "name override-address\nrecords PTX S:4529–4533, S:22215–22653, S:23131–23157\nstatus PTX\nexpect bad\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 16 .u32 g[4];\ntensormap m = g .u32 dims {4} strides {} box {4} steps {1} swizzle none\nlocal .shared .align 128 .u32 buf[4];\nlocal .shared .align 8 .b64 mb;\nlocal .reg .b16 %rs<4>;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [mb], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [mb], 16;\n  mov.u32 %r3, 0;\n  mov.u64 %rd3, 0;\n  mov.b16 %rs1, 0;\n  cp.async.bulk.tensor.1d.shared::cta.global.mbarrier::complete_tx::bytes.override::global_address [buf], [%rd2, %rd3, {0}], [mb];\n"

def im2colW : String :=
  "name im2col-w\nrecords PTX S:4529–4533, S:22215–22653, S:23131–23157\nstatus PTX\nexpect bad\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 16 .u32 g[4];\ntensormap m = g .u32 dims {4} strides {} box {4} steps {1} swizzle none\nlocal .shared .align 128 .u32 buf[4];\nlocal .shared .align 8 .b64 mb;\nlocal .reg .b16 %rs<4>;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [mb], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [mb], 16;\n  mov.u32 %r3, 0;\n  mov.u64 %rd3, 0;\n  mov.b16 %rs1, 0;\n  cp.async.bulk.tensor.3d.shared::cta.global.im2col::w.mbarrier::complete_tx::bytes [buf], [%rd2, {0, 0, 0}], [mb], {%rs1, %rs1};\n"

def im2colNoOffsW : String :=
  "name im2col-no-offs-w\nrecords PTX S:4529–4533, S:22215–22653, S:23131–23157\nstatus PTX\nexpect bad\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 16 .u32 g[4];\ntensormap m = g .u32 dims {4} strides {} box {4} steps {1} swizzle none\nlocal .shared .align 128 .u32 buf[4];\nlocal .shared .align 8 .b64 mb;\nlocal .reg .b16 %rs<4>;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [mb], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [mb], 16;\n  mov.u32 %r3, 0;\n  mov.u64 %rd3, 0;\n  mov.b16 %rs1, 0;\n  cp.async.bulk.tensor.3d.global.shared::cta.im2col_no_offs::w.bulk_group [%rd2, {0, 0, 0}], [buf];\n"

def nanFill : String :=
  "name nan-map\nrecords PTX S:4529–4533, S:22215–22653, S:23131–23157\nstatus PTX\nexpect bad\ndecl .param .align 64 .b8 m[128];\ndecl .global .align 16 .u32 g[4];\ntensormap m = g .f32 dims {4} strides {} box {4} steps {1} swizzle none fill nan\nlocal .shared .align 128 .u32 buf[4];\nlocal .shared .align 8 .b64 mb;\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [mb], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [mb], 16;\n  cp.async.bulk.tensor.1d.shared::cta.global.tile.mbarrier::complete_tx::bytes [buf], [%rd2, {0}], [mb];\n  LW:\n  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mb], 0;\n  @!%p1 bra LW;\n"

def mapTail : String :=
  "name A parameter field following a 128-byte map remains an ordinary parameter\nrecords PTX S:3101–3118, S:5522–5526\nstatus PTX\nnote The 32-bit field at offset 128 is supplied as zero under the litmus launch's parameter convention. It lies beyond the 128 map bytes.\nexpect allowed\nprogram clean\nblock 2\ndecl .param .align 64 .b8 p[132];\ndecl .global .align 16 .u32 g[4];\ntensormap p = g .u32 dims {4} strides {} box {4} steps {1} swizzle none\ndecl .global .u32 out;\nthread 0 0\n  exit;\nthread 0 1\n  ld.param.b32 %r1, [p+128];\n  st.global.u32 [out], %r1;\nfinal out = 0\n"

def peerDstOwnMbar : String :=
  "name tensor load into peer CTA destination on own CTA mbarrier is undefined under .cta_group::1\nrecords PTX S:22389-22393\nstatus PTX\nexpect bad\ngrid 2\ncluster 2\ndecl .param .align 64 .b8 gmap[128];\ndecl .global .align 128 .u32 src[4] = {7, 7, 7, 7};\ntensormap gmap = src .u32 dims {4} strides {} box {4} steps {1} swizzle none\nlocal .shared .align 8 .b64 bar;\nlocal .shared .align 128 .b8 tile[16];\nthread 0 0\n  mov.u64 %rd4, gmap;\n  cvta.param.u64 %rd5, %rd4;\n  mov.u32 %r3, tile;\n  mapa.shared::cluster.u32 %r4, %r3, 1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  cp.async.bulk.tensor.1d.shared::cluster.global.tile.mbarrier::complete_tx::bytes [%r4], [%rd5, {0}], [bar];\nthread 1 0\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n"

def peerDstPeerMbar : String :=
  "name tensor load into peer CTA destination on that peer CTA's mbarrier completes cleanly\nrecords PTX S:22389-22393\nstatus PTX\nexpect allowed\nprogram clean\ngrid 2\ncluster 2\ndecl .param .align 64 .b8 gmap[128];\ndecl .global .align 128 .u32 src[4] = {7, 7, 7, 7};\ndecl .global .u32 out;\ntensormap gmap = src .u32 dims {4} strides {} box {4} steps {1} swizzle none\nlocal .shared .align 8 .b64 bar;\nlocal .shared .align 128 .u32 tile[4];\nthread 0 0\n  mov.u64 %rd4, gmap;\n  cvta.param.u64 %rd5, %rd4;\n  mov.u32 %r3, tile;\n  mapa.shared::cluster.u32 %r4, %r3, 1;\n  mov.u32 %r6, bar;\n  mapa.shared::cluster.u32 %r7, %r6, 1;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  cp.async.bulk.tensor.1d.shared::cluster.global.tile.mbarrier::complete_tx::bytes [%r4], [%rd5, {0}], [%r7];\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\nthread 1 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  LW:\n  mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile];\n  st.global.u32 [out], %r1;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\nfinal out = 7\n"

def peerDstOwnMbarBulkBytes : String :=
  "name 1D non-tensor cp.async.bulk into peer CTA destination on own CTA mbarrier stays clean\nrecords PTX S:21092-21330\nstatus PTX\nexpect allowed\nprogram clean\ngrid 2\ncluster 2\ndecl .global .align 16 .u32 src[4] = {7, 7, 7, 7};\nlocal .shared .align 8 .b64 bar;\nlocal .shared .align 16 .u32 tile[4];\nthread 0 0\n  mov.u32 %r3, tile;\n  mapa.shared::cluster.u32 %r4, %r3, 1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [%r4], [src], 16, [bar];\n  LW:\n  mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\nthread 1 0\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n"

def peerDstRank1PeerMbarRank2 : String :=
  "name a tensor load into rank 1 whose mbarrier lies in rank 2\nrecords PTX S:22389-22393\nstatus PTX\nexpect bad\ngrid 3\ncluster 3\ndecl .param .align 64 .b8 gmap[128];\ndecl .global .align 128 .u32 src[4] = {7, 7, 7, 7};\ntensormap gmap = src .u32 dims {4} strides {} box {4} steps {1} swizzle none\nlocal .shared .align 8 .b64 bar;\nlocal .shared .align 128 .u32 tile[4];\nthread 0 0\n  mov.u64 %rd4, gmap;\n  cvta.param.u64 %rd5, %rd4;\n  mov.u32 %r3, tile;\n  mov.u32 %r6, bar;\n  mapa.shared::cluster.u32 %r4, %r3, 1;\n  mapa.shared::cluster.u32 %r7, %r6, 2;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  cp.async.bulk.tensor.1d.shared::cluster.global.tile.mbarrier::complete_tx::bytes [%r4], [%rd5, {0}], [%r7];\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\nthread 1 0\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\nthread 2 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  LW:\n  mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n"

def ownCtaClusterMapaOwnRank : String :=
  "name own-cta-through-cluster-mapa-own-rank\nrecords PTX S:22389-22393\nstatus PTX\nexpect allowed\nprogram clean\ngrid 2\ncluster 2\ndecl .param .align 64 .b8 gmap[128];\ndecl .global .align 128 .u32 src[4] = {7, 7, 7, 7};\ntensormap gmap = src .u32 dims {4} strides {} box {4} steps {1} swizzle none\nlocal .shared .align 8 .b64 bar;\nlocal .shared .align 128 .u32 tile[4];\nthread 0 0\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\nthread 1 0\n  mov.u64 %rd4, gmap;\n  cvta.param.u64 %rd5, %rd4;\n  mov.u32 %r3, tile;\n  mov.u32 %r6, bar;\n  mapa.shared::cluster.u32 %r7, %r6, 1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  cp.async.bulk.tensor.1d.shared::cluster.global.tile.mbarrier::complete_tx::bytes [%r3], [%rd5, {0}], [%r7];\n  LW:\n  mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n  ld.shared.u32 %r1, [tile];\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n"

def multicastOwnDstPeerMbar : String :=
  "name A .multicast::cluster cp.async.bulk.tensor load into [tile] whose mbarrier operand names a peer CTA's shared memory via mapa is undefined under .cta_group::1\nrecords PTX S:22388-22393, S:22464-22468\nstatus PTX\nexpect bad\ngrid 2\ncluster 2\ndecl .param .align 64 .b8 gmap[128];\ndecl .global .align 128 .u32 src[4] = {7, 7, 7, 7};\ntensormap gmap = src .u32 dims {4} strides {} box {4} steps {1} swizzle none\nlocal .shared .align 8 .b64 bar;\nlocal .shared .align 128 .u32 tile[4];\nlocal .reg .b16 %rs<4>;\nthread 0 0\n  mov.u64 %rd4, gmap;\n  cvta.param.u64 %rd5, %rd4;\n  mov.u32 %r6, bar;\n  mapa.shared::cluster.u32 %r7, %r6, 1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  mov.u16 %rs0, 3;\n  cp.async.bulk.tensor.1d.shared::cluster.global.tile.mbarrier::complete_tx::bytes.multicast::cluster [tile], [%rd5, {0}], [%r7], %rs0;\nthread 1 0\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n"

/-- `.tile::gather4` (S:4539–4567, S:22318–22324; T1683): rows `y` = 5, 2, 9 (past the tensor's 8) and 5 of a `.u32`
tensor whose word `(x, y)` is `100y + x`, four words a row, into `tile + 128` under the 32-byte swizzle. Row `i` is at
`128 + 32i` (`Tmap.pitch`: 16 bytes padded to the span), each byte swizzled at its absolute address (`l / 128` odd, so
bytes `16`–`31` of each 32 swap with `0`–`15`): `500` at `tile + 144`, `201` at `tile + 180`, the past-the-end row's `0` at
`tile + 208`, the repeated row's `503` at `tile + 252`, the word at `tile + 128` kept; the 64 bytes credited whole. -/
def gather4 (box1 off v : Nat) : String :=
  "name gather4 rows\nexpect allowed\ndecl .param .align 64 .b8 m[128];\n" ++
  "decl .global .align 128 .u32 g[32] = {0, 1, 2, 3, 100, 101, 102, 103, 200, 201, 202, 203, 300, 301, 302, 303, 400, 401, 402, 403, 500, 501, 502, 503, 600, 601, 602, 603, 700, 701, 702, 703};\ndecl .global .u32 a;\n" ++
  s!"tensormap m = g .u32 dims \{4, 8} strides \{16} box \{4, {box1}} steps \{1, 1} swizzle 32\n" ++
  "local .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n" ++
  "  st.shared.u32 [tile+128], 77;\n  fence.proxy.async.shared::cta;\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n" ++
  "  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 64;\n" ++
  "  cp.async.bulk.tensor.2d.shared::cta.global.tile::gather4.mbarrier::complete_tx::bytes [tile+128], [%rd2, {0, 5, 2, 9, 5}], [bar];\n" ++
  "  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n" ++
  s!"  ld.shared.u32 %r1, [tile+{off}];\n  st.global.u32 [a], %r1;\nfinal a = {v}\n"

/-- The reading's words; and each wrong reading's word where it differs: rows unpadded (`tile + 180` the past-the-end
row's `0`), rows in ascending `y` (`200` at `tile + 144`), the swizzle of the offset from `tile + 128` (`500` at
`tile + 128`), `x` ignored (at `x = 4`, past each row's four words, `500` at `tile + 144` where the reading reads a
zero); a box of two rows, which PTX's "must be one" (S:4567) leaves undefined. -/
theorem gather4_rows :
    summary (gather4 1 144 500) = some ([], true) ∧ summary (gather4 1 180 201) = some ([], true) ∧
    summary (gather4 1 208 0) = some ([], true) ∧ summary (gather4 1 252 503) = some ([], true) ∧
    summary (gather4 1 128 77) = some ([], true) ∧
    summary (gather4 1 180 0) = some ([], false) ∧ summary (gather4 1 144 200) = some ([], false) ∧
    summary (gather4 1 128 500) = some ([], false) ∧ (summary (gather4 2 144 500)).map (·.1) = some ["undefined"] ∧
    summary ((gather4 1 144 0).replace "{0, 5" "{4, 5") = some ([], true) ∧
    summary ((gather4 1 144 500).replace "{0, 5" "{4, 5") = some ([], false) := by
  native_decide

/-- A `.u32` image of 2 images, `H` = 2, `W` = 3 and 4 channels, word `(n, h, w, c)` = `1000n + 100h + 10w + c`, under
an im2col map `m` with corners `lower`, `upper` (`W` first) and `pixels` pixels of 4 channels a column; the store's
tensor `out` holds 88 in every word. -/
def im2colMap (t lower upper : String) (pixels : Nat) (swz : String) : String :=
  s!"decl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 {t}[48]" ++
  (if t == "g" then " = {0, 1, 2, 3, 10, 11, 12, 13, 20, 21, 22, 23, 100, 101, 102, 103, 110, 111, 112, 113, 120, 121, 122, 123, 1000, 1001, 1002, 1003, 1010, 1011, 1012, 1013, 1020, 1021, 1022, 1023, 1100, 1101, 1102, 1103, 1110, 1111, 1112, 1113, 1120, 1121, 1122, 1123}" else " = {" ++ ", ".intercalate (List.replicate 48 "88") ++ "}") ++ ";\n" ++
  s!"tensormap m = {t} .u32 dims \{4, 3, 2, 2} strides \{16, 48, 96} box \{4, 1, 1, 1} steps \{1, 1, 1, 1} im2col lower \{{lower}} upper \{{upper}} pixels {pixels} swizzle {swz}\n"

/-- `.im2col` (S:4572–4760, S:22406–22440; T1683): a column of 6 pixels from base `(w, h, n) = (w, 0, 0)`, offsets
`(oW, oH) = (0, 1)`, corners `W` −1 and 0, `H` 0 and −1, so `w` runs over −1 … 2 and `h` over 0 … 0: base positions
`(1, 0, 0)`, `(2, 0, 0)`, then `w` past `3 − 1 + 0` back to −1 and `h` past `2 − 1 − 1` into image 1: `(−1, 0, 1)`,
`(0, 0, 1)`, `(1, 0, 1)`, `(2, 0, 1)`, each read one row lower. Row `j` at `tile + 32j` (`Tmap.pitch`: 16 bytes padded
to the 32-byte span), swizzled at its absolute address: `110` at `tile`, `120` at `tile + 32`, the `w = −1` pixel's `0`
at `tile + 64`, `1100` at `tile + 96`, `1110` at `tile + 144` (`l / 128` odd), `1120` at `tile + 176`; the padding at
`tile + 128` kept; the 96 bytes credited whole. -/
def im2col (w off v : Nat) : String :=
  "name im2col column\nexpect allowed\n" ++ im2colMap "g" "-1, 0" "0, -1" 6 "32" ++
  "decl .global .u32 a;\nlocal .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nlocal .reg .b16 %rs<4>;\nthread 0 0\n" ++
  "  st.shared.u32 [tile+64], 77;\n  st.shared.u32 [tile+128], 77;\n  fence.proxy.async.shared::cta;\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n" ++
  "  mov.u16 %rs1, 0;\n  mov.u16 %rs2, 1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 96;\n" ++
  s!"  cp.async.bulk.tensor.4d.shared::cta.global.im2col.mbarrier::complete_tx::bytes [tile], [%rd2, \{0, {w}, 0, 0}], [bar], \{%rs1, %rs2};\n" ++
  "  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n" ++
  s!"  ld.shared.u32 %r1, [tile+{off}];\n  st.global.u32 [a], %r1;\nfinal a = {v}\n"

/-- The reading's words; and each wrong reading's word where it differs: the offsets ignored (`10` at `tile`), the
corners read `H` first (`w` over 0 … 1, the second pixel `(0, 1, 0)`'s row `h = 2`, a zero, at `tile + 32`), a wrap to
the start coordinate (`1110` at `tile + 64`), a column kept in its image (`(0, 0, 0)`'s `100` at `tile + 96`), the
upper corner one position further (`S + upper`: `(3, 0, 0)` then `(−1, 1, 0)`, a zero at `tile + 96`); a base outside
the bounding box, which PTX's "must be within" (S:4659) leaves undefined. -/
theorem im2col_column :
    ([(0, 110), (32, 120), (64, 0), (96, 1100), (144, 1110), (176, 1120), (128, 77)].map fun (o, v) =>
      summary (im2col 1 o v)) = List.replicate 7 (some ([], true)) ∧
    ([(0, 10), (32, 0), (64, 1110), (96, 100), (96, 0)].map fun (o, v) =>
      summary (im2col 1 o v)) = List.replicate 5 (some ([], false)) ∧
    (summary (im2col 3 0 110)).map (·.1) = some ["undefined"] := by
  native_decide

/-- `im2col`'s column under the traversal stride `steps {1, 2, 1, 1}` (T1683: strides 2): `w` steps by 2, from
`(1, 0, 0)` past `3 − 1` back to −1 and into image 1, `(−1, 0, 1)`, then `(1, 0, 1)`, so a zero at `tile + 32` and `1110`
at `tile + 64`; a stride of 1 would put `120` at `tile + 32`. -/
def im2colStrided (off v : Nat) : String :=
  (im2col 1 off v).replace "steps {1, 1, 1, 1}" "steps {1, 2, 1, 1}"

/-- The strided column's words, the stride ignored refuted; and the offsets' range at `.4d`, 8 bits (S:4665–4677): an
`oH` of 255 reads past the image, a zero, and one of 256 has no step. -/
theorem im2col_stride_offsets :
    ([(0, 110), (32, 0), (64, 1110)].map fun (o, v) => summary (im2colStrided o v)) = List.replicate 3 (some ([], true)) ∧
    summary (im2colStrided 32 120) = some ([], false) ∧
    summary ((im2col 1 0 0).replace "mov.u16 %rs2, 1;" "mov.u16 %rs2, 255;") = some ([], true) ∧
    (summary ((im2col 1 0 110).replace "mov.u16 %rs2, 1;" "mov.u16 %rs2, 256;")).map (·.1) = some ["undefined"] := by
  native_decide

/-- `.im2col_no_offs` (S:22273, S:22440; T1683): a store of a 2-pixel column from base `(2, 0, 0)` under corners
`lower` and `upper` (`W` first): under 0 and 0, row 0 to pixel `(2, 0, 0)` (`out + 32`), row 1, past `w = 3 − 1`, to
`(0, 1, 0)` (`out + 48`). -/
def im2colStore (lower upper : String) (off v : Nat) : String :=
  "name im2col_no_offs store\nexpect allowed\n" ++ im2colMap "out" lower upper 2 "none" ++
  "local .shared .align 128 .u32 s[8];\nthread 0 0\n  st.shared.v4.u32 [s], {1, 2, 3, 4};\n  st.shared.v4.u32 [s+16], {5, 6, 7, 8};\n" ++
  "  fence.proxy.async.shared::cta;\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n" ++
  "  cp.async.bulk.tensor.4d.global.shared::cta.im2col_no_offs.bulk_group [%rd2, {0, 2, 0, 0}], [s];\n" ++
  s!"  cp.async.bulk.commit_group;\n  cp.async.bulk.wait_group 0;\nfinal out+{off} = {v}\n"

/-- The reading's words, a column that does not wrap into the next row (`out + 48` kept) refuted; a map whose box
leaves the image, a lower corner of −1 or an upper one of 1, has no step (D-TF: the B300 faulted, T1683), nor has a store
of four channels to an image of three, which end at 12 bytes (D-TE). -/
theorem im2col_store :
    summary (im2colStore "0, 0" "0, 0" 32 1) = some ([], true) ∧ summary (im2colStore "0, 0" "0, 0" 44 4) = some ([], true) ∧
    summary (im2colStore "0, 0" "0, 0" 48 5) = some ([], true) ∧
    summary (im2colStore "0, 0" "0, 0" 48 88) = some ([], false) ∧
    (summary (im2colStore "-1, 0" "0, 0" 32 1)).map (·.1) = some ["undefined"] ∧
    (summary (im2colStore "0, 0" "1, 0" 32 1)).map (·.1) = some ["undefined"] ∧
    (summary ((im2colStore "0, 0" "0, 0" 32 1).replace "dims {4," "dims {3,")).map (·.1) = some ["undefined"] := by
  native_decide

/-- A tile load of the box at `(0, 1, 0, 0)`, the word `10`, through `im2colMap`'s map read as a tiled one (`tiled`) or
with its column: a map has one mode (S:23141–23142, S:4468–4478), so through the im2col map the load has no step. -/
def tileThrough (tiled : Bool) : String :=
  let map := im2colMap "g" "-1, 0" "0, -1" 6 "none"
  "name tile copy through a map\nexpect allowed\n" ++
  (if tiled then map.replace " im2col lower {-1, 0} upper {0, -1} pixels 6" "" else map) ++
  "decl .global .u32 a;\nlocal .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n" ++
  "  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n" ++
  "  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n" ++
  "  cp.async.bulk.tensor.4d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], [%rd2, {0, 1, 0, 0}], [bar];\n" ++
  "  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n" ++
  "  ld.shared.u32 %r1, [tile];\n  st.global.u32 [a], %r1;\nfinal a = 10\n"

theorem tile_mode :
    summary (tileThrough true) = some ([], true) ∧ (summary (tileThrough false)).map (·.1) = some ["undefined"] := by
  native_decide

theorem swizzle_absolute : summary swizzle = some ([], true) := by native_decide

theorem swizzle_not_origin : summary swizzleOrigin = some ([], false) := by native_decide

theorem pitch_pads_rows : summary pitch = some ([], true) := by native_decide

theorem pitch_not_dense : summary pitchDense = some ([], false) := by native_decide

theorem step_samples : summary step = some ([], true) := by native_decide

theorem step_not_ignored : summary stepIgnored = some ([], false) := by native_decide

theorem step_ceil : summary stepCeil = some ([], true) := by native_decide

theorem fill_zeros : summary fill = some ([], true) := by native_decide

theorem fill_not_read : summary fillRead = some ([], false) := by native_decide

theorem clip_drops : summary (clip 8 8 4 [(16, 1), (28, 4), (32, 88)]) = some ([], true) := by native_decide

theorem clip_not_written : summary (clip 8 8 4 [(32, 5)]) = some ([], false) := by native_decide

/-- The unit is 16 bytes, not 32: a tensor of four words. -/
theorem clip_at_16 : summary (clip 4 8 0 [(0, 1), (12, 4), (16, 88)]) = some ([], true) := by native_decide

/-- Words 4 to 7 of a tensor of six, the first eight of its row under the 128-byte swizzle, and bytes 16 to 31 of a
tensor of 48 4-bit elements, 24 bytes too. -/
theorem clip_off_16_undefined :
    (summary (clip 6 4 4 [])).map (·.1) = some ["undefined"] ∧
    (summary ((((clip 6 4 4 []).replace "tensor.1d" "tensor.2d").replace "{4}], [s]" "{0, 0}], [s]").replace
      "{6} strides {} box {4} steps {1} swizzle none" "{6, 1} strides {32} box {8, 1} steps {1, 1} swizzle 128")).map
        (·.1) = some ["undefined"] ∧
    (summary (((clip 6 4 4 []).replace ".u32 dims {6} strides {} box {4}" ".b4x16 dims {48} strides {} box {32}").replace
      "{4}], [s]" "{32}], [s]")).map (·.1) = some ["undefined"] := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-- Through the same map, a store inside the row and one wholly past it. -/
theorem clip_off_16_uncrossed :
    summary (clip 6 4 0 [(0, 1), (12, 4), (16, 88)]) = some ([], true) ∧
    summary (clip 6 4 8 [(20, 88), (24, 88), (32, 88)]) = some ([], true) := by
  constructor <;> native_decide

theorem credit_whole_box : summary creditOob = some ([], true) := by native_decide

theorem store_negative_undefined : summary storeNegative = some (["undefined"], true) := by native_decide

theorem shared_16_undefined : summary shared16 = some (["undefined"], true) := by native_decide

theorem prefetch_map : summary prefetch = some ([], true) := by native_decide

/-- A parameter's 128 bytes of zeros are prefetched as a map's are (S:19088–19090), a later address of the same parameter
too. Wrong reading separated: a step only where the launch places a map (undefined). -/
theorem prefetch_param :
    ["  cvta.param.u64 %rd2, nomap;\n", "  cvta.param.u64 %rd2, nomap+64;\n"].map (fun a => summary (prefetchParam 192 a)) =
      [some ([], true), some ([], true)] := by native_decide

/-- No step where the 128 bytes lie in no parameter: at a `.global` variable of 16 bytes, in `.shared`, past the
parameter's last 128 bytes, and at an address that names nothing (T973). -/
theorem prefetch_undefined :
    (prefetchNoMap :: ["  mov.u64 %rd2, 8;\n", "  cvta.param.u64 %rd2, nomap+128;\n", "  mov.u64 %rd2, nomap;\n",
      "  mov.u64 %rd1, 0;\n  cvta.shared.u64 %rd2, %rd1;\n"].map (prefetchParam 192)).map summary =
      List.replicate 5 (some (["undefined"], true)) := by native_decide

/-- Thread 32 prefetches `g`'s line, unordered with thread 0's store to `g`, then an address naming no byte
(S:19050–19100): no race and no fault; a load in the first prefetch's place races. -/
def prefetchPlain (op : String) : String :=
  "name prefetch.global.L2 reads only its address\nexpect allowed\nblock 64\ndecl .global .u32 g;\ndecl .global .u32 a;\n" ++
  "thread 0 0\n  mov.u32 %r1, 1;\n  st.global.u32 [g], %r1;\nthread 0 32\n  mov.u64 %rd1, g;\n  " ++ op ++
  "\n  mov.u64 %rd2, 8;\n  prefetch.L2 [%rd2];\n  mov.u32 %r2, 7;\n  st.global.u32 [a], %r2;\nfinal a = 7\n"

theorem prefetch_plain : summary (prefetchPlain "prefetch.global.L2 [%rd1];") = some ([], true) ∧
    summary (prefetchPlain "ld.global.u32 %r3, [%rd1];") = some (["race"], true) := by
  native_decide

theorem swizzle_64_phase : summary swizzle64 = some ([], true) := by native_decide

theorem swizzle_64_not_unswizzled : summary swizzle64None = some ([], false) := by native_decide

theorem box_unaligned_undefined : summary boxUnaligned = some (["undefined"], true) := by native_decide

theorem row_past_span_undefined : summary rowPastSpan = some (["undefined"], true) := by native_decide

theorem axis0_step_undefined : summary axis0Step = some (["undefined"], true) := by native_decide

theorem rank_mismatch_undefined : summary rankMismatch = some (["undefined"], true) := by native_decide

theorem map_bytes_encoded : summary mapBytes = some ([], true) := by native_decide

theorem step_0_undefined : summary step0 = some (["undefined"], true) := by native_decide


theorem atom_32_phase : summary atom32 = some ([], true) := by native_decide

theorem atom_32_not_16 : summary atom32As16 = some ([], false) := by native_decide

theorem atom_64_undefined : summary atom64 = some (["undefined"], true) := by native_decide

theorem stride_20_undefined : summary stride20 = some (["undefined"], true) := by native_decide

theorem overlap_undefined : summary overlap = some (["undefined"], true) := by native_decide

theorem permuted_axes : summary permuted = some ([], true) := by native_decide

theorem permuted_not_sorted : summary permutedSorted = some ([], false) := by native_decide

theorem unit_axis_any_stride : summary unitAxis = some ([], true) := by native_decide

theorem unit_axis_stride_0 : summary unitAxis0 = some ([], true) := by native_decide

theorem stride_0_undefined : summary stride0 = some (["undefined"], true) := by native_decide

theorem base_align_4_undefined : summary base4 = some (["undefined"], true) := by native_decide

theorem map_tail_declared : summary mapTail = some ([], true) := by native_decide

theorem peer_dst_own_mbar_undefined : summary peerDstOwnMbar = some (["undefined"], true) := by native_decide

theorem peer_dst_peer_mbar_clean : summary peerDstPeerMbar = some ([], true) := by native_decide

theorem peer_dst_own_mbar_bulk_bytes_clean : summary peerDstOwnMbarBulkBytes = some ([], true) := by native_decide

/-- Rank 0 rests at its load, a line without a step, so the other ranks wait at the cluster barrier for good (`Prog.Hangs`). -/
theorem peer_dst_rank1_peer_mbar_rank2_undefined :
    summary peerDstRank1PeerMbarRank2 = some (["hang", "undefined"], true) := by native_decide

theorem own_cta_cluster_mapa_own_rank_clean :
    summary ownCtaClusterMapaOwnRank = some ([], true) := by native_decide

theorem multicast_own_dst_peer_mbar_undefined :
    summary multicastOwnDstPeerMbar = some (["undefined"], true) := by native_decide

/-- A 1D copy at element `x` through a map of 64 4-bit elements, the first 32 of `g`'s 64 bytes, a box 32 elements (16
bytes) long: a load to `tile`, then its first word `v`. -/
def b4Load (x : Nat) (v : Nat) : String :=
  "name a load of 4-bit elements\nstatus PTX S:4410-4417, S:4488-4500; HW+ T1720\nexpect allowed\n" ++
  "decl .param .align 64 .b8 m[128];\n" ++
  "decl .global .align 128 .u32 g[16] = {10, 11, 12, 13, 20, 21, 22, 23, 30, 31, 32, 33, 40, 41, 42, 43};\n" ++
  "decl .global .u32 a;\ntensormap m = g .b4x16 dims {64} strides {} box {32} steps {1} swizzle none\n" ++
  "local .shared .align 128 .b8 tile[16];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n" ++
  "  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n" ++
  "  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n" ++
  s!"  cp.async.bulk.tensor.1d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], [%rd2, \{{x}}], [bar];\n" ++
  "  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n" ++
  s!"  ld.shared.u32 %r1, [tile];\n  st.global.u32 [a], %r1;\nfinal a = {v}\n"

/-- Element 32 is byte 16 (a coordinate in bytes would read past the tensor's 32), element 64 past the tensor (a size in
bytes would read `30`), the credit 16 bytes (a box in bytes would hang); elements 16 (byte 8), 32 in a coordinate of
bytes, and 33, on no whole byte (32 if rounded down), start no box. -/
theorem b4_elements :
    summary (b4Load 0 10) = some ([], true) ∧ summary (b4Load 32 20) = some ([], true) ∧
    summary (b4Load 64 0) = some ([], true) ∧
    ([16, 33].map fun x => (summary (b4Load x 0)).map (·.1)) = List.replicate 2 (some ["undefined"]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-- FlashInfer's FP4 operand in small: rows of 512 elements, a box of 256 by 2 under the 128-byte swizzle, loaded at
element `x` of row `y`, then the tile's word at `off`. -/
def b4Tile (x y off v : Nat) : String :=
  "name a swizzled tile of 4-bit elements\nstatus HW+ T1720\nexpect allowed\ndecl .param .align 64 .b8 m[128];\n" ++
  "decl .global .align 128 .u32 g[128] = {" ++ ", ".intercalate ((List.range 128).map toString) ++ "};\n" ++
  "decl .global .u32 a;\ntensormap m = g .b4x16 dims {512, 2} strides {256} box {256, 2} steps {1, 1} swizzle 128\n" ++
  "local .shared .align 1024 .b8 tile[256];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n" ++
  "  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n" ++
  "  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 256;\n" ++
  "  cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], " ++
  s!"[%rd2, \{{x}, {y}}], [bar];\n" ++
  "  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n" ++
  s!"  ld.shared.u32 %r1, [tile+{off}];\n  st.global.u32 [a], %r1;\nfinal a = {v}\n"

/-- At element 256 of row 0, byte 16 of row 1's second half, `g + 400`, lands at `(tile + 144) ^ 16`. At row 1 the tile
starts with `g + 256`, word 64, where a reading that halves every coordinate reads row 0 or nothing. -/
theorem b4_tile : [b4Tile 256 0 128 100, b4Tile 256 0 128 0, b4Tile 0 1 0 64].map summary =
    [some ([], true), some ([], false), some ([], true)] := by native_decide

/-- A store at element 32 of 64 writes bytes 16 to 31 and no other. -/
def b4Store (v : Nat) : String :=
  "name a store of 4-bit elements\nstatus HW+ T1720\nexpect allowed\ndecl .param .align 64 .b8 m[128];\n" ++
  "decl .global .align 128 .u32 out[12] = {88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88, 88};\n" ++
  "tensormap m = out .b4x16 dims {64} strides {} box {32} steps {1} swizzle none\n" ++
  "local .shared .align 128 .u32 s[4];\nthread 0 0\n  st.shared.v4.u32 [s], {1, 2, 3, 4};\n" ++
  "  fence.proxy.async.shared::cta;\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n" ++
  "  cp.async.bulk.tensor.1d.global.shared::cta.tile.bulk_group [%rd2, {32}], [s];\n" ++
  "  cp.async.bulk.commit_group;\n  cp.async.bulk.wait_group 0;\n" ++
  s!"final out = 88\nfinal out+16 = {v}\nfinal out+32 = 88\n"

theorem b4_store : summary (b4Store 1) = some ([], true) ∧ summary (b4Store 88) = some ([], false) := by
  constructor <;> native_decide

/-- A 6-bit type (S:4428–4443), a tensor or a box of an odd number of 4-bit elements, half a byte, and a padded one of a
part of a container. -/
theorem b4_not_covered :
    ([(".b4x16 dims {64}", ".b4x16_p64 dims {72}"), (".b4x16", ".b6x16_p32"), ("dims {64}", "dims {63}"), ("box {32}", "box {33}")].map fun (x, y) =>
      match verdictOf ((b4Load 0 10).replace x y) with
      | .error e => e.startsWith "bad tensormap" || e.startsWith "not covered: tensor map m"
      | .ok _ => false) = List.replicate 4 true := by native_decide

/-- T1761's map: 256 elements of 4 bits, 16 containers, by 8 rows of 160 bytes, boxes of 128 by 4 under the 128-byte
swizzle. -/
def b4Pad : Tmap :=
  { base := 0, axes := [⟨16, 8, 8, 1⟩, ⟨8, 160, 4, 1⟩], span := 128, atom := 16, pack := 16, pad := 8 }

/-- The box at (128, 2) starts at byte `2 · 160 + 64`; the tensor's next 8 bytes lie 16 on in shared memory; row 1 starts
at `128 ^ 16`; the 256 bytes of elements are moved and credited, none in the padding. The litmus launch reads the map
back from its bits. Wrong readings separated: a coordinate in bytes, containers without padding or with it before them,
padding written or credited, an out-of-bounds row's too (the box at (128, 6)), an unswizzled row's pitch taken without
it. -/
theorem b4_pad_tile :
    ((b4Pad.bytes [128, 2] 0).map fun ps => (ps.length, ps[0]?, ps[8]?, ps[64]?, ps.all (·.2 % 16 < 8))) ==
      some (256, some (some 384, 0), some (some 392, 16), some (some 544, 144), true) ∧
    ({ b4Pad with span := 16 }.bytes [128, 2] 0).map (·[64]?) = some (some (some 544, 128)) ∧
    (b4Pad.bytes [128, 6] 0).map (fun ps => (ps.length, ps.all (·.2 % 16 < 8), ps[128]?)) = some (256, true, some (none, 288)) ∧
    Front.mapOfBits (Front.mapBits b4Pad) = some b4Pad := by refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-- PTX's restrictions on `.b4x16_p64` (S:21960–21988, S:22006–22010), each broken alone: a first coordinate of 64
elements; a box of 32 or 128 bytes; a tensor of 96; a stride that is a multiple of 16 bytes only; a 64-byte swizzle. Without a swizzle, or with the 32-byte atom, the box is loaded. -/
theorem b4_pad_restricted :
    ([b4Pad.bytes [64, 2] 0, { b4Pad with axes := [⟨16, 8, 4, 1⟩, ⟨8, 160, 4, 1⟩] }.bytes [0, 2] 0,
      { b4Pad with axes := [⟨16, 8, 16, 1⟩, ⟨8, 160, 4, 1⟩], span := 16 }.bytes [0, 2] 0,
      { b4Pad with axes := [⟨12, 8, 8, 1⟩, ⟨8, 160, 4, 1⟩] }.bytes [0, 2] 0,
      { b4Pad with axes := [⟨16, 8, 8, 1⟩, ⟨8, 144, 4, 1⟩] }.bytes [0, 2] 0, { b4Pad with span := 64 }.bytes [0, 2] 0,
      b4Pad.bytes [0, 2] 0, { b4Pad with span := 16 }.bytes [0, 2] 0, { b4Pad with atom := 32 }.bytes [0, 2] 0].map
        Option.isSome) = List.replicate 6 false ++ List.replicate 3 true := by native_decide

/-- A store of 128 elements, 64 bytes, through a map of type `ty`, its source written whole. -/
def b4PadStore (ty : String) : String :=
  "name a store of padded 4-bit elements\nstatus PTX S:21951-21952\nexpect allowed\ndecl .param .align 64 .b8 m[128];\n" ++
  s!"decl .global .align 128 .u32 out[16];\ntensormap m = out {ty} dims \{128} strides \{} box \{128} steps \{1} swizzle none\n" ++
  "local .shared .align 128 .u32 s[32];\nthread 0 0\n" ++
  String.join ((List.range 8).map fun i => s!"  st.shared.v4.u32 [s+{16 * i}], \{1, 2, 3, 4};\n") ++
  "  fence.proxy.async.shared::cta;\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n" ++
  "  cp.async.bulk.tensor.1d.global.shared::cta.tile.bulk_group [%rd2, {0}], [s];\n"

/-- The same store of a one-pixel im2col column. -/
def b4PadStoreIm2col (ty : String) : String :=
  ((b4PadStore ty).replace "dims {128} strides {} box {128} steps {1}"
    "dims {128, 1, 1} strides {64, 64} box {128, 1, 1} steps {1, 1, 1} im2col lower {0} upper {0} pixels 1").replace
    ".1d.global.shared::cta.tile.bulk_group [%rd2, {0}]" ".3d.global.shared::cta.im2col_no_offs.bulk_group [%rd2, {0, 0, 0}]"

/-- No store, of a tile or a column, goes through a `.b4x16_p64` map (S:21951–21952), as one does through a `.b4x16`
map. -/
theorem b4_pad_store : ([b4PadStore, b4PadStoreIm2col].map fun f => (summary (f ".b4x16_p64"), summary (f ".b4x16"))) =
    List.replicate 2 (some (["undefined"], true), some ([], true)) := by native_decide

/-- A load of 128 elements, 64 bytes, through a map of type `ty` over a tensor PTX guarantees aligned to `al` bytes, by
its tile or its one-pixel im2col column. -/
def b4PadLoad (ty : String) (al : Nat) (im2col : Bool) : String :=
  s!"name a load of padded 4-bit elements\nstatus PTX S:21987-21988\nexpect allowed\ndecl .param .align 64 .b8 m[128];\ndecl .global .align {al} .u32 g[16];\n" ++
  s!"tensormap m = g {ty} dims \{128, 1, 1} strides \{64, 64} box \{128, 1, 1} steps \{1, 1, 1} " ++
  (if im2col then "im2col lower {0} upper {0} pixels 1 " else "") ++
  "swizzle none\nlocal .shared .align 128 .b8 tile[128];\nlocal .shared .align 8 .b64 bar;\nlocal .reg .b16 %rs<4>;\nthread 0 0\n" ++
  "  mov.u16 %rs1, 0;\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n" ++
  "  cp.async.bulk.tensor.3d.shared::cta.global." ++
  (if im2col then "im2col.mbarrier::complete_tx::bytes [tile], [%rd2, {0, 0, 0}], [bar], {%rs1};\n"
    else "tile.mbarrier::complete_tx::bytes [tile], [%rd2, {0, 0, 0}], [bar];\n")

/-- PTX must guarantee a `.b4x16_p64` map's tensor 32-byte aligned (S:21987–21988), by its declared alignment and whatever
address the layout gives it, where 16 bytes do for another type's (`Tmap.align`). -/
theorem b4_pad_align : ([false, true].map fun i => [b4PadLoad ".b4x16_p64" 16 i, b4PadLoad ".b4x16_p64" 32 i,
      b4PadLoad ".b4x16" 16 i].map fun t => (summary t).map (·.1.contains "undefined")) =
    List.replicate 2 [some true, some false, some false] := by native_decide

/-- The forms `Tmap` does not express are refused by name, not as malformed text. -/
theorem tensor_copy_forms_refused :
    ([overrideAddress, im2colW, im2colNoOffsW, nanFill, span96,
      nanFill.replace ".1d.shared::cta.global.tile." ".2d.shared::cta.global.tile::scatter4."].map fun t =>
      match verdictOf t with
      | .error e => e.startsWith "refused: cp.async.bulk.tensor .override, im2col::w or scatter4" ||
          e.startsWith "refused: a tensor map's fill or swizzle mode"
      | .ok _ => false) = List.replicate 6 true := by native_decide

theorem map_param_small_not_covered :
    (match verdictOf mapSmall with
      | .error e => e.startsWith "not covered: tensor map m"
      | .ok _ => false) = true := by native_decide

/-- A tensor map over a variable in `decl`, optionally named by an instruction so `Vars.of` places a `.shared` one
in `Vars`. -/
def mapTensorIn (decl extra : String) : String :=
  "name map tensor space\nstatus PTX S:4382-4383\nexpect allowed\ndecl .param .align 64 .b8 m[128];\n" ++ decl ++
  "\ntensormap m = g .u32 dims {4} strides {} box {4} steps {1} swizzle none\n" ++
  "local .shared .align 128 .b8 tile[16];\nlocal .shared .align 8 .b64 bar;\nthread 0 0\n" ++ extra ++
  "  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n" ++
  "  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16;\n" ++
  "  cp.async.bulk.tensor.1d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], [%rd2, {0}], [bar];\n" ++
  "  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n"

/-- A tensor map over `.global` decodes and runs; one over `.shared` (referenced or unreferenced by instructions),
`.local` or `.param` is refused by name (`Front.tmapOf`, S:4382–4383, S:22224–22274, S:22305–22306; T1434). -/
theorem map_outside_global_refused :
    summary (mapTensorIn "decl .global .align 128 .u32 g[4];" "") = some ([], true) ∧
    ([mapTensorIn "local .shared .align 128 .u32 g[4];" "",
      mapTensorIn "local .shared .align 128 .u32 g[4];" "  st.shared.u32 [g], 0;\n",
      mapTensorIn "local .local .align 128 .u32 g[4];" "",
      mapTensorIn "decl .param .align 128 .u32 g[4];" ""].map fun t =>
      match verdictOf t with
      | .error e => e.startsWith "refused: a tensor map over a variable outside .global"
      | .ok _ => false) = List.replicate 4 true := by
  constructor <;> native_decide

/-- The tensor store of `cache_hint_store`, its `cp.async.bulk.tensor` with `.L2::cache_hint` and policy `pol` when
`pol` is given. -/
def tensorStore (pol : Option Nat) : String :=
  "name tensor store cache hint\nstatus PTX S:22481-22486\nexpect allowed\n" ++
  "decl .param .align 64 .b8 m[128];\ndecl .global .align 128 .u32 g[4];\n" ++
  "tensormap m = g .u32 dims {4} strides {} box {4} steps {1} swizzle none\n" ++
  "local .shared .align 128 .b8 tile[16];\nthread 0 0\n  mov.u64 %rd1, m;\n  cvta.param.u64 %rd2, %rd1;\n" ++
  match pol with
  | some v => s!"  mov.u64 %rd3, {v};\n  cp.async.bulk.tensor.1d.global.shared::cta.tile.bulk_group.L2::cache_hint [%rd2, \{0}], [tile], %rd3;\n"
  | none => "  cp.async.bulk.tensor.1d.global.shared::cta.tile.bulk_group [%rd2, {0}], [tile];\n"

/-- The tensor load of `mapTensorIn`, with `.L2::cache_hint` and policy `v`. -/
def tensorLoadHint (v : Nat) : String :=
  (mapTensorIn "decl .global .align 128 .u32 g[4];" s!"  mov.u64 %rd3, {v};\n").replace
    ".mbarrier::complete_tx::bytes [tile], [%rd2, {0}], [bar];"
    ".mbarrier::complete_tx::bytes.L2::cache_hint [tile], [%rd2, {0}], [bar], %rd3;"

/-- `cp.async.bulk.tensor` with `.L2::cache_hint`, in both the `.shared::cta.global` load and the
`.global.shared::cta.tile.bulk_group` store directions (S:22481–22486), runs as its unhinted twin with a policy of
`cachePolicies` (`0`, `EVICT_NORMAL`), and with an all-ones one has no step (D-POL, T971). Wrong readings separated: the
hint dropped (all ones as the twin), or the policy operand read as the copy's own (the twin's outcome lost). -/
theorem tensor_cache_hint :
    summary (mapTensorIn "decl .global .align 128 .u32 g[4];" "") = some ([], true) ∧
    summary (tensorLoadHint 0) = some ([], true) ∧
    summary (tensorLoadHint 0x1000000000000000) = some ([], true) ∧
    summary (tensorLoadHint 0xFFFFFFFFFFFFFFFF) = some (["undefined"], true) ∧
    summary (tensorStore (some 0)) = summary (tensorStore none) ∧
    summary (tensorStore (some 0xFFFFFFFFFFFFFFFF)) = some (["undefined"], true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide


/-- **A map edited in memory** (`tensormap.replace`, `tensormap.cp_fenceproxy`, the tensormap proxy fences: S:23116–23379,
S:30249–30290, S:27068–27106): the parameter map `m` over `g` (rows `0x11111111` and `0x33333333`) is copied whole, to
`sm` in shared memory (`toShared`, CUTLASS's grouped GEMM) or to `slot` in `.global` (`toGlobal`, FlashAttention 4's
variable-length kernels), by `n` of its eight 16-byte pieces, then `edit` and `publish` run, `%rd18` holding `slot`,
and a 2D tile load through `[%rd18]` stores the tile's rows' first words to `a` and `b`. -/
def edited (toShared : Bool) (n : Nat) (edit publish finals : String) (expect := "allowed") : String :=
  s!"name an edited map\nstatus PTX S:23116-23379\nexpect {expect}\ndecl .param .align 64 .b8 m[128];\n" ++
  "decl .global .align 128 .u32 g[16] = {0x11111111, 0, 0, 0, 0x33333333, 0, 0, 0, 0x55555555, 0, 0, 0, 0, 0, 0, 0};\n" ++
  "decl .global .align 128 .u32 h[16] = {0x22222222, 0, 0, 0, 0x44444444, 0, 0, 0, 0x66666666, 0, 0, 0, 0, 0, 0, 0};\n" ++
  "decl .global .align 128 .b8 slot[128];\ndecl .global .align 128 .b8 slot2[128];\ndecl .global .u32 a;\n" ++
  "decl .global .u32 b;\ntensormap m = g .u32 dims {4, 2} strides {16} box {4, 2} steps {1, 1} swizzle none\n" ++
  "local .shared .align 128 .b8 tile[32];\nlocal .shared .align 128 .b8 sm[128];\nlocal .shared .align 8 .b64 bar;\n" ++
  "thread 0 0\n" ++
  String.join ((List.range n).map fun k =>
    s!"  ld.param.v2.b64 \{%rd1, %rd2}, [m+{16 * k}];\n" ++
    (if toShared then s!"  st.shared.v2.b64 [sm+{16 * k}], \{%rd1, %rd2};\n"
     else s!"  st.global.v2.b64 [slot+{16 * k}], \{%rd1, %rd2};\n")) ++
  "  mov.u64 %rd17, h;\n  mov.u64 %rd18, slot;\n" ++ edit ++ publish ++
  "  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 32;\n" ++
  "  cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], [%rd18, {0, 0}], [bar];\n" ++
  "  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n" ++
  "  ld.shared.u32 %r1, [tile];\n  ld.shared.u32 %r2, [tile+16];\n  st.global.u32 [a], %r1;\n  st.global.u32 [b], %r2;\n" ++
  finals

/-- The address edit in shared memory, as CUTLASS makes it. -/
def addrShared : String := "  tensormap.replace.tile.global_address.shared::cta.b1024.b64 [sm], %rd17;\n"

/-- The address edit in place, in `.global`, as FlashAttention 4 makes it. -/
def addrGlobal : String := "  tensormap.replace.tile.global_address.global.b1024.b64 [%rd18], %rd17;\n"

/-- The warp's copy of the shared map to `slot` and its release (S:30249–30290). -/
def cpFence : String :=
  "  tensormap.cp_fenceproxy.global.shared::cta.tensormap::generic.release.gpu.sync.aligned [%rd18], [sm], 128;\n"

/-- The tensormap proxy's release and acquire fences (S:27013, S:27068–27083). -/
def tmRelease : String := "  fence.proxy.tensormap::generic.release.gpu;\n"
def tmAcquire (at_ : String := "%rd18") : String := s!"  fence.proxy.tensormap::generic.acquire.gpu [{at_}], 128;\n"

/-- The tile's rows through the edited map, and through the original. -/
def fromH : String := "final a = 0x22222222\nfinal b = 0x44444444\n"
def fromG : String := "final a = 0x11111111\n"

/-- Whether the runner passes an `expect bad` text by a witness whose first fault is `fault` (`Alu.mark`), whatever its
search leaves open. -/
def shows (fault text : String) : Bool :=
  (Alu.mark text).any fun (m, v) => m == "PASS" && v.startsWith s!"bad [{fault}"

/-- **Publication** (S:30270–30274, S:27104–27106; T1582 rows B and C): a map edited in shared memory, copied out by
`tensormap.cp_fenceproxy` and acquired loads the edited tensor and never the old (`cp_fenceproxy_published`,
`cp_fenceproxy_not_old`; a reading in which the edit changes nothing, or the copy reads the slot before the copy,
fails them), while without the acquire the copy's map read races the publication (`cp_fenceproxy_no_acquire_races`). -/
theorem cp_fenceproxy_published : summary (edited true 8 addrShared (cpFence ++ tmAcquire) fromH) = some ([], true) := by
  native_decide

theorem cp_fenceproxy_not_old : summary (edited true 8 addrShared (cpFence ++ tmAcquire) fromG) = some ([], false) := by
  native_decide

theorem cp_fenceproxy_no_acquire_races : summary (edited true 8 addrShared cpFence fromH) = some (["race"], true) := by
  native_decide

/-- **The tensormap proxy's crossing** (S:27081–27083, S:27104–27106): an edit in `.global` reaches a copy's map read
through a release proxy fence and an acquire proxy fence naming the map (`tensormap_fences_published`); without the
release (`tensormap_no_release_races`), with it before the edit (`tensormap_release_before_edit_races`), without the
acquire (`tensormap_no_acquire_races`), with the acquire naming
another map (`tensormap_acquire_other_races`; T278), or with `fence.proxy.async` in their place
(`tensormap_async_fence_races`), the edit and the read race: a witness the runner finds (`shows`), the racy 128-byte read's
sources being more than its search enumerates. -/
theorem tensormap_fences_published :
    summary (edited false 8 addrGlobal (tmRelease ++ tmAcquire) fromH) = some ([], true) := by native_decide

theorem tensormap_no_release_races : shows "race" (edited false 8 addrGlobal tmAcquire "" "bad") := by native_decide

theorem tensormap_no_acquire_races : shows "race" (edited false 8 addrGlobal tmRelease "" "bad") := by native_decide

theorem tensormap_release_before_edit_races :
    shows "race" (edited false 8 (tmRelease ++ addrGlobal) tmAcquire "" "bad") := by native_decide

theorem tensormap_acquire_other_races :
    shows "race" (edited false 8 addrGlobal (tmRelease ++ "  mov.u64 %rd19, slot2;\n" ++ tmAcquire "%rd19") "" "bad") := by
  native_decide

theorem tensormap_async_fence_races :
    shows "race" (edited false 8 addrGlobal "  fence.proxy.async.global;\n" "" "bad") := by native_decide

/-- The map published whole, a tile load issued through it, then `wait`, `use` and the load's own mbarrier wait. -/
def reused (wait use finals : String) (expect := "allowed") : String :=
  (edited true 8 "" (cpFence ++ tmAcquire) finals expect).replace "  LW:\n" (wait ++ use ++ "  LW:\n")

/-- The bulk group's commit, and its wait, for the reads alone (`rd`) or whole. -/
def commit : String := "  cp.async.bulk.commit_group;\n"
def waitGroup (rd : Bool) : String := s!"  cp.async.bulk.wait_group{if rd then ".read" else ""} 0;\n"

/-- **A map edited again** (`Exec.Surfaces`, `Exec.TrackedByArm`; S:20645–20647, S:22339–22374, S:23095–23098; T1830): after
the load's completion on its mbarrier, or after a commit and a bulk group's wait of either form, though the load completes
on the mbarrier, the edit leaves the load the map as it was (`map_reedited_after_wait`); a reading in which no completion
orders the map's read, or a group holds only `bulk_group` copies, fails it. With no wait, a group wait and no commit, one
that leaves the group pending, or a `cp.async` group's, the edit and the map's read race (`map_reedited_early_races`). The
bulk group's wait reports nothing else of the load: a generic read of its tile races, and so does a fenced write of its
source (`group_wait_map_alone`), which a reading that puts the whole load, or its reads, in the group fails. -/
theorem map_reedited_after_wait :
    ([commit ++ waitGroup true, commit ++ waitGroup false,
      "  LV:\n  mbarrier.try_wait.parity.shared::cta.b64 %p2, [bar], 0;\n  @!%p2 bra LV;\n"].map fun w =>
      (summary (reused w addrGlobal fromG), summary (reused w addrGlobal fromH))) =
      List.replicate 3 (some ([], true), some ([], false)) := by native_decide

theorem map_reedited_early_races :
    ["", waitGroup true, waitGroup false, commit ++ "  cp.async.bulk.wait_group.read 1;\n",
      "  cp.async.commit_group;\n  cp.async.wait_group 0;\n"].all fun w => shows "race" (reused w addrGlobal "" "bad") := by native_decide

theorem group_wait_map_alone :
    [true, false].all fun rd => ["  ld.shared.u32 %r3, [tile];\n", "  fence.proxy.async.global;\n  st.global.u32 [g], 7;\n"].all
      fun use => shows "race" (reused (commit ++ waitGroup rd) use "" "bad") := by native_decide

/-- The parameter map's 128 bytes copied into shared memory. -/
def mapToShared : String := String.join ((List.range 8).map fun k =>
  s!"  ld.param.v2.b64 \{%rd1, %rd2}, [m+{16 * k}];\n  st.shared.v2.b64 [sm+{16 * k}], \{%rd1, %rd2};\n")

/-- **`tensormap.cp_fenceproxy` releases its own copy** (S:30272–30274: "the ordering from the copy operation to the
subsequent access performed in the tensormap proxy on the address dst"): an edit in place, another map's publication
to `slot2`, then an acquire of the edited map: the copy's map read races the edit
(`cp_fenceproxy_releases_its_map_alone`), where a release proxy fence orders it (`tensormap_fences_published`). -/
theorem cp_fenceproxy_releases_its_map_alone :
    shows "race" (edited false 8 addrGlobal (mapToShared ++ "  mov.u64 %rd19, slot2;\n" ++
      "  tensormap.cp_fenceproxy.global.shared::cta.tensormap::generic.release.gpu.sync.aligned [%rd19], [sm], 128;\n" ++
      tmAcquire) "" "bad") := by native_decide

/-- Lanes 0 and 1 of a warp run one body: lane 0 edits the shared map, the warp publishes it, with or without a
`bar.warp.sync` before, and lane 1 acquires the map and loads through it. -/
def twoLanes (sync : Bool) (finals : String) (expect := "allowed") : String :=
  let body := "  WARP0:\n  mov.u32 %r31, %tid.x;\n  setp.eq.u32 %p15, %r31, 0;\n  mov.u64 %rd18, slot;\n  @!%p15 bra PUB;\n" ++
    mapToShared ++ "  mov.u64 %rd17, h;\n" ++ addrShared ++ "  PUB:\n" ++
    (if sync then "  bar.warp.sync 0xffffffff;\n" else "") ++ cpFence ++ "  @%p15 bra DONE;\n" ++ tmAcquire ++
    "  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 32;\n" ++
    "  cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tile], [%rd18, {0, 0}], [bar];\n" ++
    "  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n" ++
    "  ld.shared.u32 %r1, [tile];\n  ld.shared.u32 %r2, [tile+16];\n  st.global.u32 [a], %r1;\n" ++
    "  st.global.u32 [b], %r2;\n  DONE:\n"
  s!"name two lanes\nstatus PTX S:30249-30290\nexpect {expect}\nblock 32\ndecl .param .align 64 .b8 m[128];\n" ++
  "decl .global .align 128 .u32 g[16] = {0x11111111, 0, 0, 0, 0x33333333, 0, 0, 0, 0x55555555, 0, 0, 0, 0, 0, 0, 0};\n" ++
  "decl .global .align 128 .u32 h[16] = {0x22222222, 0, 0, 0, 0x44444444, 0, 0, 0, 0x66666666, 0, 0, 0, 0, 0, 0, 0};\n" ++
  "decl .global .align 128 .b8 slot[128];\ndecl .global .u32 a;\ndecl .global .u32 b;\n" ++
  "tensormap m = g .u32 dims {4, 2} strides {16} box {4, 2} steps {1, 1} swizzle none\n" ++
  "local .shared .align 128 .b8 tile[32];\nlocal .shared .align 128 .b8 sm[128];\nlocal .shared .align 8 .b64 bar;\n" ++
  "thread 0 0\n" ++ body ++ "thread 0 1\n  bra WARP0;\n" ++ finals

/-- **Every lane reads `tensormap.cp_fenceproxy`'s source** (PTX names no lane that copies; T503): lane 0's edit, not
synced to the warp, races the warp's copy (`cp_fenceproxy_unsynced_races`). With `bar.warp.sync` before the copy, lane
1's acquire and load follow the warp's copy (D-CFP, T1582), which the search does not decide: lane 1's 128-byte read has
more sources than it enumerates (`litmus/proxies/tensormap-cp-fenceproxy-other-lane-acquire-loads-edited-map`). -/
theorem cp_fenceproxy_unsynced_races : shows "race" (twoLanes false "" "bad") := by native_decide

/-- **A partial copy** (S:5520–5526): 64 of the map's 128 bytes copied into a zeroed slot hold no map a launch must
read, so a copy through them is undefined: its line fails once it has read them (`partial_copy_undefined`; FlashAttention
4's variable-length copy, T1581), where a whole copy is clean (`tensormap_fences_published`). Past the failed copy, which
completes nothing, the thread's next wait would also wait for good; the search looks for a hang only where the line that
fails waits itself (`GS.mayHang`). -/
theorem partial_copy_undefined : shows "undefined" (edited false 4 addrGlobal (tmRelease ++ tmAcquire) "" "bad") := by
  native_decide

/-- A load through the map edited to the address `d` bytes into `h`, not waited for: a copy that is not made would hang
its wait. -/
def unwaited (d : Nat) (finals : String) (expect := "allowed") : String :=
  (edited true 8 (s!"  add.u64 %rd17, %rd17, {d};\n" ++ addrShared) (cpFence ++ tmAcquire) finals expect).replace
    ("  LW:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra LW;\n" ++
      "  ld.shared.u32 %r1, [tile];\n  ld.shared.u32 %r2, [tile+16];\n") "  mov.u32 %r1, 1;\n  mov.u32 %r2, 2;\n"

/-- **A map through which a byte of the copy has no place** (`Instr.cpBulk`): over the last two rows of `h` the load
completes (`edited_rows_in_place`); over the last row and the 16 bytes past `h` it is undefined, its line failing once it
has read the map, though the map is one the launch reads and has the box's bytes (`edited_row_past_tensor`). A reading by
which such a copy has no step finds the second program without a complete run and without a fault. -/
theorem edited_rows_in_place : summary (unwaited 32 "final a = 1\nfinal b = 2\n") = some ([], true) := by native_decide

theorem edited_row_past_tensor : shows "undefined" (unwaited 48 "" "bad") := by native_decide

/-- **The fields edited** (`Tmap.set`; S:23124–23149; T715, T1583): `global_dim` ordinal 1 shrinks the outer axis to one
row, the second zero-filled (`edit_dim_shrinks`); `global_stride` ordinal 0 is the outer axis' stride (T715), row 1
then read 32 bytes on (`edit_stride_outer`); a field past the rank changes nothing (`edit_past_rank_ignored`, T1583);
a reading in which an ordinal names its own axis fails the first two. -/
theorem edit_dim_shrinks :
    summary (edited true 8 "  tensormap.replace.tile.global_dim.shared::cta.b1024.b32 [sm], 1, 1;\n"
      (cpFence ++ tmAcquire) "final a = 0x11111111\nfinal b = 0\n") = some ([], true) := by native_decide

theorem edit_stride_outer :
    summary (edited true 8 "  tensormap.replace.tile.global_stride.shared::cta.b1024.b64 [sm], 0, 32;\n"
      (cpFence ++ tmAcquire) "final a = 0x11111111\nfinal b = 0x55555555\n") = some ([], true) := by native_decide

/-- The map of `edited` with 4-bit elements, `global_dim` ordinal `i` set to `n` in shared memory and published. -/
def b4Edit (i n : Nat) (finals : String) (expect := "allowed") : String :=
  (edited true 8 s!"  tensormap.replace.tile.global_dim.shared::cta.b1024.b32 [sm], {i}, {n};\n" (cpFence ++ tmAcquire)
    finals expect).replace "g .u32 dims {4, 2} strides {16} box {4, 2}" "g .b4x16 dims {32, 2} strides {16} box {32, 2}"

/-- `global_dim` counts elements (S:4390–4404), two to a byte along axis 0 of a `.b4x16` map: cut to 8 of a row's 32, a row
keeps its first word, and to 6 only three bytes. Along axis 1 a size of 1 leaves row 0, where a reading that halves every
size leaves no row. -/
theorem b4_edit_dim :
    ([(0, 8, "final a = 0x11111111\n"), (0, 6, "final a = 0x111111\n"),
      (1, 1, "final a = 0x11111111\nfinal b = 0\n")].map fun (i, n, f) => summary (b4Edit i n f)) =
      List.replicate 3 (some ([], true)) := by native_decide

/-- A size of 7 elements ends inside a byte: the edit leaves no map, so a copy through it is undefined, as in
`partial_copy_undefined`.
Sizes 0 and 1 are so told apart (`b4_sizes_apart`), and a launch that has no bits for size 0, as the B300 has none (T1583), has none for it
here either. -/
theorem b4_edit_odd_no_map : shows "undefined" (b4Edit 0 7 "" "bad") := by native_decide

theorem b4_sizes_apart : ((List.range 5).map fun n => (({ base := 0, axes := [⟨16, 1, 16, 1⟩], span := 16, atom := 16, pack := 2 } : Tmap).set
      (.dim 0) n).map fun m => m.axes.map (·.size)) =
        [some [0], none, some [1], none, some [2]] := by decide

/-- **`pack` is the fewest elements that fill whole bytes** (`Tmap.Ok`): in a byte 1, 2, 4 or 8; in 2, 4, 8 or 16 bytes 1.
So a copy of 112 of a map's 128 bytes, whose last hold `pack` in a litmus launch, is no map (`partial_copy_112_undefined`),
where an `Ok` that asks nothing of `pack` makes it clean. -/
theorem pack_fewest : ([1, 2, 4, 8, 16].map fun w => (List.range 101).filter fun p =>
    decide ({ base := 0, axes := [⟨16, w, 16, 1⟩], span := 16, atom := 16, pack := p } : Tmap).Ok) =
      [[1, 2, 4, 8], [1], [1], [1], [1]] := by native_decide

theorem partial_copy_112_undefined :
    shows "undefined" (edited false 7 addrGlobal (tmRelease ++ tmAcquire) "" "bad") := by native_decide

/-- **Axis 0's stride is the element's size** (`Tmap.Ok`; the host's API gives axis 0 no stride): the parameter map
copied to `.global`, plain stores cut its axis 0 to one element (its size at byte 11, its stride at byte 15,
`Front.mapBits`), and the tensormap proxy's fences publish it; a store through it, its box wholly past the element, whose
end no store crosses (D-TE), is clean (`axis0_unit_store`), and with the stride also set to 0 it is undefined, its line
failing on the map it read (`axis0_stride_0_undefined`), where a reading that lets any one-element axis have stride 0
stores elements of no bytes and makes it clean. -/
def axis0Store (edit : String) : String :=
  "name a store through a map whose axis 0 is cut to one element\nstatus the host's API (cuTensorMapEncodeTiled: " ++
  "globalStrides from dimension 1)\nexpect bad\ndecl .param .align 64 .b8 m[128];\n" ++
  "decl .global .align 128 .u32 out[16] = {9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9};\n" ++
  "decl .global .align 128 .b8 slot[128];\n" ++
  "tensormap m = out .u32 dims {4, 2} strides {16} box {4, 2} steps {1, 1} swizzle none\n" ++
  "local .shared .align 128 .u32 s[8];\nthread 0 0\n" ++
  String.join ((List.range 8).map fun k =>
    s!"  ld.param.v2.b64 \{%rd1, %rd2}, [m+{16 * k}];\n  st.global.v2.b64 [slot+{16 * k}], \{%rd1, %rd2};\n") ++
  edit ++ "  mov.u64 %rd18, slot;\n" ++ tmRelease ++ tmAcquire ++
  "  st.shared.v4.u32 [s], {1, 1, 1, 1};\n  st.shared.v4.u32 [s+16], {2, 2, 2, 2};\n  fence.proxy.async.shared::cta;\n" ++
  "  cp.async.bulk.tensor.2d.global.shared::cta.tile.bulk_group [%rd18, {4, 0}], [s];\n" ++
  "  cp.async.bulk.commit_group;\n  cp.async.bulk.wait_group 0;\n"

theorem axis0_unit_store : summary (axis0Store "  st.global.u8 [slot+11], 1;\n") = some ([], true) := by
  native_decide

theorem axis0_stride_0_undefined :
    summary (axis0Store "  st.global.u8 [slot+11], 1;\n  st.global.u8 [slot+15], 0;\n") = some (["undefined"], true) := by
  native_decide

theorem edit_past_rank_ignored :
    summary (edited true 8 (addrShared ++ "  tensormap.replace.tile.global_dim.shared::cta.b1024.b32 [sm], 4, 1;\n" ++
      "  tensormap.replace.tile.global_stride.shared::cta.b1024.b64 [sm], 3, 0x400;\n")
      (cpFence ++ tmAcquire) fromH) = some ([], true) := by native_decide

/-- The forms a map edit reads only in part are refused by name: a field other than the address, a dimension or a
stride (S:23124–23132), an edit by generic address (S:23373–23377), and a tensormap proxy fence or copy at another scope than `.gpu`
(S:27007, S:30262). -/
theorem tensormap_forms_refused :
    ([edited true 8 "  tensormap.replace.tile.box_dim.shared::cta.b1024.b32 [sm], 0, 4;\n" (cpFence ++ tmAcquire) "",
      edited true 8 "  mov.u64 %rd19, sm;\n  cvta.shared.u64 %rd20, %rd19;\n  tensormap.replace.tile.global_address.b1024.b64 [%rd20], %rd17;\n"
        (cpFence ++ tmAcquire) "",
      edited false 8 addrGlobal (tmRelease ++ "  fence.proxy.tensormap::generic.acquire.sys [%rd18], 128;\n") "",
      edited true 8 addrShared (cpFence.replace ".release.gpu." ".release.cta." ++ tmAcquire) ""].map fun t =>
      match verdictOf t with
      | .error e => ["refused: tensormap.replace of a field", "refused: a generic tensormap.replace",
          "refused: a tensormap proxy fence at another scope"].any (e.startsWith ·)
      | .ok _ => false) = List.replicate 4 true := by native_decide

/-- **The acquire fence's range** need only lie in `.global` (S:27068–27073), at any alignment: at `g + 1` of a
256-byte global it steps (`tensormap_acquire_any_alignment`), where a reading that asks its 128 bytes aligned as an
access has no step; reaching past the global's end it has none (`tensormap_acquire_outside_undefined`). -/
def acquireAt (off : Nat) (expect : String) : String :=
  s!"name the tensormap proxy's acquire fence at g + {off}\nstatus PTX S:27068-27073\nexpect {expect}\n" ++
  "decl .global .align 128 .b8 g[256];\nthread 0 0\n  mov.u64 %rd1, g;\n  cvta.global.u64 %rd2, %rd1;\n" ++
  s!"  add.u64 %rd3, %rd2, {off};\n  fence.proxy.tensormap::generic.acquire.gpu [%rd3], 128;\n"

theorem tensormap_acquire_any_alignment : summary (acquireAt 1 "allowed") = some ([], true) := by native_decide

theorem tensormap_acquire_outside_undefined : summary (acquireAt 129 "bad") = some (["undefined"], true) := by
  native_decide

/-- A tensor store (2: its issue) through a map in memory: its unit reads the map at location 0 (3), its payload at
location 1 (4), and copies the payload to location 0 (5), the map's own slot. -/
def selfMap : Check.Layout :=
  { locs := 2, shared := [1], answer := fun _ => none,
    evs := #[.init 0 (.num 0), .init 1 (.num 0), .own 0 0 0 (.issue .bulkGroup),
      .unit 2 ⟨[0], .read .weak (.feed (.map 0)) (.num 0)⟩, .unit 2 ⟨[1], .read .weak (.feed .src) (.num 0)⟩,
      .unit 2 ⟨[0], .copy 4⟩] }

/-- **A store cannot place itself** (S:22297–22300, S:7472–7477; `Exec.Dep`): the store's write depends on its map
read, so the map read reading that write is thin air (`self_map_thin_air`, the model; `self_map_checker`, the
checker), while reading the slot's earlier contents is none; a reading without that dependency admits the store
supplying its own destination. The litmus search proposes no value at a map read (`Tools/Search.lean`), so no litmus
program separates it. -/
theorem self_map_thin_air :
    ¬({ selfMap.exec with rf := fun w l r => (w = 5 ∧ l = 0 ∧ r = 3) ∨ (w = 1 ∧ l = 1 ∧ r = 4) } :
      Exec Check.NatIds Nat).NoThinAir := fun h =>
  h 3 (.tail (.single (.inr (.inl ⟨⟨2, rfl, rfl⟩, by decide, by decide⟩)))
    (.inr (.inr ⟨0, .inl ⟨rfl, rfl, rfl⟩⟩)))

theorem self_map_checker :
    Check.Real.ntaB selfMap.prog ⟨#[[], [], [], [5], [1], []], #[[0, 5], [1]], []⟩ selfMap.prog.tabs = false ∧
    Check.Real.ntaB selfMap.prog ⟨#[[], [], [], [0], [1], []], #[[0, 5], [1]], []⟩ selfMap.prog.tabs = true := by
  decide +kernel

#print axioms swizzle_absolute
#print axioms swizzle_not_origin
#print axioms pitch_pads_rows
#print axioms pitch_not_dense
#print axioms step_samples
#print axioms step_not_ignored
#print axioms step_ceil
#print axioms fill_zeros
#print axioms fill_not_read
#print axioms clip_drops
#print axioms clip_not_written
#print axioms clip_at_16
#print axioms clip_off_16_undefined
#print axioms clip_off_16_uncrossed
#print axioms credit_whole_box
#print axioms store_negative_undefined
#print axioms shared_16_undefined
#print axioms prefetch_map
#print axioms prefetch_param
#print axioms prefetch_undefined
#print axioms prefetch_plain
#print axioms gather4_rows
#print axioms im2col_column
#print axioms im2col_store
#print axioms im2col_stride_offsets
#print axioms swizzle_64_phase
#print axioms swizzle_64_not_unswizzled
#print axioms box_unaligned_undefined
#print axioms row_past_span_undefined
#print axioms axis0_step_undefined
#print axioms rank_mismatch_undefined
#print axioms map_bytes_encoded
#print axioms step_0_undefined
#print axioms map_param_small_not_covered
#print axioms map_outside_global_refused
#print axioms tensor_cache_hint
#print axioms map_tail_declared
#print axioms tensor_copy_forms_refused
#print axioms atom_32_phase
#print axioms atom_32_not_16
#print axioms atom_64_undefined
#print axioms stride_20_undefined
#print axioms overlap_undefined
#print axioms permuted_axes
#print axioms permuted_not_sorted
#print axioms unit_axis_any_stride
#print axioms unit_axis_stride_0
#print axioms stride_0_undefined
#print axioms base_align_4_undefined
#print axioms peer_dst_own_mbar_undefined
#print axioms peer_dst_peer_mbar_clean
#print axioms peer_dst_own_mbar_bulk_bytes_clean
#print axioms peer_dst_rank1_peer_mbar_rank2_undefined
#print axioms own_cta_cluster_mapa_own_rank_clean
#print axioms multicast_own_dst_peer_mbar_undefined
#print axioms cp_fenceproxy_published
#print axioms cp_fenceproxy_not_old
#print axioms cp_fenceproxy_no_acquire_races
#print axioms tensormap_fences_published
#print axioms tensormap_no_release_races
#print axioms tensormap_no_acquire_races
#print axioms tensormap_release_before_edit_races
#print axioms tensormap_acquire_other_races
#print axioms tensormap_async_fence_races
#print axioms map_reedited_after_wait
#print axioms map_reedited_early_races
#print axioms group_wait_map_alone
#print axioms partial_copy_undefined
#print axioms edit_dim_shrinks
#print axioms edit_stride_outer
#print axioms edit_past_rank_ignored
#print axioms axis0_unit_store
#print axioms axis0_stride_0_undefined
#print axioms tensormap_forms_refused
#print axioms cp_fenceproxy_releases_its_map_alone
#print axioms cp_fenceproxy_unsynced_races
#print axioms tensormap_acquire_any_alignment
#print axioms tensormap_acquire_outside_undefined
#print axioms self_map_thin_air
#print axioms self_map_checker
#print axioms tile_mode
#print axioms b4_pad_tile
#print axioms b4_pad_restricted
#print axioms b4_pad_store
#print axioms b4_pad_align

end Lachesis.TmapTests
