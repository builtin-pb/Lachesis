import Proofs.Kit.Launch
import Proofs.Kit.TensorSeparation

/-!
# FlashAttention-4's forward launch contract

**The statement** (`safe`): for the code `kernels/fa4-1cta.ptx` decodes to and every launch its contract
admits (`Contract`), the program is safe (`Prog.Safe`): no admitted execution leaves a thread
without a valid step (`Prog.Undefined`: a trap, an absent register, a failed meeting, a copy, an MMA or an access with
no step); one bound covers every thread's run in every admitted execution of runs stopped anywhere (no loop runs
forever, waiting or not); none of those executions goes wrong (`Exec.Wrong`: a race, a read of leftover contents, an
unwaited phase, an access outside its definition, a written `ld.global.nc`, an unretried cancel); none of complete runs
is faulty (`Exec.Faulty`: a remote access outside its CTA's lifetime, an allocator or `setmaxnreg` round held at the
end); and no run reaches a state where it can stop for good with a thread not ended (`Prog.Hangs`).

The host construction and its proof for arbitrary sizes and buffers live in `Host.lean`. `Output/Proof.lean` adds
realizability for the whole contract and the output bounds under further premises on the launch and input data.

**The contract** is the front end's `KLaunch.Admits` and the premises `Safe` needs that FA4's host launcher (CuTe DSL's
`FlashAttentionForwardSm100`, persistent static scheduler) guarantees, one field each, each citing the kernel lines
that need it and what goes wrong without it. The block is no premise: `.reqntid 512, 1, 1` (K:fa4-1cta:27) and `Admits`
fix it (`block_of`). Open: every grid size along `x`, every dynamic shared size from the kernel's footprint up, every
sequence length (Q's and K's), head count, batch, head dimension (O's a multiple of 8) and stride, every tensor size in
the maps, the swizzle, the softmax scale (parameter 9) and the seven parameters the kernel never reads (2, 3, 10, 11,
13, 15, 17: `params_read`).
-/

namespace Lachesis.FA4

open Lachesis Lachesis.Front

/-- The file's text. -/
def text : String := include_str "../../../kernels/fa4-1cta.ptx"

/-! ## Reading a launch -/

/-- Bytes `off … off + k − 1` of parameter `i`'s argument, least significant first, as the launch initializes the
parameter (`KLaunch.init`). -/
def arg (ℓ : KLaunch) (i off k : Nat) : Nat := ℓ.args.getD i 0 / 256 ^ off % 256 ^ k

/-- The tensor map the launch places at parameter `i`'s generic address (`KLaunch.maps`, `Env.tmap`). -/
def mapAt (ℓ : KLaunch) (d : KDecoded) (i : Nat) : Option Tmap :=
  (d.params[i]?).bind fun q => ℓ.maps.lookup (paramGeneric + q.base)

/-- FA4's tile: a tiled map (no im2col column), two-byte elements, a box of 64 along axis 0 (one 128-byte row) and 128
along axis 1, one along the head and batch axes, each at step 1: 16 KiB a copy. Sizes, strides and the swizzle are left
open. -/
def Tile (m : Tmap) : Prop :=
  m.axes.head?.map (·.stride) = some 2 ∧ m.axes.map (fun a => (a.box, a.step)) = [(64, 1), (128, 1), (1, 1), (1, 1)] ∧
    m.im2col = none

instance (m : Tmap) : Decidable (Tile m) := by unfold Tile; infer_instance

/-- The bytes from a map's tensor's first element to the end of its last: each in-bounds element's bytes are among the
first `extent m` from `m.base` (`Tmap.bytes` gives an element at `x`, each `xₐ < sizeₐ`, the bytes from
`m.base + Σ xₐ·strideₐ`). -/
def extent (m : Tmap) : Nat :=
  (m.axes.map fun a => (a.size - 1) * a.stride).sum + (m.axes.head?.map (·.stride)).getD 0

/-- Two tensors' spans share no byte (a witness for `output`/`lse`, read through `Reaches`). -/
def Apart (m m' : Tmap) : Prop := m.base + extent m ≤ m'.base ∨ m'.base + extent m' ≤ m.base

instance (m m' : Tmap) : Decidable (Apart m m') := by unfold Apart; infer_instance

/-- **A global byte a copy through `m` reads or writes**: some in-bounds element's byte, at some coordinates `cs` and
shared base `sh` (`Tmap.bytes`; a load writes it to shared, a store reads it from shared, dropping out-of-bounds pairs,
`Env.copies`). The model reads no other global byte through `m`. By `bytes_in_span` each lies in `[m.base, m.base +
extent m)`. -/
def Reaches (m : Tmap) (n : Nat) : Prop :=
  ∃ cs sh ps p, m.bytes cs sh = some ps ∧ p ∈ ps ∧ n ∈ p.1

/-- Global byte `n` holds a value when the kernel starts: `allocLoc` names it and `KLaunch.init` gives it no leftover
contents (`Exec.ReadsLeftover`, D-LO), in the model's own names (`Proofs/Small/LastArriver/Exec.lean`'s `Filled`). An
unallocated byte does not hold: `Option.any` is false on `none`, so no value is invented. `allocLoc` names only heap
bytes, whose `init` ignores the code `d` (`holds_eq`), so `Holds` is decidable on the launch. -/
def Holds (ℓ : KLaunch) (d : KDecoded) (n : Nat) : Prop := (ℓ.allocLoc 1 n).any (ℓ.init d · != .leftover)

/-- The quotient FA4's divider computes from a multiplier `m` and shifts `s₁`, `s₂` on 32-bit words
(K:fa4-1cta:209–213: `mul.hi.u32`, `sub.s32`, `shr.u32`, `add.s32`, `shr.u32`; `t ≤ n` and the sum is at most `n`, so
neither wraps, and a shift past 31 clamps to 0 as `/ 2 ^ s` does, S:16754). -/
def quot (m s₁ s₂ n : Nat) : Nat :=
  let t := n * m / 2 ^ 32
  (t + (n - t) / 2 ^ s₁) / 2 ^ s₂

/-- Parameter `i`'s 12 bytes divide by their divisor: the divisor (bytes 0–3) is positive, and its multiplier (bytes 4–7)
and shifts (bytes 8 and 9, K:fa4-1cta:45–50) make `quot` the quotient of every index below `2^31`. Stated as the
property, not as the host's formula: CuTe DSL's `FastDivmodDivisor` is compiled, and any triple with the property serves
(tx-verify's D-SPEC-FASTDIVMOD). -/
def Divider (ℓ : KLaunch) (i : Nat) : Prop :=
  0 < arg ℓ i 0 4 ∧ ∀ n < 2 ^ 31, quot (arg ℓ i 4 4) (arg ℓ i 8 1) (arg ℓ i 9 1) n = n / arg ℓ i 0 4

/-- The address of LSE's element at query row `r`, head `h` and batch `b`: parameter 4's pointer (bytes 0–7) plus four
bytes per element at row stride 1 and the head and batch strides of bytes 24–31 and 32–39 (K:fa4-1cta:37–39,
:5433–5451). -/
def lseAt (ℓ : KLaunch) (r h b : Nat) : Nat :=
  arg ℓ 4 0 8 + 4 * (r + arg ℓ 4 24 8 * h + arg ℓ 4 32 8 * b)

/-- The launch's sizes the kernel reads: Q's rows (parameter 0, bytes 0–3, K:fa4-1cta:35), the query blocks, heads and
tiles (the divisors of parameters 12 and 14, and parameter 16, K:fa4-1cta:45–51). -/
def seqQ (ℓ : KLaunch) : Nat := arg ℓ 0 0 4
def blocks (ℓ : KLaunch) : Nat := arg ℓ 12 0 4
def heads (ℓ : KLaunch) : Nat := arg ℓ 14 0 4
def tiles (ℓ : KLaunch) : Nat := arg ℓ 16 0 4

/-- The batches the tiles reach: tile `t` has batch `t / (blocks · heads)` (K:fa4-1cta:209–221), so `⌈tiles / (blocks ·
heads)⌉` of them. -/
def batches (ℓ : KLaunch) : Nat := (tiles ℓ + blocks ℓ * heads ℓ - 1) / (blocks ℓ * heads ℓ)

/-! ## The contract -/

/-- **The premises shared by the two forward kernels.** Each scheduler supplies its own numbers of query blocks,
heads and batches. Both kernels take Q's row count in parameter 0, LSE's pointer and strides in parameter 4 and
the maps of Q, K, V and O in parameters 5–8. The fields cite the static kernel's uses. The causal kernel's
`Contract` gives the corresponding lines for its schedule. -/
structure Forward (ℓ : KLaunch) (d : KDecoded) (blocks heads batches : Nat) : Prop where
  /-- The front end's launch (`KLaunch.Admits`): PTX's shape ranges, the entry's directives (so 512 threads a CTA,
  `block_of`), one argument per parameter within its bytes, disjoint allocations off the declared variables, each map
  well formed (`Tmap.Ok`: among them, no two in-bounds elements share a byte), in its parameter, its first element
  16-byte aligned in an allocation. -/
  admits : ℓ.Admits d
  /-- Clusters of one CTA (S:1681–1685); a launch at another cluster shape is not covered. -/
  cluster : ℓ.cluster = (1, 1, 1)
  /-- The B300 (`.target sm_103a`, K:fa4-1cta:2, loads on no other device). The MMA's arithmetic is the measured
  function of the architecture (D15, `Mma.arith`); elsewhere FA4's MMAs (K:fa4-1cta:833–840) have none, an **undefined
  step** (`arch_needed`). -/
  arch : ℓ.arch = Env.b300
  /-- The kernel's dynamic shared footprint, 227 KiB: its barriers from offset 0 (K:fa4-1cta:74) to the K/V ring's third
  stage, which ends at offset `134144 + 3 · 32768 = 232448` (K:fa4-1cta:367–384). Below it the last accesses name no
  byte (`ring_end`), an **undefined step**; zero bytes leave even the first `mbarrier.init` without one. The host passes its shared storage's size, 232448, the machine's most. -/
  smem : 232448 ≤ ℓ.dyn
  /-- Q, K, V and O each have a map at their parameter, of FA4's tile (`Tile`), the box the host encodes. With no map,
  a copy through it has no step (`Env.copies`: `Env.tmap` none), **undefined**; nor with another rank (`Tmap.bytes`: a
  coordinate per axis). A load's credit is its box's bytes (`Tmap.bytes`): 16 KiB at FA4's tile at every swizzle
  (`tile_credit`), two of them the 32768 each fill expects (K:fa4-1cta:364–384, :399–416, :436–454, :474–493, :522–543,
  :567–586). A box of fewer bytes leaves each phase short of its credit, a **hang**; one of more writes past its 16 KiB
  slot into the next buffer, a **race**. O's store (a bulk group, no credit, K:fa4-1cta:251–267) reads its box from the
  16 KiB staging, a larger box past it, where other writes go: a **race**. (Some other boxes would serve, e.g. 32 × 256
  at a 64-byte swizzle, of the same bytes; the host encodes this one.) -/
  maps : ∀ i ∈ [5, 6, 7, 8], ∃ m ∈ mapAt ℓ d i, Tile m
  /-- Every global byte a copy through Q's, K's or V's map reads (`Tmap.bytes`: an in-bounds element's) is allocated
  and holds a value when the kernel starts. One at no allocation's byte leaves the load with no step (`Step.lean`'s
  `.cpBulk`: `env.locate` none), **undefined**; one of an allocation's leftover contents **goes wrong**
  (`Exec.ReadsLeftover`, D-LO), K:fa4-1cta:376, :384, :408, :416, :446, :454, :485, :493, :535, :543, :578, :586.
  Out-of-bounds elements are read from nowhere (zeros), so no sequence length need match a map's sizes, and bytes
  between elements (a view's padding) are left open. Stated over the bytes the model reads (`Reaches`, `Tmap.bytes`),
  not a whole span, so an interleaved layout the host accepts is not excluded. -/
  inputs : ∀ i ∈ [5, 6, 7], ∀ m ∈ mapAt ℓ d i, ∀ n, Reaches m n → Holds ℓ d n
  /-- Every global byte O's store writes is allocated and shares none with a byte Q, K or V reads (both `Reaches`). An
  in-bounds element of a store at no allocation's byte has no step, **undefined** (K:fa4-1cta:251–267); a byte O writes
  and an input another CTA reads, written and read unordered, a **race** (this fits K and V, and a shifted alias of Q).
  Over the bytes written, not a whole span, so O may interleave with an input in one allocation (rows of Q and O
  alternating) as long as no byte is shared. The exact in-place `O = Q` the apartness still excludes is a **choice**:
  each tile's Q rows are read only by the CTA that stores those O rows, so writing O over Q races nothing; the host has
  no cross-tensor alias check, and admitting it is left to the output claim. -/
  output : ∀ o ∈ mapAt ℓ d 8, (∀ n, Reaches o n → (ℓ.allocLoc 1 n).isSome) ∧
    ∀ i ∈ [5, 6, 7], ∀ m ∈ mapAt ℓ d i, ∀ n, Reaches o n → ¬ Reaches m n
  /-- O's rows end on 16 bytes: its columns, the values' head dimension, are a multiple of 8. A store across another end
  has no step (`Tmap.endsWhole`, D-TE), **undefined** (K:fa4-1cta:251–267): the B300 writes on past the row. The host
  refuses any other head dimension of two-byte values (`_validate_head_dims`, FlashAttention b038b4974f26's
  `flash_attn/cute/interface.py:148`, its `alignment` `16 // v.element_size()`, :814). -/
  columns : ∀ o ∈ mapAt ℓ d 8, ∀ a ∈ o.axes.head?, a.size % 8 = 0
  /-- A query block's first row, `256 ·` the block (`shl.b32 … 8`, K:fa4-1cta:237, :347, :5439), fits a signed word for
  every block below `blocks`. Past it the O store's row coordinate is negative, a copy with no step, **undefined**
  (K:fa4-1cta:251), and LSE's index negative, before its tensor (K:fa4-1cta:5445–5451). The host's blocks are
  `⌈seqlen_q / 256⌉`, `seqlen_q < 2^31`. -/
  rows : blocks * 256 ≤ 2 ^ 31
  /-- LSE's elements the kernel may store, rows below Q's (each store's guard, K:fa4-1cta:5444–5460), every head below
  `heads` and every batch below `batches` (those the tiles reach), are each four aligned, allocated bytes, none of which
  any tensor copy reads or writes (`Reaches`). A store at no allocation's byte has no step, **undefined**; one sharing a
  byte with an input another CTA loads or O another CTA stores, a **race**. -/
  lse : ∀ r < seqQ ℓ, ∀ h < heads, ∀ b < batches,
    lseAt ℓ r h b % 4 = 0 ∧ (∀ j < 4, (ℓ.allocLoc 1 (lseAt ℓ r h b + j)).isSome) ∧
      ∀ i ∈ [5, 6, 7, 8], ∀ m ∈ mapAt ℓ d i, ∀ j < 4, ¬ Reaches m (lseAt ℓ r h b + j)
  /-- LSE's elements are distinct: two tiles' stores (two CTAs') at one element are a **race** (K:fa4-1cta:5452, :5461). -/
  lseDistinct : ∀ r < seqQ ℓ, ∀ h < heads, ∀ b < batches, ∀ r' < seqQ ℓ, ∀ h' < heads, ∀ b' < batches,
    lseAt ℓ r h b = lseAt ℓ r' h' b' → r = r' ∧ h = h' ∧ b = b'

/-- **The launches FA4's claim covers**: the front end's, and what `Safe` needs that FA4's host launcher guarantees: the
premises the forward kernels share (`Forward`) at FA4's query blocks, heads and batches, and FA4's grid and schedule.
Each field cites the lines needing it and what goes wrong without it. -/
structure Contract (ℓ : KLaunch) (d : KDecoded) : Prop extends Forward ℓ d (blocks ℓ) (heads ℓ) (batches ℓ) where
  /-- One-dimensional grid. The kernel reads `%ctaid.x` and `%nctaid.x` only (`reads_sregs`; K:fa4-1cta:187, :229), so
  CTAs differing in `y` or `z` run the same tiles, and their O stores (K:fa4-1cta:251–267) and LSE stores
  (K:fa4-1cta:5452, :5461) write the same bytes unordered: a **race**. The host's grid is `(min(tiles, SMs), 1, 1)`. -/
  grid : ℓ.grid.2 = (1, 1)
  /-- Parameters 12 and 14 divide by the query blocks and the heads (`Divider`). The work index splits into a query
  block, a head and a batch by them (K:fa4-1cta:209–221, :278–291, :304–314, :598–610, :4108–4122, :4190–4192, :5464–5477). A wrong divider gives a
  negative block (multiplier 0, divisor 2: block `1 − 1 · 2`), whose O store's coordinate is negative, a copy with no
  step (`Env.copies`: a store's coordinates nonnegative), **undefined**; or two tiles one block, head and batch, their
  O and LSE stores a **race**. -/
  dividers : Divider ℓ 12 ∧ Divider ℓ 14
  /-- The work index never wraps: every CTA steps it by the grid's size from its `%ctaid.x` while it is below the tile
  count, as signed words (K:fa4-1cta:229, :277, :292; :336, :597, :612; :741, :1470–1471; :1518, :1533, :4079–4080; :4186, :5463, :5478). Past `2^31` it wraps negative
  and stays below the count, an **unbounded loop**: with 2 CTAs and `2^31 − 1` tiles, CTA 0's even index never reaches
  the count (`wraps`), so its roles hand tiles round forever and no bound covers its runs. The host's tile count is
  `blocks · heads · batch` and its grid at most the SMs. -/
  schedule : tiles ℓ + ℓ.grid.1 ≤ 2 ^ 31

/-! ## What each premise protects, decided on the kernel -/

/-- The front end decodes the file. -/
theorem decodes : (decodeKernelText text).toOption.isSome = true := by native_decide

/-- The decoded parameters' `.param` slots and sizes: parameter `i` at `2^18·(i+1)`, the maps 128 bytes. -/
def paramLayout : List (Nat × Nat) :=
  [(262144, 16), (524288, 16), (786432, 16), (1048576, 16), (1310720, 40), (1572864, 128), (1835008, 128),
    (2097152, 128), (2359296, 128), (2621440, 4), (2883584, 32), (3145728, 32), (3407872, 12), (3670016, 4),
    (3932160, 12), (4194304, 4), (4456448, 4), (4718592, 4)]

theorem params_of :
    (decodeKernelText text).toOption.map (fun d => d.params.map fun v => (v.base, v.size)) = some paramLayout := by
  native_decide

/-- The decode declares no `.global` variable. -/
theorem no_globals : (decodeKernelText text).toOption.map (fun d => d.V.vars.all (·.space != .global)) = some true := by
  native_decide

/-- The entry's directives (K:fa4-1cta:27–28), and its `tcgen05` unpaired: no CTA needs a peer (`KDecoded.peers`,
`KDecoded.paired`). -/
theorem fa4_dirs : (decodeKernelText text).toOption.map (fun d => (d.dirs, d.peers, d.paired)) =
    some ([.reqntid (512, 1, 1), .minnctapersm 1, .maxnreg 128], false, false) := by
  native_decide

theorem single_of {d : KDecoded} (hd : decodeKernelText text = .ok d) : d.peers = false ∧ d.paired = false := by
  have h := fa4_dirs
  rw [hd] at h
  have h := Option.some.inj h
  exact ⟨congrArg (·.2.1) h, congrArg (·.2.2) h⟩

/-- A fact decided on the decode of a kernel's text holds of the code it decodes to. -/
theorem of_decode {src : String} {α : Type} {f : KDecoded → α} {a : α} {d : KDecoded}
    (h : (decodeKernelText src).toOption.map f = some a) (hd : decodeKernelText src = .ok d) : f d = a := by
  rw [hd] at h
  exact Option.some.inj h

/-- **The block is no premise** for a kernel with fa4-1cta's directives: `Admits` fixes it at 512 threads (`.reqntid`,
S:49089–49091). -/
theorem block_of_dirs {d : KDecoded} {ℓ : KLaunch}
    (hdirs : d.dirs = [.reqntid (512, 1, 1), .minnctapersm 1, .maxnreg 128]) (ha : ℓ.Admits d) :
    ℓ.block = (512, 1, 1) :=
  ha.launchable.2.2.2.2.2 (.reqntid (512, 1, 1)) (by simp [hdirs])

/-- **The block is no premise**: `Admits` fixes it at 512 threads (`block_of_dirs`, at FA4's directives). -/
theorem block_of {d : KDecoded} {ℓ : KLaunch} (hd : decodeKernelText text = .ok d) (ha : ℓ.Admits d) :
    ℓ.block = (512, 1, 1) :=
  block_of_dirs (congrArg Prod.fst (of_decode fa4_dirs hd)) ha

/-- `grid`: the kernel reads only `x` of its place and the grid. -/
theorem reads_sregs : (decodeKernelText text).toOption.map (·.sregs) = some [.tid .x, .ctaid .x, .nctaid .x] := by
  native_decide

/-- What stays open: the parameters the kernel's `ld.param`s read are 0, 1, 4, 9, 12, 14 and 16 (the maps' parameters
are read by their address only, `cvta.param`); 2, 3, 10, 11, 13, 15 and 17 are never read. -/
theorem params_read : (decodeKernelText text).toOption.map (fun d =>
    (List.range d.params.length).filter fun i => d.body.any fun (_, ins) => match ins with
      | .ld _ (.sp .param) _ _ (.imm a) => (d.params[i]?).any fun q => decide (q.base ≤ a ∧ a < q.base + q.size)
      | _ => false) = some [0, 1, 4, 9, 12, 14, 16] := by
  native_decide

/-- A launch of one CTA with `n` bytes of dynamic shared memory. -/
def probe (n : Nat) : KLaunch :=
  { grid := (1, 1, 1), block := (512, 1, 1), dyn := n, args := List.replicate 18 0, allocs := [] }

/-- `smem`: the ring's last byte, at offset 232447 of the dynamic array (window address 1024, the decode's), is a byte
at 232448 bytes of dynamic shared memory and none at 232447. -/
theorem ring_end : (decodeKernelText text).toOption.map (fun d =>
    ((((probe 232447).env d 0 0).bytes (.sp .shared) 1 1 (1024 + 232447)).isSome,
      (((probe 232448).env d 0 0).bytes (.sp .shared) 1 1 (1024 + 232447)).isSome)) = some (false, true) := by
  native_decide

/-- `arch`: FA4's QKᵀ MMA form (instruction descriptor `0x8200010`, K:fa4-1cta:713) has arithmetic on the B300 and none
on an architecture the records do not measure. -/
theorem arch_needed : (IDesc.of 0x8200010).map (fun q =>
    let x : Mma := { toIDesc := q, kind := .f16, aTmem := false, d := 0, a := 0, b := 0, accumulate := false,
                     masks := [] }
    ((x.arith 0).isSome, (x.arith Env.b300).isSome)) = some (false, true) := by
  native_decide

/-- A tensor of halves with head dimension 128. The three outer strides are in bytes,
in the coordinate order (row, head, batch). The small probes use adjacent rows. -/
def tensor (base rows nh nb span : Nat)
    (strides : Nat × Nat × Nat := (256, 256 * rows, 256 * rows * nh)) : Tmap :=
  { base, axes := [⟨128, 2, 64, 1⟩, ⟨rows, strides.1, 128, 1⟩,
      ⟨nh, strides.2.1, 1, 1⟩, ⟨nb, strides.2.2, 1, 1⟩], span, atom := 16 }

/-- The swizzles a 128-byte row admits (`Tmap.Ok`): none, or the 128-byte span with 16- or 32-byte atoms. -/
def swizzles : List (Nat × Nat) := [(16, 16), (128, 16), (128, 32)]

/-- `maps`: a copy of FA4's tile is 16 KiB at every swizzle it admits. -/
theorem tile_credit : ∀ sa ∈ swizzles,
    (({ tensor (2 ^ 24) 128 1 1 sa.1 with atom := sa.2 } : Tmap).bytes [0, 128, 0, 0] (1024 + 134144)).map List.length =
      some 16384 := by
  native_decide

/-- A load keeps every pair of its box, out-of-bounds ones as zero writes (`Env.copies`, `Model/Syntax.lean:1120–1122`;
S:4522–4527), so a load's shared footprint is the whole box at every swizzle: the swizzle only permutes the bytes
within it. (Decided at the first K copy's second half, whose nominal box, row 128 of a 128-row tensor, is wholly
out of bounds; the footprint is the same there, which is the point — it does not depend on which elements are in
bounds.) -/
theorem load_footprint : ∀ sa ∈ swizzles,
    (({ tensor (2 ^ 24) 128 1 1 sa.1 with atom := sa.2 } : Tmap).bytes [64, 128, 0, 0] (1024 + 134144 + 16384)).map
        (fun ps => (ps.map (·.2)).mergeSort fun a b => decide (a ≤ b)) =
      ((tensor (2 ^ 24) 128 1 1 16).bytes [64, 128, 0, 0] (1024 + 134144 + 16384)).map
        (fun ps => (ps.map (·.2)).mergeSort fun a b => decide (a ≤ b)) := by
  native_decide

/-- An O map whose box of 72 clips axis 0: the second element box drops its out-of-bounds half. -/
private def clipped (span : Nat) : Tmap :=
  { tensor (2 ^ 24 + 3 * 2 ^ 22) 256 1 1 span with axes := [⟨72, 2, 64, 1⟩, ⟨256, 256, 128, 1⟩, ⟨1, 65536, 1, 1⟩, ⟨1, 131072, 1, 1⟩] }

/-- **A clipped store's shared footprint does depend on the swizzle** (`clipped_store_reads_differ`): the
store keeps only in-bounds pairs (`Env.copies`, `Model/Syntax.lean:1118–1119`; S:4522–4527), so which shared bytes it
reads moves with the swizzle — here the second element's shared byte is read without the 128-byte swizzle and not with
it. So the swizzle is left open and is **no premise of `Safe`**, but not because footprints match at every swizzle (they
do not for a clipped store) and not because the swizzle is an output-only matter. The reason `Safe` needs it is an
obligation its proof discharges: a clipped store reads only bytes within its own staging slot, which hold what it wrote.
The swizzle's XOR rewrites bits 4–6 from bits 7–9 (`Model/Syntax.lean:942`), so each 128-byte row maps onto itself; the
shared sides are 128-byte aligned (`Model/Syntax.lean:1121`, :1124); and the epilogue writes all four staging boxes with
no guard (32 `st.shared.v4` a thread, K:fa4-1cta:4745–5427). So at every swizzle the store reads bytes it wrote in its
own slot; which input element each held is the output claim's, not `Safe`'s. -/
theorem clipped_store_footprint :
    ((clipped 16).bytes [64, 0, 0, 0] (1024 + 19456)).any (fun ps => ps.any fun (g, a) => g.isSome && a == 1024 + 19456 + 128) ≠
    ((clipped 128).bytes [64, 0, 0, 0] (1024 + 19456)).any (fun ps => ps.any fun (g, a) => g.isSome && a == 1024 + 19456 + 128) := by
  native_decide

/-- `schedule`: with 2 CTAs and `2^31 − 1` tiles, CTA 0's index `2k` (modulo `2^32`), read as a signed word, never
reaches the count: where it is nonnegative it is even, so below `2^31 − 1`, and where negative, below it too. -/
theorem wraps : ∀ k : Nat, 2 * k % 2 ^ 32 < 2 ^ 31 → 2 * k % 2 ^ 32 < 2 ^ 31 - 1 := by
  intro k _
  omega

/-- `dividers`: multiplier 0 with shifts 0 is no divider of 2: it gives 1 for 1, so tile 1's block `1 − 1 · 2` is
negative. -/
theorem bad_divider : quot 0 0 0 1 = 1 ∧ 1 / 2 = 0 := by decide

/-! ## A copy reads within its tensor's span -/

/-- **Every global byte a copy through a map reads lies in the map's span** (`extent`). -/
theorem bytes_in_span {m : Tmap} {cs : List Int} {sh : Nat} {ps : List (Option Nat × Nat)}
    (h : m.bytes cs sh = some ps) {p : Option Nat × Nat} (hp : p ∈ ps) {n : Nat} (hn : n ∈ p.1) :
    m.base ≤ n ∧ n < m.base + extent m := by
  obtain ⟨o,u⟩ := p
  change o = some n at hn
  subst o
  cases ha : m.axes.head? with
  | none => simp [Tmap.bytes,ha] at h
  | some a =>
    obtain ⟨_,xs,b,hb,hl,_,he⟩ := Tmap.byte_digits ha h hp
    have bound (is : List (Fin m.axes.length)) :
        (is.map fun i => xs i * (m.axes.get i).stride).sum ≤
        (is.map fun i => ((m.axes.get i).size - 1) * (m.axes.get i).stride).sum := by
      induction is with
      | nil => exact le_rfl
      | cons i is ih =>
        simp only [List.map_cons,List.sum_cons]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (by have := hl i; omega)) ih
    have upper := bound (List.finRange m.axes.length)
    have hend : extent m = ((List.finRange m.axes.length).map fun i =>
        ((m.axes.get i).size - 1) * (m.axes.get i).stride).sum + a.stride := by
      simp only [extent,ha,Option.map_some,Option.getD_some]
      apply congrArg (· + a.stride)
      apply congrArg List.sum
      apply List.ext_getElem <;> simp
    omega

/-- Every byte a copy reaches lies in the span. -/
theorem reaches_in_span {m : Tmap} {n : Nat} (h : Reaches m n) : m.base ≤ n ∧ n < m.base + extent m := by
  obtain ⟨cs, sh, ps, p, hb, hp, hn⟩ := h
  exact bytes_in_span hb hp hn

/-- `allocLoc` names only heap bytes (every `some` it builds is `.heap`). -/
theorem allocLoc_heap {ℓ : KLaunch} {al n : Nat} {l : Loc} (h : ℓ.allocLoc al n = some l) :
    ∃ k b, l = .heap k b := by
  obtain ⟨k, _, _, _, _, e⟩ := allocLoc_byte h
  exact ⟨k, _, e⟩

/-- `Holds` with the code `d` gone: `allocLoc` names a heap byte, whose `KLaunch.init` ignores `d`. So `Holds` is
decidable on the launch alone. -/
theorem holds_eq (ℓ : KLaunch) (d : KDecoded) (n : Nat) :
    Holds ℓ d n ↔ (ℓ.allocLoc 1 n).any
      (fun l => match l with | .heap k b => ((ℓ.allocs[k]?).bind (·.init b)).isSome | _ => false) := by
  unfold Holds
  cases h : ℓ.allocLoc 1 n with
  | none => simp
  | some l =>
    obtain ⟨k, b, rfl⟩ := allocLoc_heap h
    simp only [Option.any_some, KLaunch.init, Loc.init]
    cases hb : (ℓ.allocs[k]?).bind (·.init b) <;> simp_all

/-- A byte below or above a span is not reached (for `lse`'s apartness, over its four bytes). -/
theorem not_reaches_of_apart {m : Tmap} {n : Nat} (h : n + 1 ≤ m.base ∨ m.base + extent m ≤ n) : ¬ Reaches m n := by
  intro hr
  obtain ⟨h1, h2⟩ := reaches_in_span hr
  omega

/-- **The ported rungs' contract follows** (`Contract`: `Admits`, the block,
and the four maps of FA4's tile at their parameters), so every rung resting on it applies under this one. -/
theorem rungs_of {d : KDecoded} {ℓ : KLaunch} (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) :
    ℓ.Admits d ∧ ℓ.block = (512, 1, 1) ∧
      ∀ i ∈ [5, 6, 7, 8], ∃ q m, d.params[i]? = some q ∧ ℓ.maps.lookup (paramGeneric + q.base) = some m ∧ Tile m := by
  refine ⟨hc.admits, block_of hd hc.admits, fun i hi => ?_⟩
  obtain ⟨m, hm, ht⟩ := hc.maps i hi
  rcases hq : d.params[i]? with _ | q
  · simp [mapAt, hq] at hm
  · simp [mapAt, hq] at hm
    exact ⟨q, m, rfl, hm, ht⟩

/-- The map at each parameter, from the decoded slots' layout `L` (a kernel's `params_of`). -/
theorem mapAt_layout {d : KDecoded} {L : List (Nat × Nat)} (hp : d.params.map (fun v => (v.base, v.size)) = L)
    (ℓ : KLaunch) (i : Nat) :
    mapAt ℓ d i = ((L.map Prod.fst)[i]?).bind fun b => ℓ.maps.lookup (paramGeneric + b) := by
  have h := congrArg (List.map Prod.fst) hp
  rw [List.map_map] at h
  simp only [mapAt]
  rw [← h, List.getElem?_map]
  cases d.params[i]? <;> rfl

/-- The map at each parameter, from the decoded slots (`params_of`). -/
theorem mapAt_eq {d : KDecoded} (hd : decodeKernelText text = .ok d) (ℓ : KLaunch) (i : Nat) :
    mapAt ℓ d i = ((paramLayout.map Prod.fst)[i]?).bind fun b => ℓ.maps.lookup (paramGeneric + b) :=
  mapAt_layout (of_decode params_of hd) ℓ i

#print axioms decodes
#print axioms block_of
#print axioms reads_sregs
#print axioms params_read
#print axioms ring_end
#print axioms arch_needed
#print axioms tile_credit
#print axioms load_footprint
#print axioms clipped_store_footprint
#print axioms wraps
#print axioms bytes_in_span
#print axioms holds_eq
#print axioms rungs_of

end Lachesis.FA4
