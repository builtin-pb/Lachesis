import Mathlib.Data.List.Basic

/-!
# Tensor maps

A tensor map as the launch gives it (`Tmap`) and the bytes a copy through it moves (`Tmap.rows`), numbers alone: no
thread, launch or event.
-/

namespace Lachesis

/-- A field of a tensor map that `tensormap.replace` writes (S:23124–23152): the tensor's global address
(`.global_address`); its size along axis `i` (`.global_dim`, ordinal `i`); or the stride of axis `i + 1`
(`.global_stride`, ordinal `i`), since axis 0 is packed and a map holds strides from axis 1 (on the B300, ordinal 0 set
a two-axis map's row stride, T715). The front end decodes no other field (`Front/Table.lean`). -/
inductive MapField | address | dim (i : Nat) | stride (i : Nat)
  deriving DecidableEq, Repr

/-- An axis of a tensor map (S:4390–4404, S:4497–4512): the tensor's size along it in elements; the bytes from one
element to the next along it, which on axis 0, along which the tensor is packed, is the element's size; and the bounding
box's size and traversal stride along it, in elements. Axis 0 counts as one element a container of `Tmap.pack`. -/
structure Axis where
  size : Nat
  stride : Nat
  box : Nat
  step : Nat
  deriving DecidableEq, Repr

/-- An im2col map's column (S:4572–4760; the host's `cuTensorMapEncodeIm2col`): the bounding box's lower and upper
corners in the spatial axes, `W` first, as the B300 and CUTLASS take them (T1683), and the pixels a column has. The
channels per pixel are axis 0's box, the traversal strides the spatial axes' steps (S:4719–4728). -/
structure Im2col where
  lower : List Int
  upper : List Int
  pixels : Nat
  deriving DecidableEq, Repr

/-- **A tensor map**, "a 128-byte opaque object" in `.param` space created "using CUDA APIs" (S:5520–5526), as the
launch gives it (`Env.tmap`). It holds what a tiled copy's bytes need: the global address of the tensor's first element;
its axes, from axis 0; its swizzle's span, 32, 64 or 128 bytes, or 16 for no swizzle, which permutes no 16-byte chunk
(S:4974–5517); and its atom, the bytes the swizzle keeps together, 16, or 32 under the 128-byte span (S:5353–5400). Axis
0 counts `pack` elements as one, a container "packed contiguously" in global memory (S:4412), which `pad` bytes of
padding follow in shared memory: none, `pack` being the fewest elements that fill whole bytes, 1, or 2 of `.b4x16`,
"copied as is" (S:4415–4417); or 8 after the 16 elements of `.b4x16_p64`, "64-bits of padding" (S:4419–4422). An im2col
map has its column (`Im2col`) and one-element boxes but on axis 0. A `Tmap` cannot express interleaved layouts
(S:4953–4972), the `::w` im2col modes (S:4758–4950) and scatter (S:4539–4567), the 96-byte swizzle and the 8-byte flip
(S:5155–5197, S:5401–5412), rounded and 6-bit element types (S:4390–4396, S:4428–4463), or the out-of-bounds NaN fill,
whose bits no record gives (S:4529–4533). -/
structure Tmap where
  base : Nat
  axes : List Axis
  span : Nat
  atom : Nat
  im2col : Option Im2col := none
  pack : Nat := 1
  pad : Nat := 0
  deriving DecidableEq, Repr

/-- The bytes the tensor's address and its strides from axis 1 on are multiples of: 16 (S:4488–4489 and the host's API,
`cuTensorMapEncodeTiled`), or 32 under `.b4x16_p64` (S:21987–21988). PTX must guarantee the address so
(`Env.copies`). -/
def Tmap.align (m : Tmap) : Nat := if m.pad = 0 then 16 else 32

/-- **A well-formed map**: what a map must satisfy for a copy through it to have a meaning here, part of what the
host's API that creates maps asks (S:5522–5526; the API also bounds a box and a step, and rejects an axis of size 0).
* The span and atom are a pair of Table 14 (S:5439–5473), but neither the 96-byte span, which `Tmap` does not
  express, nor the 64-byte atom (D-TF, `Env.copies`).
* Each axis's box and step are positive (S:4506–4508: a step is at least 1), and so is the stride of an axis of more
  than one element. An axis past 0 of one element has index 0 alone, so its stride moves nothing and may be 0, as
  CUTLASS gives a batch of one (`make_cute_packed_stride`, CUTLASS 4.7.1's `packed_stride.hpp:84–89`, which vLLM's
  FP8 GEMM host calls).
* The strides from axis 1 on are multiples of `Tmap.align` (the host's API asks a size, a box and a step to be
  "non-zero", a stride only to be a multiple of 16 below 2^40: CUDA 13.3's `cuda.h`).
* The axes of more than one element nest in some order, each one's extent within the other's stride, so no two
  elements share a byte given the host element width (at most 16 bytes, S:4385–4404). This width is a premise,
  not checked here. A stride is an axis's extent plus its padding (S:4402–4404),
  read without fixing the axes' order: FlashAttention 4's causal kernel places unit axes at smaller strides.
* Axis 0 is not strided (S:4510–4512), and the box's row along it is a multiple of 16 bytes (the host's API, `cuda.h`;
  PTX asks it of the whole box, S:4488–4489), with its padding within the swizzle's span (T542). Its stride, the
  element's size, is positive at any size: the host's API gives axis 0 no stride, its strides starting at axis 1. It
  holds `pack` elements of `8 · stride / pack` bits. Without padding no fewer fill whole bytes: `pack` divides 8 and
  shares no factor with the stride.
* With padding the map is one of `.b4x16_p64`, under PTX's restrictions on that type (S:21960–21988, S:22006–22010): the
  box is 64 bytes along axis 0 and the tensor a multiple of 64, and the swizzle is none or 128 bytes, the only span that
  holds the padded row. -/
def Tmap.Ok (m : Tmap) : Prop :=
  [(16, 16), (32, 16), (64, 16), (128, 16), (128, 32)].contains (m.span, m.atom) ∧
  (m.axes.all fun a => (1 < a.size → 0 < a.stride) ∧ 0 < a.box) ∧
  (m.axes.tail.all fun a => 0 < a.step ∧ a.stride % m.align = 0) ∧
  (m.axes.filter (1 < ·.size)).Pairwise (fun a b => a.size * a.stride ≤ b.stride ∨ b.size * b.stride ≤ a.stride) ∧
  m.axes.head?.any fun a =>
    a.step = 1 ∧ a.box * a.stride % 16 = 0 ∧ (m.span = 16 ∨ a.box * (a.stride + m.pad) ≤ m.span) ∧ 0 < a.stride ∧
      (m.pad = 0 ∧ m.pack ∣ 8 ∧ m.pack.gcd a.stride = 1 ∨
        m.pad = 8 ∧ m.pack = 16 ∧ a.stride = 8 ∧ a.box = 8 ∧ a.size % 8 = 0)

instance (m : Tmap) : Decidable m.Ok := by unfold Tmap.Ok; infer_instance

/-- The shared bytes from one row of a tile to the next: axis 0's samples (the innermost, S:4478–4536), `ceil(box /
step)` elements (T1174), each with its padding, padded to the swizzle's span (T542; T1683, gather4's rows). -/
def Tmap.pitch (m : Tmap) : Nat :=
  max ((m.axes.head?.map fun a => (a.box + a.step - 1) / a.step * (a.stride + m.pad)).getD 0) m.span

/-- **A tile's bytes** (S:4478–4536): the box at coordinates `cs` (`.s32`, S:22305–22308), the first in elements and so
a multiple of `pack` (T1720), or of 128 with padding (S:21984–21985), sampled at `c + q·step` along each axis, `ceil(box
/ step)` samples per axis (T1174), axis 0 fastest. Each element's bytes come with their global address, none out of the
tensor's bounds (S:4520–4527; T1186–T1189), and their shared address from `sh`. The samples lie in rows along axis 0,
each sample followed by its `pad` bytes (T1720, T1761), each row padded to the swizzle's span (T542), and each address
is then swizzled as an absolute shared address (T533, T535, T1187; S:5474–5517's base offsets). A store reads where a
load writes (T541, T543). A short row's padding is neither read nor written, an open corner: T928 saw its canaries kept
but did not measure its footprint. The list's length is the copy's credit, the whole box, out-of-bounds elements
included (T1174, T928, T932). The result is `none` where `m` is not well formed (`Tmap.Ok`) or does not suit the copy,
which needs one coordinate per axis and the box's address 16-byte aligned (S:4488–4489; the B300 faults otherwise,
T1069, T1720).

Departure from PTX (choice, looser): D-P64. A sample's padding is not accessed: it keeps what it held, a store made
there during the load stands, and the credit does not count it. PTX calls it "un-initialized" (S:4426), which promises a
program nothing of what it wrote there before the load, and does not say whether the credit counts it. PTX: S:4419–4426.
Basis: hardware. On the B300 every load left each byte of this padding as it was and completed its mbarrier on the
elements' bytes, not on theirs and the padding's (T1720, T1761: tile loads of rank 2, unswizzled and at 128 bytes, in
bounds and across an edge), which is taken for every load; the padding was written before each load, so a store during
one is unmeasured. -/
def Tmap.bytes (m : Tmap) (cs : List Int) (sh : Nat) : Option (List (Option Nat × Nat)) := do
  let n := fun (a : Axis) => (a.box + a.step - 1) / a.step
  let a0 ← m.axes.head?
  guard (cs.headD 0 % m.pack = 0 ∧ (m.pad = 0 ∨ cs.headD 0 % 128 = 0))
  let cs := cs.modifyHead (· / (m.pack : Int))
  guard (m.Ok ∧ cs.length = m.axes.length ∧ ((m.base : Int) + ((cs.zip m.axes).map fun (c, a) => c * a.stride).sum) % 16 = 0)
  let qs := m.axes.foldr (fun a qs => qs.flatMap fun q => (List.range (n a)).map (· :: q)) [[]]
  pure (qs.zipIdx.flatMap fun (q, i) =>
    let xs := ((cs.zip m.axes).zip q).map fun ((c, a), j) => (c + (j * a.step : Nat), a)
    let g := if xs.all fun (x, a) => 0 ≤ x ∧ x < a.size then some (m.base + (xs.map fun (x, a) => x.toNat * a.stride).sum)
      else none
    (List.range a0.stride).map fun b =>
      let l := sh + i / n a0 * m.pitch + i % n a0 * (a0.stride + m.pad) + b
      (g.map (· + b), l ^^^ l / 128 % (m.span / m.atom) * m.atom))

/-- **A well-formed im2col map** (S:4572–4677): of 3 to 5 axes, `N` the last, its box one element on each past 0
(S:4652); each spatial axis's corners within the 16-bit range of its rank, 2^15, 2^7 or 2^4 either side
(S:4625–4636). -/
def Im2col.Ok (i : Im2col) (m : Tmap) : Prop :=
  let r := m.axes.length
  let e := [15, 7, 4].getD (r - 3) 0
  3 ≤ r ∧ r ≤ 5 ∧ i.lower.length = r - 2 ∧ i.upper.length = r - 2 ∧
    (i.lower ++ i.upper).all (fun c => -2 ^ e ≤ c ∧ c < 2 ^ e) ∧ m.axes.tail.all (·.box = 1)

instance (i : Im2col) (m : Tmap) : Decidable (i.Ok m) := by unfold Im2col.Ok; infer_instance

/-- An im2col map's spatial axes, `W` first, each with its lower and upper corners: those between `C`, axis 0, and `N`,
the last (NWC, NHWC, NDHWC, S:4573–4598). -/
def Im2col.spatial (i : Im2col) (m : Tmap) : List (Axis × Int × Int) :=
  (m.axes.drop 1).dropLast.zip (i.lower.zip i.upper)

/-- The base position after `p`, its spatial coordinates then `n`, in an im2col column over spatial axes `sp` (T1683):
`w` advanced by its traversal stride; a coordinate past its last position, the upper corner counted from the image's
last pixel (`size − 1 + upper`), back at the lower corner and the next one advanced by its stride, past the last
spatial one `n` by 1, so a column, counted in NDHW space (S:4647–4648, S:4751–4752), runs on into the next image and
past the batch. -/
def Im2col.next : List (Axis × Int × Int) → List Int → List Int
  | (a, lo, hi) :: sp, x :: p =>
    if x + a.step ≤ (a.size : Int) - 1 + hi then (x + a.step) :: p else lo :: Im2col.next sp p
  | [], n :: p => (n + 1) :: p
  | _, p => p

/-- **An im2col column's pixels** (S:4572–4760; T1683): from the instruction's coordinates `cs = [c, w, h, (d,) n]`,
whose spatial ones are the filter's base position (S:4656–4661), the `pixels` base positions `Im2col.next` walks, each
read at itself plus the offsets `os` (S:4661–4662), its channels from `c`: each pixel's coordinates, the one-pixel box
whose bytes `Tmap.bytes` gives. -/
def Tmap.column (m : Tmap) (i : Im2col) (cs os : List Int) : List (List Int) :=
  (List.iterate (Im2col.next (i.spatial m)) cs.tail i.pixels).map fun p =>
    cs.headD 0 :: p.zipIdx.map fun (x, k) => x + os.getD k 0

/-- **Boxes in turn**: box `j` at coordinates `ps[j]` (`Tmap.bytes`), one tile pitch after box `j − 1`, each byte swizzled
at its absolute address, an out-of-bounds element a zero, the whole credited (T1683). Several boxes (`.tile::gather4`'s
and `.im2col`'s) are one row each (S:4567, S:4652; `Env.copies`, `Im2col.Ok`). -/
def Tmap.rows (m : Tmap) (ps : List (List Int)) (sh : Nat) : Option (List (Option Nat × Nat)) :=
  (ps.zipIdx.mapM fun (p, j) => m.bytes p (sh + j * m.pitch)).map List.flatten

/-- **Whether a store's rows end on 16 bytes**, its box at first coordinate `c ≥ 0`: along axis 0 the box's part in
bounds is a multiple of 16 bytes, as the box is (S:4488–4489). It is one for a box inside the tensor's row or wholly
past it, and across an end that is such a multiple.

Departure from PTX (choice, stricter): D-TE. A store whose box crosses any other end along axis 0 has no step, wherever
it lies on the other axes. PTX says that a copy "can detect and handle" a box crossing the tensor's boundary, but then
only what fills a load's (S:4520–4533). On the B300 such a store wrote the box's bytes on to the next multiple of 16
bytes, where the tensor has no element, in every row in bounds that crossed one (T1720, T1721: ranks 1 to 3 and
`.im2col_no_offs`; elements of 1 to 8 bytes at every swizzle of `Tmap.Ok`, of 4 bits at its 16-byte atoms), so to drop
them would certify that other data there is kept. PTX: S:4488–4489, S:4520–4533. Basis: hardware, taken for ranks 4 and
5 too. -/
def Tmap.endsWhole (m : Tmap) (c : Int) : Bool :=
  m.axes.head?.any fun a => min (a.size - (c / m.pack).toNat) a.box * a.stride % 16 = 0

/-- The map with field `f` replaced by `v`, cut to the field's width, 64 bits or `.global_dim`'s 32 (S:23147–23149). A
size along axis 0 counts elements, so one that ends inside a pack gives no map; the host's API refuses it. An edit
through such a size and back to a whole one is refused too, stricter than PTX, which names no such limit: the first edit
leaves any bits (`Instr.tmapReplace`), which need not read as a map for the second to edit. A field of an axis the map
does not have changes nothing: the map's rank, which no decoded field writes, says which fields it has. -/
def Tmap.set (m : Tmap) : MapField → Nat → Option Tmap
  | .address, v => some { m with base := v % 2 ^ 64 }
  | .dim i, v =>
    let k := if i = 0 then m.pack else 1
    if k ∣ v % 2 ^ 32 then some { m with axes := m.axes.modify i fun a => { a with size := v % 2 ^ 32 / k } } else none
  | .stride i, v => some { m with axes := m.axes.modify (i + 1) fun a => { a with stride := v % 2 ^ 64 } }

end Lachesis
